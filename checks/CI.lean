import Lean

/-!
Run either job from the repository root with Lean 4.36.

    lean --run checks/CI.lean fast
    lean --run checks/CI.lean paranoid

Run fast in a clean checkout. A stale .olean can hide a module omitted
by the default build. Paranoid lets Lake build inside Bubblewrap and
never imports the project's compiled modules.
-/

open Lean System

namespace CI

def run (cmd : String) (args : Array String) (cwd : FilePath := ".") : IO Unit := do
  IO.println s!"[{cwd}] {cmd} {String.intercalate " " args.toList}"
  (← IO.getStdout).flush
  let child ← IO.Process.spawn { cmd, args, cwd := some cwd }
  let status ← child.wait
  unless status == 0 do
    throw <| IO.userError s!"{cmd} exited with {status}"

def trackedFiles (pattern : String) : IO (List FilePath) := do
  let files ← IO.Process.run { cmd := "git", args := #["ls-files", "-z", "--", pattern] }
  let paths := (files.splitOn "\x00").filter (· != "")
  return paths.map FilePath.mk

/-! ## Build coverage -/

def buildDir : FilePath := ".lake/build/lib/lean"

def paperRoots : IO (List FilePath) := do
  let manifests ← trackedFiles "*/formalization.yaml"
  return manifests.filterMap FilePath.parent

def isProof (file : FilePath) : Bool :=
  !file.toString.startsWith "checks/" && file.fileName != some "lakefile.lean"

def builtModule (roots : Lean.SearchPath) (file : FilePath) : IO Name := do
  let some name ← searchModuleNameOfFileName file roots
    | throw <| IO.userError s!"Cannot determine module name for {file}"
  unless ← (modToFilePath buildDir name "olean").pathExists do
    throw <| IO.userError s!"Root build missed tracked module {file}"
  return name

def builtModules (papers : List FilePath) : IO (Array Name) := do
  -- Search each paper's own source root before falling back to the repository.
  let roots := papers ++ [FilePath.mk "."]
  let sources := (← trackedFiles "*.lean").filter isProof
  let names ← sources.mapM (builtModule roots)

  if names.isEmpty then
    throw <| IO.userError "Empty proof module inventory"
  if let some duplicate := names.find? (fun name => names.count name > 1) then
    throw <| IO.userError s!"Duplicate module {duplicate}"
  return names.toArray

def runExistingChecks : IO Unit := do
  for file in ← trackedFiles "checks/*.lean" do
    if file != "checks/CI.lean" then
      run "lake" #["env", "lean", file.toString]

/-! ## Lint -/

namespace Lint

def linters := #[
  `linter.unusedVariables,
  `linter.unusedSimpArgs,
  `linter.deprecated,
  `linter.extra.unreachableTactic
]

-- Limit how many module environments Lake holds in memory at once.
def batchSize := 12

/-- Code-quality mode records findings without treating them as process
failures. A nonzero exit always stops the job. -/
def collect (modules : Array Name) : IO Unit := do
  let flags := linters.toList.map toString
  let args := #["lint", "--lint-only", String.intercalate "," flags, "--code-quality"]
  for start in [0:modules.size:batchSize] do
    let batch := modules.extract start (start + batchSize)
    run "lake" (args ++ batch.map toString)

-- Each (line, column) excuses one unreachable tactic in that module.
def knownUnreachable : Name → List (Nat × Nat)
  | `Papers.arxiv_2611_28916.Allocation => [(42, 42)]
  | `Papers.jones_optimal_partial_evaluation.Context => [(31, 40)]
  | `Papers.jones_optimal_partial_evaluation.DBLookup => [(62, 28), (62, 36), (62, 44)]
  | `Papers.jones_optimal_partial_evaluation.Renaming => [(44, 68)]
  | `Papers.jones_optimal_partial_evaluation.Scott =>
    [(134, 42), (199, 28), (199, 36), (199, 44), (199, 63)]
  | `Papers.jones_optimal_partial_evaluation.Substitution => [(30, 67), (38, 67), (66, 69)]
  | _ => []

def unreachableAt (location : Nat × Nat) (entry : Linter.LintEntry) : Bool :=
  let pos := entry.message.pos
  entry.linter == `linter.extra.unreachableTactic && (pos.line, pos.column) == location

def newWarnings (name : Name) (warnings : Array Linter.LintEntry) :=
  (knownUnreachable name).foldl (fun pending pos => pending.eraseP (unreachableAt pos)) warnings

/-- Print the full report once, then identify any new findings in the failure. -/
def checkWarnings (env : Environment) (modules : Array Name) : IO Unit := do
  let tracked := NameSet.ofArray modules
  let reports := (Linter.getAllLints env).filter fun (name, _) => tracked.contains name
  let byModule ← reports.mapM fun (name, entries) => do
    let warnings := entries.filter fun entry => linters.contains entry.linter
    for warning in warnings do IO.print warning.message.toString
    return newWarnings name warnings

  let unexpected := byModule.flatten
  unless unexpected.isEmpty do
    let details := unexpected.toList.map fun warning => warning.message.toString
    throw <| IO.userError s!"New lint warnings ({unexpected.size})\n{String.join details}"

end Lint

/-! ## Transitive axioms -/

def choiceFreeRoots := #[
  `Comparison,
  `Papers.arxiv_2606_21698,
  `Papers.symbolic_execution_formally_explained,
  `Papers.katamaran,
  `Papers.compositional_symbolic_por,
  `Papers.jones_optimal_partial_evaluation
]

def allowedAxioms (name : Name) : List Name :=
  let common := [``propext, ``Quot.sound]
  if choiceFreeRoots.any (·.isPrefixOf name) then common else ``Classical.choice :: common

/-- Check the module itself, even if it only re-exports other modules.
The module header also lists private declarations. -/
def checkModuleAxioms (name : Name) : CoreM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdx? name
    | throwError "Missing module {name}"
  let declarations := env.header.moduleData[index]!.constNames
  let allowed := allowedAxioms name
  for decl in declarations do
    for axiomName in ← collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{name}: {decl} uses unexpected axiom {axiomName}"
  IO.println s!"Audited {name}: {declarations.size} declarations"

def loadProofs (modules : Array Name) : IO Environment := do
  initSearchPath (← findSysroot) [buildDir]
  -- The axiom and lint logs are persistent environment extensions.
  unsafe enableInitializersExecution
  let imports := modules.map fun name => ({ module := name } : Import)
  importModules imports {} (loadExts := true)

def checkAxioms (env : Environment) (modules : Array Name) : IO Unit := do
  let context : Core.Context := { fileName := "", fileMap := default }
  (modules.forM checkModuleAxioms).toIO' context { env }

/-! ## Standalone papers -/

namespace PaperLib

def sharedPackages : FilePath := ".lake/standalone"
def revision := "6fbdced1be1cb1154052f19f5ca64052e32dc819"
def repository := "https://github.com/google-deepmind/formal-papers"

def isPinned (dependency : Json) : Bool :=
  dependency.getObjValD "name" == .str "PaperLib" &&
  dependency.getObjValD "rev" == .str revision

def checkPin (root : FilePath) : IO Unit := do
  let contents ← IO.FS.readFile (root / "lake-manifest.json")
  let manifest ← IO.ofExcept (Json.parse contents)
  let packages ← IO.ofExcept (manifest.getObjValAs? (Array Json) "packages")
  unless packages.any isPinned do
    throw <| IO.userError s!"Unexpected PaperLib pin in {root}"

/-- Reuse dependencies across papers. Each paper keeps its own build directory. -/
def shareDependencies (root : FilePath) : IO Unit := do
  let localPackages := root / ".lake/packages"
  unless ← localPackages.pathExists do
    IO.FS.createDirAll (root / ".lake")
    run "ln" #["-s", (← IO.FS.realPath sharedPackages).toString, localPackages.toString]

def scriptsDir : IO FilePath := do
  let dir := sharedPackages / "PaperLib"
  unless ← dir.pathExists do
    run "git" #["clone", "--depth=1", "--revision", revision, repository, dir.toString]

  let head ← IO.Process.run { cmd := "git", args := #["rev-parse", "HEAD"], cwd := some dir }
  unless head.trimAscii.toString == revision do
    throw <| IO.userError "Unexpected PaperLib checkout"
  return (← IO.FS.realPath dir) / "scripts"

def validate (scripts root : FilePath) : IO Unit := do
  run "python3" #[(scripts / "formalization_yaml.py").toString, "validate", "formalization.yaml"] root
  run "python3" #[(scripts / "check_source_options.py").toString, "Papers"] root

/-- PaperLib expects a module prefix for each directory under Papers. -/
def lintTargets (root : FilePath) : IO (Array String) := do
  let dirs ← (← (root / "Papers").readDir).filterM fun entry => entry.path.isDir
  if dirs.isEmpty then
    throw <| IO.userError s!"No paper modules in {root}"
  return dirs.map fun dir => s!"Papers.{dir.fileName}"

def checkStandalone (root : FilePath) : IO Unit := do
  shareDependencies root
  run "lake" #["exe", "PaperLib/cache", "get"] root
  run "lake" #["build"] root
  -- With --no-build, runLinter silently skips custom linters missing from the cache.
  run "lake" #["build", "PaperLib.Meta.Linters"] root
  for target in ← lintTargets root do
    run "lake" #["exe", "runLinter", "--no-build", target] root
  run "lake" #["exe", "module-system", "Papers"] root
  run "lake" #["exe", "axioms", "--root", "Papers"] root

def checkPapers (papers : List FilePath) : IO Unit := do
  if papers.isEmpty then
    throw <| IO.userError "No tracked formalization.yaml files"
  papers.forM checkPin
  let scripts ← scriptsDir
  papers.forM (validate scripts)
  papers.forM checkStandalone

end PaperLib

/-! ## Jobs -/

def fast : IO Unit := do
  -- Lean 4.36 reports some deprecations only as build warnings.
  run "lake" #["build", "--wfail"]

  -- Check coverage before lint can build an orphaned module.
  let papers ← paperRoots
  let modules ← builtModules papers
  runExistingChecks
  Lint.collect modules

  let env ← loadProofs modules
  checkAxioms env modules
  Lint.checkWarnings env modules

  PaperLib.checkPapers papers

/-- Lake returns 1 for both a rejected export and a failed sandbox.
Leave kernel progress on stdout and use stderr to distinguish the two. -/
def replayKernels : IO UInt32 := do
  let lake ← IO.Process.spawn {
    cmd := "lake"
    args := #["check", "--paranoid"]
    stderr := .piped
  }
  let diagnostics ← lake.stderr.readToEnd
  IO.eprint diagnostics
  let status ← lake.wait
  if status != 0 && diagnostics.contains "bwrap:" then return 2
  return status

def paranoid : IO UInt32 := do
  let start ← IO.monoMsNow
  try
    run "bwrap" #["--ro-bind", "/", "/", "true"]
    let status ← replayKernels
    match status with
    | 0 => pure ()
    | 2 => IO.eprintln "Sandbox or Lake setup failed — not checked"
    | _ => IO.eprintln "Lake check failed. See the build, export and individual kernel results above."
    return status
  catch e =>
    IO.eprintln s!"Setup failed — not checked: {e}"
    return 2
  finally
    IO.println s!"Elapsed: {(← IO.monoMsNow) - start} ms"

end CI

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fast"] =>
    CI.fast
    return 0
  | ["paranoid"] => CI.paranoid
  | _ =>
    IO.eprintln "Usage: lean --run checks/CI.lean fast|paranoid"
    return 2
