import Lean
import Lake.Load.Manifest
import Lake.CLI.BuiltinLint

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

def isProof (papers : List FilePath) (file : FilePath) : Bool :=
  !file.toString.startsWith "checks/" &&
  file != "lakefile.lean" &&
  !papers.any (fun root => file == root / "lakefile.lean")

def builtModule (roots : Lean.SearchPath) (file : FilePath) : IO Name := do
  let some name ← searchModuleNameOfFileName file roots
    | throw <| IO.userError s!"Cannot determine module name for {file}"
  unless ← (modToFilePath buildDir name "olean").pathExists do
    throw <| IO.userError s!"Root build missed tracked module {file}"
  return name

def builtModules (papers : List FilePath) : IO (Array Name) := do
  -- Search each paper's own source root before falling back to the repository.
  let roots := papers ++ [FilePath.mk "."]
  let sources := (← trackedFiles "*.lean").filter (isProof papers)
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

/-- Limit how many module environments Lake holds in memory at once.
Lake reports the diagnostics and fails the command on any finding. -/
def lint (modules : Array Name) : IO Unit := do
  let linters := ".unusedVariables,.unusedSimpArgs,.deprecated,.extra.unreachableTactic"
  let batchSize := 12
  for start in [0:modules.size:batchSize] do
    let batch := modules.extract start (start + batchSize)
    run "lake" (#["lint", "--lint-only", linters] ++ batch.map toString)

/-! ## Transitive axioms -/

def choiceFreeRoots := #[
  `Comparison,
  `Papers.arxiv_2606_21698,
  `Papers.symbolic_execution_formally_explained,
  `Papers.katamaran,
  `Papers.compositional_symbolic_por,
  `Papers.jones_optimal_partial_evaluation,
  `Papers.higher_order_pattern_anti_unification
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

def loadProofs (modules : Array Name) (roots : Lean.SearchPath := [buildDir]) : IO Environment := do
  initSearchPath (← findSysroot) roots
  -- The axiom audit needs persistent environment extensions.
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

/-- Only tracked Lean sources contribute targets. Ignore directories of figures or notes. -/
def lintTargets (root : FilePath) : IO (List String) := do
  let papers := root / "Papers"
  let files ← trackedFiles (papers / "*.lean").toString
  let slugs := files.filterMap fun file => (file.withExtension "").components[papers.components.length]?
  if slugs.isEmpty then
    throw <| IO.userError s!"No paper modules in {root}"
  return slugs.eraseDups.map fun slug => s!"Papers.{slug}"

def checkStandalone (root : FilePath) (artifacts : Option FilePath := none) : IO Unit := do
  shareDependencies root
  run "lake" #["exe", "PaperLib/cache", "get"] root
  match artifacts with
  | none => run "lake" #["build", "--wfail"] root
  | some artifacts =>
    -- The same package-specific Lean options were used by Bazel. Reject
    -- stale Lake outputs instead of allowing them to mask missing modules.
    let destination := root / ".lake/build/lib/lean"
    let files ← trackedFiles (root / "Papers/*.lean").toString
    if files.isEmpty then throw <| IO.userError s!"No proof sources under {root}"
    let sourceRoots : Lean.SearchPath := [root]
    for file in files do
      let some name ← searchModuleNameOfFileName file sourceRoots
        | throw <| IO.userError s!"Cannot determine module for {file}"
      unless ← (modToFilePath artifacts name "olean").pathExists do
        throw <| IO.userError s!"Standalone Bazel build missed {file}"
    if ← destination.pathExists then
      throw <| IO.userError s!"Unexpected pre-existing standalone Lake outputs at {destination}"
    IO.FS.createDirAll (root / ".lake/build/lib")
    run "ln" #["-s", (← IO.FS.realPath artifacts).toString, destination.toString]
  -- With --no-build, runLinter silently skips custom linters missing from the cache.
  run "lake" #["build", "--wfail", "PaperLib.Meta.Linters"] root
  for target in ← lintTargets root do
    run "lake" #["exe", "runLinter", "--no-build", target] root
  run "lake" #["exe", "module-system", "Papers"] root
  run "lake" #["exe", "axioms", "--root", "Papers"] root

def checkPapers (papers : List FilePath) (artifactRoot : Option FilePath := none) : IO Unit := do
  if papers.isEmpty then
    throw <| IO.userError "No tracked formalization.yaml files"
  papers.forM checkPin
  let scripts ← scriptsDir
  papers.forM (validate scripts)
  for root in papers do
    checkStandalone root (artifactRoot.map (· / root))

end PaperLib

/-! ## Jobs -/

def fast : IO Unit := do
  -- Lean 4.36 reports some deprecations only as build warnings.
  run "lake" #["build", "--wfail"]

  -- Check coverage before lint can build an orphaned module.
  let papers ← paperRoots
  let modules ← builtModules papers
  runExistingChecks
  lint modules

  let env ← loadProofs modules
  checkAxioms env modules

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

-- Bazel supplies the complete module inventory, compiled artifacts, and source
-- search paths. Use the same builtin lint machinery as Lake, without rebuilding.
def bazelLint (modules : Array Name) : IO Unit := do
  if modules.isEmpty then throw <| IO.userError "Empty Bazel proof inventory"
  let lintArgs : Lake.BuiltinLint.Args := {
    lintOnly := true
    linterOverrides := #[
      (`linter.unusedVariables, true),
      (`linter.unusedSimpArgs, true),
      (`linter.deprecated, true),
      (`linter.extra.unreachableTactic, true)]
    mods := modules
  }
  initSearchPath (← findSysroot)
  let status ← Lake.BuiltinLint.run lintArgs
  unless status == 0 do throw <| IO.userError s!"Builtin lint failed: {status}"

def bazelAxioms (modules : Array Name) : IO Unit := do
  if modules.isEmpty then throw <| IO.userError "Empty Bazel proof inventory"
  let env ← loadProofs modules []
  checkAxioms env modules

def paranoid : IO UInt32 := do
  let start ← IO.monoMsNow
  try
    -- Catch missing and malformed manifests before Lake starts the sandboxed build.
    discard <| Lake.Manifest.load "lake-manifest.json"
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
  | "bazel-lint" :: modules =>
    CI.bazelLint (modules.toArray.map String.toName)
    return 0
  | "bazel-axioms" :: modules =>
    CI.bazelAxioms (modules.toArray.map String.toName)
    return 0
  | ["paperlib-bazel", projectRoot, artifactRoot] =>
    IO.Process.setCurrentDir (FilePath.mk projectRoot)
    CI.PaperLib.checkPapers (← CI.paperRoots) (some <| FilePath.mk artifactRoot)
    return 0
  | ["paperlib-bazel", artifactRoot] =>
    CI.PaperLib.checkPapers (← CI.paperRoots) (some <| FilePath.mk artifactRoot)
    return 0
  | ["paperlib"] =>
    CI.PaperLib.checkPapers (← CI.paperRoots)
    return 0
  | _ =>
    IO.eprintln "Usage: lean --run checks/CI.lean fast|paranoid|bazel-lint MODULE...|bazel-axioms MODULE...|paperlib|paperlib-bazel [PROJECT_ROOT] ARTIFACT_ROOT"
    return 2
