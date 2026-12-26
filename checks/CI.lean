import Lean

/-!
Run either job from the repository root with Lean 4.36.

    lean --run checks/CI.lean fast
    lean --run checks/CI.lean paranoid

The fast job trusts the local build. The paranoid job runs Lake's own
sandboxed build and never imports the project's compiled modules.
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

/-- A paper's modules are named relative to its own directory. The older
libraries and the cross-paper comparisons are relative to the repository. -/
def builtModules (papers : List FilePath) : IO (Array Name) := do
  let roots := papers ++ [FilePath.mk "."]
  let mut modules := #[]
  for file in ← trackedFiles "*.lean" do
    if file.toString.startsWith "checks/" || file.fileName == some "lakefile.lean" then
      continue

    let some name ← searchModuleNameOfFileName file roots
      | throw <| IO.userError s!"Cannot determine module name for {file}"
    unless ← (modToFilePath buildDir name "olean").pathExists do
      throw <| IO.userError s!"Root build missed tracked module {file}"
    if modules.contains name then
      throw <| IO.userError s!"Duplicate module {name}"
    modules := modules.push name

  if modules.isEmpty then
    throw <| IO.userError "Empty proof module inventory"
  return modules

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
  let flags := linters.toList.map fun name => (name.toString.dropPrefix "linter").toString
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

/-- Read each module's recorded warnings once, even when several batches imported it. -/
def checkWarnings (env : Environment) (modules : Array Name) : IO Unit := do
  let mut failed := false
  for (name, entries) in Linter.getAllLints env do
    unless modules.contains name do continue
    let mut remaining := knownUnreachable name
    for entry in entries do
      unless linters.contains entry.linter do continue
      IO.print entry.message.toString
      let pos := entry.message.pos
      let location := (pos.line, pos.column)
      if entry.linter == `linter.extra.unreachableTactic && remaining.contains location then
        remaining := remaining.erase location
      else
        failed := true
  if failed then
    throw <| IO.userError "New lint warning"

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

def ifm : FilePath := "arxiv/2606.21698"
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

/-- All papers share one revision. Reuse the checkout iFM needs for its build. -/
def scriptsDir : IO FilePath := do
  let dir := ifm / ".lake/packages/PaperLib"
  unless ← dir.pathExists do
    run "git" #["init", dir.toString]
    run "git" #["remote", "add", "origin", repository] dir
    run "git" #["fetch", "--depth=1", "origin", revision] dir
    run "git" #["checkout", "--detach", revision] dir

  let head ← IO.Process.run { cmd := "git", args := #["rev-parse", "HEAD"], cwd := some dir }
  unless head.trimAscii.toString == revision do
    throw <| IO.userError "Unexpected PaperLib checkout"
  return (← IO.FS.realPath dir) / "scripts"

def validatePapers (papers : List FilePath) : IO Unit := do
  unless papers.contains ifm do
    throw <| IO.userError "Missing iFM manifest"
  papers.forM checkPin

  let scripts ← scriptsDir
  let validate := (scripts / "formalization_yaml.py").toString
  let checkOptions := (scripts / "check_source_options.py").toString
  for root in papers do
    run "python3" #[validate, "validate", "formalization.yaml"] root
    run "python3" #[checkOptions, "Papers"] root

def checkIFM : IO Unit := do
  run "lake" #["exe", "PaperLib/cache", "get"] ifm
  run "lake" #["build"] ifm
  run "lake" #["exe", "runLinter", "--no-build", "Papers.arxiv_2606_21698"] ifm
  run "lake" #["exe", "module-system", "Papers"] ifm
  run "lake" #["exe", "axioms", "--root", "Papers"] ifm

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

  PaperLib.validatePapers papers
  PaperLib.checkIFM

/-- Lake can return 1 for both a rejection and a failed sandbox startup.
Forward stderr as it arrives and distinguish Bubblewrap's own diagnostics. -/
def replayKernels : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["check", "--paranoid"]
    stderr := .piped
  }
  let mut sandboxFailed := false
  repeat
    let line ← child.stderr.getLine
    if line.isEmpty then break
    IO.eprint line
    if line.contains "bwrap:" then sandboxFailed := true

  let status ← child.wait
  if sandboxFailed || status == 2 then
    IO.eprintln "Sandbox or Lake setup failed — not checked"
    return 2
  if status != 0 then
    IO.eprintln "Check failed — see build, export and kernel results above"
  return status

def paranoid : IO UInt32 := do
  let start ← IO.monoMsNow
  try
    run "bwrap" #["--ro-bind", "/", "/", "true"]
    replayKernels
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
