import Lean

/- From the repository root: lean --run checks/CI.lean fast|paranoid -/
open Lean System

namespace CI

def run (cmd : String) (args : Array String) (cwd : FilePath := ".") : IO Unit := do
  IO.println s!"[{cwd}] {cmd} {String.intercalate " " args.toList}"
  (← IO.getStdout).flush
  let child ← IO.Process.spawn { cmd, args, cwd := some cwd }
  let code ← child.wait
  unless code == 0 do throw <| IO.userError s!"{cmd} exited with {code}"

def tracked (pattern : String) : IO (Array String) := do
  let files ← IO.Process.run { cmd := "git", args := #["ls-files", "-z", "--", pattern] }
  return ((files.splitOn "\x00").filter (· != "")).toArray

def buildDir : FilePath := ".lake/build/lib/lean"

-- Check immediately after the default build, before explicit lint targets can
-- build an otherwise orphaned module.
def inventory (roots : Array String) : IO (Array Name) := do
  let mut mods := #[]
  for path in ← tracked "*.lean" do
    if path.startsWith "checks/" || (FilePath.mk path).fileName == some "lakefile.lean" then
      continue
    let root := (roots.find? fun r => path.startsWith (r ++ "/")).getD ""
    let stem := ((path.dropPrefix (root ++ "/")).dropSuffix ".lean").toString
    unless ← (buildDir / (stem ++ ".olean")).pathExists do
      throw <| IO.userError s!"Root build missed tracked module {path}"
    let mod := (stem.replace "/" ".").toName
    if mods.contains mod then throw <| IO.userError s!"Duplicate module {mod}"
    mods := mods.push mod
  if mods.isEmpty then throw <| IO.userError "Empty proof module inventory"
  return mods

def linters := #[`linter.unusedVariables, `linter.unusedSimpArgs,
  `linter.deprecated, `linter.extra.unreachableTactic]

def lint (mods : Array Name) : IO Unit := do
  let spec := String.intercalate "," (linters.toList.map fun n => (n.toString.dropPrefix "linter").toString)
  -- In code-quality mode findings are data. Every nonzero exit is fatal.
  -- Bound peak memory while Lake loads each target's imports.
  for i in [0:mods.size:12] do
    run "lake" (#["lint", "--lint-only", spec, "--code-quality"] ++
      (mods.extract i (i + 12)).map toString)

def knownUnreachable (mod : Name) : List (Nat × Nat) :=
  match mod with
  | `Papers.arxiv_2611_28916.Allocation => [(42,42)]
  | `Papers.jones_optimal_partial_evaluation.Context => [(31,40)]
  | `Papers.jones_optimal_partial_evaluation.DBLookup => [(62,28), (62,36), (62,44)]
  | `Papers.jones_optimal_partial_evaluation.Renaming => [(44,68)]
  | `Papers.jones_optimal_partial_evaluation.Scott =>
    [(134,42), (199,28), (199,36), (199,44), (199,63)]
  | `Papers.jones_optimal_partial_evaluation.Substitution => [(30,67), (38,67), (66,69)]
  | _ => []

-- Read the same persisted text-linter entries Lake uses. Each imported
-- module is checked once, even if several batches reported its warnings.
def checkWarnings (env : Environment) (mods : Array Name) : IO Unit := do
  let mut failed := false
  for (mod, entries) in Linter.getAllLints env do
    unless mods.contains mod do continue
    let mut allowed := knownUnreachable mod
    for e in entries do
      unless linters.contains e.linter do continue
      IO.print e.message.toString
      let pos := (e.message.pos.line, e.message.pos.column)
      if e.linter == `linter.extra.unreachableTactic && allowed.contains pos then
        allowed := allowed.erase pos
      else
        failed := true
  if failed then throw <| IO.userError "New lint warning"

def noChoice := #[`Comparison, `Papers.arxiv_2606_21698,
  `Papers.symbolic_execution_formally_explained, `Papers.katamaran,
  `Papers.compositional_symbolic_por, `Papers.jones_optimal_partial_evaluation]

def audit (mods : Array Name) : IO Unit := do
  initSearchPath (← findSysroot) [buildDir]
  unsafe enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  Lean.Core.CoreM.toIO' (ctx := { fileName := "", fileMap := default }) (s := { env }) do
    for mod in mods do
      let some idx := env.header.moduleNames.idxOf? mod
        | throwError "Missing module {mod}"
      let names := env.header.moduleData[idx]!.constNames
      for name in names do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound ||
              (ax == ``Classical.choice && !noChoice.any (·.isPrefixOf mod)) do
            throwError "{mod}: {name} uses unexpected axiom {ax}"
      IO.println s!"Audited {mod}: {names.size} declarations"
  checkWarnings env mods

def ifm : FilePath := "arxiv/2606.21698"
def pin := "6fbdced1be1cb1154052f19f5ca64052e32dc819"

def paperlib (roots : Array String) : IO Unit := do
  let policy := ifm / ".lake/packages/PaperLib"
  unless roots.contains ifm.toString do throw <| IO.userError "Missing iFM manifest"
  for root in roots do
    let manifest ← IO.ofExcept <| Json.parse (← IO.FS.readFile (FilePath.mk root / "lake-manifest.json"))
    let deps ← IO.ofExcept <| manifest.getObjValAs? (Array Json) "packages"
    unless deps.any (fun d => (d.getObjValAs? String "name").toOption == some "PaperLib" &&
        (d.getObjValAs? String "rev").toOption == some pin) do
      throw <| IO.userError s!"Unexpected PaperLib pin in {root}"
  unless ← policy.pathExists do
    run "git" #["init", policy.toString]
    run "git" #["remote", "add", "origin", "https://github.com/google-deepmind/formal-papers"] policy
    run "git" #["fetch", "--depth=1", "origin", pin] policy
    run "git" #["checkout", "--detach", pin] policy
  let head ← IO.Process.run { cmd := "git", args := #["rev-parse", "HEAD"], cwd := some policy }
  unless head.trimAscii.toString == pin do throw <| IO.userError "Unexpected PaperLib checkout"
  let scripts := (← IO.FS.realPath policy) / "scripts"
  for root in roots do
    run "python3" #[(scripts / "formalization_yaml.py").toString, "validate", "formalization.yaml"] root
    run "python3" #[(scripts / "check_source_options.py").toString, "Papers"] root
  run "lake" #["exe", "PaperLib/cache", "get"] ifm
  run "lake" #["build"] ifm
  run "lake" #["exe", "runLinter", "--no-build", "Papers.arxiv_2606_21698"] ifm
  run "lake" #["exe", "module-system", "Papers"] ifm
  run "lake" #["exe", "axioms", "--root", "Papers"] ifm

def fast : IO Unit := do
  -- Lean 4.36 emits deprecated declaration uses as ordinary warnings,
  -- outside the persisted lint log. The default build is warning-free.
  run "lake" #["build", "--wfail"]
  let roots := (← tracked "*/formalization.yaml").map fun p => (p.dropSuffix "/formalization.yaml").toString
  let mods ← inventory roots
  for file in ← tracked "checks/*.lean" do
    if file != "checks/CI.lean" then run "lake" #["env", "lean", file]
  lint mods
  audit mods
  paperlib roots

def paranoid : IO UInt32 := do
  let start ← IO.monoMsNow
  try
    run "bwrap" #["--ro-bind", "/", "/", "true"]
    let child ← IO.Process.spawn { cmd := "lake", args := #["check", "--paranoid"], stderr := .piped }
    let mut sandboxError := false
    repeat
      let line ← child.stderr.getLine
      if line.isEmpty then break
      IO.eprint line
      if line.contains "bwrap:" then sandboxError := true
    let status ← child.wait
    if sandboxError || status == 2 then
      IO.eprintln "Sandbox or Lake setup failed — not checked"
      return 2
    if status != 0 then IO.eprintln "Check failed — see build, export and kernel results above"
    return status
  catch e =>
    IO.eprintln s!"Setup failed — not checked: {e}"
    return 2
  finally
    IO.println s!"Elapsed: {(← IO.monoMsNow) - start} ms"

end CI

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fast"] => CI.fast; return 0
  | ["paranoid"] => CI.paranoid
  | _ => IO.eprintln "Usage: lean --run checks/CI.lean fast|paranoid"; return 2
