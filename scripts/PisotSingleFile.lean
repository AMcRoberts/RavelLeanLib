import Lean

/-! Generate a single-file copy of the project proof from the recorded import closure.
Run from the repository root using `lean --run scripts/PisotSingleFile.lean > PisotMonolith.lean`.
Optional arguments: a closure file, a title, and further declarations whose axioms to print
(the v0.2 route monoliths use `scripts/*_rust_closure.txt`).
-/

open Lean Parser

def main (args : List String) : IO Unit := do
  let closurePath := args.headD "scripts/pisot_closure.txt"
  let title := (args.drop 1).headD "RavelLeanLib Pisot proof monolith"
  let extra := args.drop 2
  let closure ← IO.FS.readFile closurePath
  let modules := closure.splitOn "\n" |>.filter (!·.isEmpty)
  let revision ← IO.Process.run { cmd := "git", args := #["rev-parse", "HEAD"] }
  let toolchain ← IO.FS.readFile "lean-toolchain"
  let out ← IO.getStdout
  out.putStrLn s!"/- {title}\nSource revision: {revision.trimAscii}\nToolchain: {toolchain.trimAscii}\nMathlib is pinned by lake-manifest.json at the source revision.\nSee UNLICENSE and BIBLIOGRAPHY.md in the repository.\n-/"
  out.putStrLn "import Mathlib\n\nset_option autoImplicit false"
  -- In a single environment the newer `Foundations` word operations would shadow
  -- names opened from `Foundations.WordSubstitution`. Emit the older clients first.
  let mut phases : Std.HashMap String Nat := {}
  let mut chunks : Array (Array String) := #[#[], #[], #[]]
  for (name, index) in modules.zipIdx do
    let path := String.intercalate "/" (name.splitOn ".") ++ ".lean"
    let source ← IO.FS.readFile path
    let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext source path)
    if messages.hasErrors then
      throw <| IO.userError s!"invalid import header in {path}"
    let `(Module.header| $[module%$moduleTk?]? $[prelude%$preludeTk?]? $imports*) := header
      | throw <| IO.userError s!"cannot flatten the module header in {path}"
    if moduleTk?.isSome || preludeTk?.isSome then
      throw <| IO.userError s!"expected an ordinary Mathlib module in {path}"
    let mut phase := if name == "Foundations.WordSubstitution.FiniteSubstitution" then 2
      else if name == "Foundations.Dynamics.RecurrenceWordArithmetic" then 1 else 0
    for dep in Elab.headerToImports header do
      let dependency := dep.module.toString
      if let some earlier := phases[dependency]? then
        phase := max phase earlier
      else unless #["Init", "Lean", "Std", "Mathlib"].contains dep.module.getRoot.toString do
        throw <| IO.userError s!"unlisted or out-of-order dependency {dependency} in {path}"
    let scope := s!"RavelModule{index + 1}"
    let mut body := s!"\n/- Source: {name} -/\nsection {scope}\n"
    let mut start : String.Pos.Raw := 0
    for entry in imports do
      let some pos := entry.raw.getPos? | throw <| IO.userError s!"missing import offset in {path}"
      let some stop := entry.raw.getTailPos? | throw <| IO.userError s!"missing import end in {path}"
      body := body ++ start.extract source pos
      start := stop
    body := body ++ start.extract source source.rawEndPos ++ s!"\nend {scope}\n"
    chunks := chunks.modify phase (·.push body)
    phases := phases.insert name phase
  for group in chunks do
    for body in group do
      out.putStr body
  unless closurePath.endsWith "adelic_sadic_closure.txt" do
    out.putStrLn "\n#print axioms PisotSpec.main_theorem"
    out.putStrLn "#print axioms PisotSpec.Resolution.irreduciblePisot_tiling_spectrum"
  for x in extra do
    out.putStrLn s!"#print axioms {x}"
