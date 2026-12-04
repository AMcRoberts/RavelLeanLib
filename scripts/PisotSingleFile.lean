import Lean

/-! Generate a single-file copy of the project proof from the recorded import closure.
Run from the repository root using `lean --run scripts/PisotSingleFile.lean > PisotMonolith.lean`.
-/

open Lean Parser

def main : IO Unit := do
  let closure ← IO.FS.readFile "scripts/pisot_closure.txt"
  let modules := closure.splitOn "\n" |>.filter (!·.isEmpty)
  let revision ← IO.Process.run { cmd := "git", args := #["rev-parse", "HEAD"] }
  let toolchain ← IO.FS.readFile "lean-toolchain"
  let out ← IO.getStdout
  out.putStrLn s!"/- RavelLeanLib Pisot proof monolith\nSource revision: {revision.trimAscii}\nToolchain: {toolchain.trimAscii}\nMathlib is pinned by lake-manifest.json at the source revision.\nSee UNLICENSE and BIBLIOGRAPHY.md in the repository.\n-/"
  out.putStrLn "import Mathlib\n\nset_option autoImplicit false"
  let mut done : Std.HashSet String := {}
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
    for dep in Elab.headerToImports header do
      let dependency := dep.module.toString
      unless done.contains dependency || #["Init", "Lean", "Std", "Mathlib"].contains dep.module.getRoot.toString do
        throw <| IO.userError s!"unlisted or out-of-order dependency {dependency} in {path}"
    let scope := s!"RavelModule{index + 1}"
    out.putStrLn s!"\n/- Source: {name} -/\nsection {scope}"
    let mut start : String.Pos.Raw := 0
    for entry in imports do
      let some pos := entry.raw.getPos? | throw <| IO.userError s!"missing import offset in {path}"
      let some stop := entry.raw.getTailPos? | throw <| IO.userError s!"missing import end in {path}"
      out.putStr (start.extract source pos)
      start := stop
    out.putStr (start.extract source source.rawEndPos)
    out.putStrLn s!"\nend {scope}"
    done := done.insert name
  out.putStrLn "\n#print axioms PisotSpec.main_theorem"
  out.putStrLn "#print axioms PisotSpec.Resolution.irreduciblePisot_tiling_spectrum"
