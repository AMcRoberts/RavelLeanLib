import Lean

/-! Transitive import closure of project modules, read from Lean import headers.

Usage: `lean --run ImportClosure.lean <source root> <root module>...`

Standard output lists one line per project module in the closure, dependencies first.
Ties are broken by module name, so the order depends only on the sources. Imports that
have no source file under the root are listed on standard error as `external`. -/

open Lean System

structure State where
  done : Std.HashSet Name := {}
  order : Array Name := #[]
  external : Std.HashSet Name := {}

def sourcePath (root : FilePath) (m : Name) : FilePath :=
  (m.components.foldl (fun p c => p / c.toString) root).withExtension "lean"

partial def visit (root : FilePath) (stack : List Name) (m : Name) : StateT State IO Unit := do
  if (← get).done.contains m || (← get).external.contains m then return
  if stack.contains m then throw <| IO.userError s!"import cycle at {m}"
  let path := sourcePath root m
  unless ← path.pathExists do
    modify fun s => { s with external := s.external.insert m }
    return
  let header ← parseImports' (← IO.FS.readFile path) path.toString
  let names := (header.imports.map (·.module)).toList.eraseDups
  for i in names.toArray.qsort (fun a b => a.toString < b.toString) do
    visit root (m :: stack) i
  modify fun s => { s with done := s.done.insert m, order := s.order.push m }

def main (args : List String) : IO UInt32 := do
  let root :: targets@(_ :: _) := args | do
    IO.eprintln "usage: ImportClosure <source root> <root module>..."
    return 2
  let ((), s) ← (targets.forM fun t => visit root [] t.toName).run {}
  for t in targets do
    unless s.done.contains t.toName do
      IO.eprintln s!"no source for {t}"
      return 1
  for m in s.order do IO.println m.toString
  for m in (s.external.toArray.map toString).qsort (· < ·) do IO.eprintln s!"external {m}"
  return 0
