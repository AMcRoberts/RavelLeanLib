import Foundations.Substitutions.Dynamics.SymbolicTrapCapacity

/-! Exhaustive small guarded-graph regression, with no worked substitution cases.
The reference enumerates assignments; the production kernel shares constraints.
All 16^4 guard assignments to the four internal edges on two vertices are tested,
under every coincidence mask, with varying seeds, outside edges and admission.
-/

open Implementation.Substitutions.SymbolicTrapCapacity

private def accepts (assignment : Array Nat) (g : Guard) : Bool :=
  g.any fun cl => cl.all fun (v, a) => assignment[v]! == a

private def concrete (f : Family) (assignment : Array Nat) : Bool := Id.run do
  if !accepts assignment f.admissible then return false
  let mut good := f.coincidence
  for _ in [0:f.coincidence.size] do
    let mut next := good
    for e in f.edges do
      if accepts assignment e.guard then
        let target := match e.target with | none => true | some v => good[v]!
        if target then next := next.set! e.source true
    good := next
  return f.seeds.any fun (v, g) => accepts assignment g && !good[v]!

private def assignments (ds : Array Nat) : Array (Array Nat) :=
  ds.foldl (fun acc d => acc.flatMap fun a => (Array.range d).map fun i => a.push i) #[#[]]

private def check (f : Family) : Except String Unit := do
  let r ← count f
  let xs := assignments f.domains
  let admitted := (xs.filter fun x => accepts x f.admissible).size
  let trapped := (xs.filter fun x => concrete f x).size
  if r.assignments != xs.size || r.admitted != admitted || r.trapped != trapped then
    throw s!"{f.name}: symbolic {repr r}, reference {xs.size}/{admitted}/{trapped}"

private def maskGuard (mask : Nat) : Guard :=
  (Array.range 4).filterMap fun a =>
    if (mask >>> a) % 2 == 1 then some #[(0, a % 2), (1, a / 2)] else none

def main : IO Unit := do
  let mut checked := 0
  for code in [0:16^4] do
    for coin in [0:4] do
      let mut edges : Array Edge := #[]
      for i in [0:4] do
        edges := edges.push ⟨i / 2, some (i % 2), i / 2, i % 2,
          maskGuard ((code / 16^i) % 16)⟩
      if code % 5 == 0 then
        edges := edges.push ⟨0, none, 2, 3, maskGuard ((code / 5) % 16)⟩
      if code % 31 == 0 then edges := edges ++ edges
      let f : Family := {
        name := s!"guard-family-{code}-{coin}"
        domains := #[2, 2]
        coincidence := #[coin % 2 == 1, coin / 2 == 1]
        seeds := #[(0, maskGuard (code % 16)), (1, maskGuard ((code / 3) % 16))]
        edges := edges
        admissible := maskGuard ((code / 7) % 16) }
      match check f with
      | .error e => throw (IO.userError e)
      | .ok _ => checked := checked + 1
  -- Mixed domain sizes and skipped decision variables in model counting.
  for a in [1:6] do
    for b in [1:6] do
      for c in [1:6] do
        let f : Family := {
          domains := #[a, b, c], coincidence := #[false, true]
          seeds := #[(0, #[#[]])]
          edges := #[⟨0, some 1, 0, 0, #[#[(1, b - 1)]]⟩] }
        match check f with
        | .error e => throw (IO.userError e)
        | .ok _ => checked := checked + 1
  IO.println s!"PASS {checked} finite guarded families; exact counts match independent enumeration"
