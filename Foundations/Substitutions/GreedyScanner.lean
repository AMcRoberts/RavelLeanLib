import Foundations.Substitutions.GreedyOrbitConstruction

/-!
# The executable greedy scanner

Exact, integer-vector scan of the greedy orbit of `1` in `ℤ[β]` for a relation
`rel`: the digit of each state is read from exact signs of power-basis vectors at
`β` (a sign oracle), the state is updated by the integer step, and the scan stops
at the first zero state (a finite expansion) or the first repeated state (a
periodic one). Everything here is computable; the oracle is a parameter whose
specification is stated and used in `GreedyScannerCorrect`.
-/

namespace Foundations.Substitutions

/-- The scan's result: the digits before the cut, the cut index `N`, and the
wrap index (`none` at a zero state). -/
structure ScanResult where
  digits : List ℕ
  N : ℕ
  wrap : Option ℕ
  deriving DecidableEq, Repr

/-- A sign oracle: the sign of the real value `Σ vᵢ βⁱ` of an integer vector. -/
structure SignOracle (rel : List ℤ) where
  sign : (Fin rel.length → ℤ) → ℤ

variable {rel : List ℤ}

/-- The greedy digit of a state `v`: the number of `d ∈ [1, bound+1]` with
`β·v − d ≥ 0` at `β`. -/
def scanDigit (hn : 0 < rel.length) (O : SignOracle rel) (bound : ℕ)
    (v : Fin rel.length → ℤ) : ℕ :=
  ((List.range (bound + 1)).filter fun k =>
    0 ≤ O.sign (greedyStep rel hn ((k + 1 : ℕ) : ℤ) v)).length

/-- The scan loop. `seen` is the list of earlier states (in order), `ds` the
digits so far, `v` the current state. Fuel only bounds the loop; the scan
exits at the first zero or repeated state. -/
def scanGo (hn : 0 < rel.length) (O : SignOracle rel) (bound : ℕ) :
    ℕ → List (Fin rel.length → ℤ) → List ℕ → (Fin rel.length → ℤ) → Option ScanResult
  | 0, _, _, _ => none
  | fuel + 1, seen, ds, v =>
    if v = 0 then some ⟨ds, seen.length, none⟩
    else if seen.idxOf v < seen.length then some ⟨ds, seen.length, some (seen.idxOf v)⟩
    else
      let d := scanDigit hn O bound v
      scanGo hn O bound fuel (seen ++ [v]) (ds ++ [d]) (greedyStep rel hn d v)

/-- The initial state: the vector of `1`. -/
def scanStart (rel : List ℤ) : Fin rel.length → ℤ :=
  fun i => if i.1 = 0 then 1 else 0

/-- The scanner. -/
def scan (hn : 0 < rel.length) (O : SignOracle rel) (bound fuel : ℕ) : Option ScanResult :=
  scanGo hn O bound fuel [] [] (scanStart rel)

end Foundations.Substitutions
