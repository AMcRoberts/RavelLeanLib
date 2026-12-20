/- Ravel Project, various models
Determining simultaneous return and filtration tests on open charts.
See docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Toric
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Return

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Topology
noncomputable section

variable {K L : Type} [NontriviallyNormedField K] [CharZero K] [Fintype L]

/-- Two toric branches. Each tuple has been multiplied by its
nonzero parameter to remove the two denominators. -/
def toricRoots (split : Bool) (q t : K) : Fin 5 → K :=
  if split then roots (t^2) q 1 (q*t^2) else roots t (t*q) (t^2) q

/-- All labels and either toric rank. -/
def cyclicAt (q : L → K) (x : L × Fin 4 → K) : Prop :=
  ∀ l : L, x (l,0) ≠ 0 ∧ ∀ b : Bool,
    (orbit (toricRoots b (q l) (x (l,0)))
      (graph (x (l,1)) (x (l,2)) (x (l,3)))).det ≠ 0

theorem toric_dense (q : L → K) (nq : ∀ l, q l ≠ 0) (sq : ∀ l, (q l)^2 ≠ 1) :
    Dense {x | cyclicAt q x} := by
  intro p
  rw [mem_closure_iff]
  intro s hs hp
  have neigh := hs.mem_nhds hp
  rw [nhds_pi,Filter.mem_pi'] at neigh
  obtain ⟨J,t,around,sub⟩ := neigh
  have inf (i) : (t i).Infinite := infinite_of_mem_nhds _ (around i)
  obtain ⟨x,hx,_,ok⟩ := toric_grid q nq t inf 1 one_ne_zero
  refine ⟨x,sub (fun i _ => hx i (Set.mem_univ _)),?_⟩
  intro l
  obtain ⟨reg,good⟩ := ok l
  refine ⟨reg.1,fun b => ?_⟩
  cases b
  · exact graph_cyclic (toric_one (nq l) (sq l) reg) good
  · exact graph_cyclic (toric_two (nq l) (sq l) reg) good

/-- Any nonzero function in a faithfully evaluated ring can be
tested on the same locus. This covers continuous analytic readings
rather than only polynomial restrictions. -/
theorem determining {R Y : Type} [CommRing R] [TopologicalSpace Y]
    (q : L → K) (nq : ∀ l, q l ≠ 0) (sq : ∀ l, (q l)^2 ≠ 1)
    (coords : Y → L × Fin 4 → K) (free : IsOpenMap coords)
    (eval : Y → R →+* K)
    (continuous : ∀ d, Continuous (fun y => eval y d))
    (faithful : ∀ d, (∀ y, eval y d = 0) → d = 0)
    (d : R) (nz : d ≠ 0) :
    ∃ y, eval y d ≠ 0 ∧ cyclicAt q (coords y) := by
  have find : ∃ y, eval y d ≠ 0 := by
    by_contra! bad
    exact nz (faithful d bad)
  have dense := (toric_dense q nq sq).preimage free
  have op : IsOpen {y | eval y d ≠ 0} := isOpen_ne_fun (continuous d) continuous_const
  obtain ⟨y,hy⟩ := find
  exact (mem_closure_iff.mp (dense y)) _ op hy

omit [CharZero K] [Fintype L] in
theorem filtered_row_zero {q : L → K} {x : L × Fin 4 → K}
    (ok : cyclicAt q x) (l : L) (b : Bool)
    (row : Fin 5 → K) (eigenvalue : K)
    (eigen : ∀ i, row i * toricRoots b (q l) (x (l,0)) i = eigenvalue * row i)
    (low : row ⬝ᵥ graph (x (l,1)) (x (l,2)) (x (l,3)) = 0) :
    row = 0 :=
  eigenrow_zero ((ok l).2 b) row eigenvalue eigen low

/-- Version of arithmetic_to_jet with density derived on an open
period chart. No regularity of the centre is assumed. -/
theorem toric_jet {R Y : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [TopologicalSpace Y] {T J D H Q : Type} [Fintype T] [Fintype J]
    [DecidableEq J] [Fintype D] [Fintype H]
    (q : L → K) (nq : ∀ l, q l ≠ 0) (sq : ∀ l, (q l)^2 ≠ 1)
    (coords : Y → L × Fin 4 → K) (free : IsOpenMap coords)
    (eval : Y → R →+* K)
    (continuous : ∀ d, Continuous (fun y => eval y d))
    (faithful : ∀ d, (∀ y, eval y d = 0) → d = 0)
    (C : D → T → R) (A : H → T × J → R) (out : Q → T × J → R)
    (arithmetic : ∀ y, cyclicAt q (coords y) → ArithmeticPoint (eval y) C A out)
    (ideal : Ideal R) (proper : ideal ≠ ⊤) :
    ∃ n : ℕ, ∃ v : T × J → R ⧸ (ideal^(n+1)), ∃ b : Q,
      (∀ d j, ∑ t, Ideal.Quotient.mk (ideal^(n+1)) (C d t) * v (t,j) = 0) ∧
      (∀ h, readRow (Ideal.Quotient.mk (ideal^(n+1))) (A h) v = 0) ∧
      readRow (Ideal.Quotient.mk (ideal^(n+1))) (out b) v ≠ 0 := by
  refine arithmetic_to_jet (K:=K) C A out ?_ ideal proper
  intro d nd
  obtain ⟨y,h,cy⟩ := determining q nq sq coords free eval continuous faithful d nd
  exact ⟨eval y,h,arithmetic y cy⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
