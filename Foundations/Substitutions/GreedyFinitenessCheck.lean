import Foundations.Substitutions.GreedyFiniteness
import Foundations.Substitutions.GreedyCertOracle

/-!
# The executable finiteness check

For a certified relation, decide whether every element of `ℤ[β] ∩ [0,1)` has a finite greedy
expansion (the Frougny–Solomyak / Akiyama finiteness property).  The check enumerates the
explicit absorbing box, filters it to `[0,1)` by exact bisection signs, and runs the exact
integer greedy map to `0` with a fuel; soundness follows from absorption.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable Foundations.RootIsolation ParryReturn

variable {rel : List ℤ}

/-- General form of the scanner's digit law: valid for every vector with real value in `[0,1]`. -/
theorem scanDigit_eq_gen (D : GreedyMethodDomain rel) (O : SignOracle rel) (hO : O.Correct D)
    (bound : ℕ) (hbound : D.β ≤ bound) (z : Fin rel.length → ℤ)
    (h0 : 0 ≤ greedyRealEval z D.β) (h1 : greedyRealEval z D.β ≤ 1) :
    scanDigit D.pos O bound z = ⌊D.β * greedyRealEval z D.β⌋₊ := by
  set x := greedyRealEval z D.β with hxdef
  have hx : 0 ≤ D.β * x := mul_nonneg (by linarith [D.one_lt]) h0
  have hfl : ⌊D.β * x⌋₊ ≤ bound + 1 := by
    have : D.β * x ≤ D.β := by nlinarith [D.one_lt]
    have h2 : ⌊D.β * x⌋₊ ≤ ⌊D.β⌋₊ := Nat.floor_le_floor this
    have h3 : ⌊D.β⌋₊ ≤ bound := Nat.floor_le_of_le hbound |>.trans le_rfl
    omega
  unfold scanDigit
  have hfilter : ∀ j, (0 ≤ O.sign (greedyStep rel D.pos ((j + 1 : ℕ) : ℤ) z)) ↔
      (j + 1 ≤ ⌊D.β * x⌋₊) := by
    intro j
    rw [hO, greedyRealEval_step rel D.pos D.β _ _ D.root]
    push_cast
    constructor
    · intro h
      exact (Nat.le_floor_iff hx).mpr (by push_cast; linarith)
    · intro h
      have := (Nat.le_floor_iff hx).mp h
      push_cast at this
      linarith
  have : ((List.range (bound + 1)).filter fun j =>
      0 ≤ O.sign (greedyStep rel D.pos ((j + 1 : ℕ) : ℤ) z)) =
      ((List.range (bound + 1)).filter fun j => decide (j + 1 ≤ ⌊D.β * x⌋₊)) := by
    apply List.filter_congr
    intro j _
    simp only [decide_eq_decide]
    exact hfilter j
  rw [this]
  exact count_range_succ_le _ _ hfl

/-! ### The checker -/

section check

variable (C : GreedyBoundCertificate rel) (hc : C.check = true) (hlaw : GreedyMethod.InternalLaw rel)

/-- The greedy digit of a vector, read from exact bisection signs. -/
def fdig (z : Fin rel.length → ℤ) : ℕ :=
  scanDigit (GreedyMethod.length_pos hlaw) (certOracle C hc hlaw) ⌈C.slab.upper⌉₊ z

/-- The exact integer greedy map. -/
def fstep (z : Fin rel.length → ℤ) : Fin rel.length → ℤ :=
  greedyStep rel (GreedyMethod.length_pos hlaw) (fdig C hc hlaw z : ℤ) z

/-- Membership of `[0,1)`, by exact bisection signs. -/
def fdomain (z : Fin rel.length → ℤ) : Bool :=
  decide (0 ≤ (certOracle C hc hlaw).sign z ∧
    ¬ 0 ≤ (certOracle C hc hlaw).sign (z - scanStart rel))

/-- Fuel-bounded test that the exact greedy orbit reaches `0`. -/
def reachesZero : ℕ → (Fin rel.length → ℤ) → Bool
  | 0, v => decide (v = 0)
  | f + 1, v => decide (v = 0) || reachesZero f (fstep C hc hlaw v)

/-- All integer vectors of length `n` with entries in `vals`, as an explicit list. -/
def allVecs : (n : ℕ) → List ℤ → List (Fin n → ℤ)
  | 0, _ => [fun i => i.elim0]
  | n + 1, vals => vals.flatMap fun x => (allVecs n vals).map fun v => Fin.cons x v

theorem mem_allVecs : ∀ (n : ℕ) (vals : List ℤ) (z : Fin n → ℤ),
    z ∈ allVecs n vals ↔ ∀ i, z i ∈ vals
  | 0, vals, z => by
    simp only [allVecs, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, vals, z => by
    simp only [allVecs, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, v, hv, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using (mem_allVecs n vals v).1 hv j
    · intro h
      refine ⟨z 0, h 0, Fin.tail z, (mem_allVecs n vals _).2 (fun j => h j.succ), ?_⟩
      exact Fin.cons_self_tail z

/-- The window of coordinates `[-R, R]`. -/
def window (R : ℕ) : List ℤ := (List.range (2 * R + 1)).map (fun k : ℕ => ((k : ℤ) - (R : ℤ)))

theorem mem_window (R : ℕ) (x : ℤ) : x ∈ window R ↔ |x| ≤ R := by
  unfold window
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have := List.mem_range.1 hk
    rw [abs_le]; omega
  · intro h
    rw [abs_le] at h
    refine ⟨(x + R).toNat, List.mem_range.2 ?_, ?_⟩ <;> omega

/-- **The finiteness check.**  Every vector of the absorbing box with real value in `[0,1)`
reaches `0` within `fuel` exact greedy steps. -/
def finitenessCheck (fuel : ℕ) : Bool :=
  (allVecs rel.length (window C.absorbRadius)).all fun z =>
    !fdomain C hc hlaw z || reachesZero C hc hlaw fuel z

theorem reachesZero_spec (f : ℕ) (v : Fin rel.length → ℤ)
    (h : reachesZero C hc hlaw f v = true) : ∃ j, (fstep C hc hlaw)^[j] v = 0 := by
  induction f generalizing v with
  | zero => exact ⟨0, by simpa [reachesZero] using h⟩
  | succ f ih =>
    simp only [reachesZero, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

theorem greedyRealEval_sub_unit (D : GreedyMethodDomain rel) (z : Fin rel.length → ℤ) :
    greedyRealEval (z - scanStart rel) D.β = greedyRealEval z D.β - 1 := by
  have h1 : greedyRealEval (scanStart rel) D.β = 1 := by
    have := greedyRealEval_unit rel D.pos D.β
    exact this
  unfold greedyRealEval at *
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h1]

theorem greedyT_mem (D : GreedyMethodDomain rel) (w : Fin rel.length → ℤ)
    (h0 : 0 ≤ greedyRealEval w D.β) (h1 : greedyRealEval w D.β < 1) :
    0 ≤ greedyRealEval (greedyT rel D.pos D.β w) D.β ∧
      greedyRealEval (greedyT rel D.pos D.β w) D.β < 1 := by
  unfold greedyT
  rw [greedyRealEval_step rel D.pos D.β _ _ D.root]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem fdomain_iff (D : GreedyMethodDomain rel) (w : Fin rel.length → ℤ) :
    fdomain C hc hlaw w = true ↔ 0 ≤ greedyRealEval w D.β ∧ greedyRealEval w D.β < 1 := by
  have hO := certOracle_correct C hc hlaw D
  unfold fdomain
  simp only [decide_eq_true_eq]
  rw [hO w, hO (w - scanStart rel), greedyRealEval_sub_unit]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith [not_le.1 h1]⟩
  · rintro ⟨h0, h1⟩; exact ⟨h0, not_le.2 (by linarith)⟩

theorem fstep_eq (D : GreedyMethodDomain rel) (w : Fin rel.length → ℤ)
    (h0 : 0 ≤ greedyRealEval w D.β) (h1 : greedyRealEval w D.β < 1) :
    fstep C hc hlaw w = greedyT rel D.pos D.β w := by
  have hb := C.law_brackets_domain hc hlaw D
  have hbound : D.β ≤ ((⌈C.slab.upper⌉₊ : ℕ) : ℝ) := by
    have := Nat.le_ceil C.slab.upper
    exact hb.2.trans (by exact_mod_cast this)
  have hd := scanDigit_eq_gen D (certOracle C hc hlaw) (certOracle_correct C hc hlaw D)
    _ hbound w h0 h1.le
  unfold fstep fdig greedyT
  rw [hd]
  have hx : 0 ≤ D.β * greedyRealEval w D.β := mul_nonneg (by linarith [D.one_lt]) h0
  rw [Int.natCast_floor_eq_floor hx]

/-- **Soundness of the finiteness check**: if it returns `true`, every element of `ℤ[β] ∩ [0,1)`
has a finite greedy expansion. -/
theorem finitenessCheck_sound (fuel : ℕ) (hcheck : finitenessCheck C hc hlaw fuel = true)
    (D : GreedyMethodDomain rel) (z : Fin rel.length → ℤ)
    (h0 : 0 ≤ greedyRealEval z D.β) (h1 : greedyRealEval z D.β < 1) :
    ∃ k, (greedyT rel D.pos D.β)^[k] z = 0 := by
  have hb := C.law_brackets_domain hc hlaw D
  obtain ⟨k, hk⟩ := C.greedy_absorbed hc D hb z h0 h1
  set w := (greedyT rel D.pos D.β)^[k] z with hw
  have hmem : ∀ j, 0 ≤ greedyRealEval ((greedyT rel D.pos D.β)^[j] z) D.β ∧
      greedyRealEval ((greedyT rel D.pos D.β)^[j] z) D.β < 1 := by
    intro j; induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact greedyT_mem D _ ih.1 ih.2
  have hwd := hmem k
  have hin : w ∈ allVecs rel.length (window C.absorbRadius) :=
    (mem_allVecs _ _ _).2 fun i => (mem_window _ _).2 (hk i)
  have hall := List.all_eq_true.1 hcheck w hin
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hall
  have hdom : fdomain C hc hlaw w = true := (fdomain_iff C hc hlaw D w).2 hwd
  rcases hall with hall | hall
  · rw [hdom] at hall; exact absurd hall (by simp)
  · obtain ⟨j, hj⟩ := reachesZero_spec C hc hlaw fuel w hall
    have hit : ∀ i, (fstep C hc hlaw)^[i] w = (greedyT rel D.pos D.β)^[i] w ∧
        0 ≤ greedyRealEval ((greedyT rel D.pos D.β)^[i] w) D.β ∧
        greedyRealEval ((greedyT rel D.pos D.β)^[i] w) D.β < 1 := by
      intro i; induction i with
      | zero => exact ⟨rfl, hwd⟩
      | succ i ih =>
        obtain ⟨e1, e2, e3⟩ := ih
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e1,
          fstep_eq C hc hlaw D _ e2 e3]
        exact ⟨rfl, greedyT_mem D _ e2 e3⟩
    refine ⟨j + k, ?_⟩
    rw [Function.iterate_add_apply, ← hw, ← (hit j).1]
    exact hj

end check

end Foundations.Substitutions
