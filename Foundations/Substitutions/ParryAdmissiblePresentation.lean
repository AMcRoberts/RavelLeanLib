import Mathlib
import Foundations.AdelicPowerBasis
import Foundations.Substitutions.GreedyWord

/-!
# From any irreducible-Pisot witness to an admissible (nonnegative) presentation

Built directly on the project's own canonical power-basis representation
(`ExactPowerBasisRing`, `QCoordinateState`, `rationalBetaMul`, `qEval`) and
its already-proven telescoping identity `qEval_rationalBetaMul`, rather than
a fresh ad hoc `List`/`Fin n` encoding -- the indexing is the one the project
already uses everywhere else, not reinvented here.
-/

namespace Foundations
namespace Substitutions
namespace ParryAdmissible

open Foundations.FiniteAdelicCarrier.Executable

/-- Subtract a digit from the zeroth coordinate only. -/
def digitSub {n : ℕ} (hn : 0 < n) (x : QCoordinateState n) (d : ℚ) : QCoordinateState n :=
  fun i => if i = ⟨0, hn⟩ then x i - d else x i

/-- `qEval`, unfolded into a plain `Finset.range` sum -- the same shape used
throughout this file, so every lemma here stays in one uniform index type
instead of mixing `Fin n` and `ℕ`. -/
theorem qEval_eq_sum_range (R : ExactPowerBasisRing) (lam : ℝ) (x : QCoordinateState R.rank) :
    qEval R lam x = ∑ i ∈ Finset.range R.rank, (qcoeff x i : ℝ) * lam ^ i := by
  unfold qEval
  rw [Fin.sum_univ_eq_sum_range (f := fun i => (qcoeff x i : ℝ) * lam ^ i)]

theorem qEval_digitSub (R : ExactPowerBasisRing) (hn : 0 < R.rank) (lam : ℝ)
    (x : QCoordinateState R.rank) (d : ℚ) :
    qEval R lam (digitSub hn x d) = qEval R lam x - d := by
  unfold qEval
  have hdiff : (∑ i : Fin R.rank, (qcoeff (digitSub hn x d) i.1 : ℝ) * lam ^ (i : ℕ)) -
      (∑ i : Fin R.rank, (qcoeff x i.1 : ℝ) * lam ^ (i : ℕ)) = -d := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin R.rank)]
    · have e1 : qcoeff (digitSub hn x d) (⟨0, hn⟩ : Fin R.rank).1 = digitSub hn x d ⟨0, hn⟩ :=
        qcoeff_inRange _ _
      have e2 : qcoeff x (⟨0, hn⟩ : Fin R.rank).1 = x ⟨0, hn⟩ := qcoeff_inRange _ _
      rw [e1, e2]
      simp only [digitSub, if_pos rfl, Fin.val_zero, pow_zero]
      push_cast; ring
    · intro i _ hi
      simp only [qcoeff_inRange, digitSub, if_neg hi]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith [hdiff]

/-- One orbit step: multiply by `β` (via `rationalBetaMul`) then subtract a
digit from the zeroth coordinate. -/
def orbitStep (R : ExactPowerBasisRing) (hn : 0 < R.rank) (d : ℚ)
    (x : QCoordinateState R.rank) : QCoordinateState R.rank :=
  digitSub hn (rationalBetaMul R x) d

/-- Run the orbit for a whole digit list, first digit applied first. -/
def orbitAfter (R : ExactPowerBasisRing) (hn : 0 < R.rank) (digits : List ℚ)
    (x0 : QCoordinateState R.rank) : QCoordinateState R.rank :=
  digits.foldl (fun x d => orbitStep R hn d x) x0

/-- The telescoping identity: running `k` orbit steps and evaluating at a
genuine root `lam` is exactly `lam^k * (initial value) - Σ d_i lam^(k-1-i)`,
the digits read most-significant first. Proved by plain induction on the
digit list -- this is the whole mathematical content of "the greedy orbit's
exact algebraic trace", with no search, no choice. -/
theorem qEval_orbitAfter (R : ExactPowerBasisRing) (hn : 0 < R.rank) (lam : ℝ)
    (hroot : lam ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ)) :
    ∀ (digits : List ℚ) (x0 : QCoordinateState R.rank),
      qEval R lam (orbitAfter R hn digits x0) =
        lam ^ digits.length * qEval R lam x0 -
          ∑ i ∈ Finset.range digits.length,
            (digits.getD i 0 : ℝ) * lam ^ (digits.length - 1 - i) := by
  intro digits
  induction digits with
  | nil => intro x0; simp [orbitAfter]
  | cons d rest ih =>
      intro x0
      show qEval R lam (orbitAfter R hn rest (orbitStep R hn d x0)) = _
      rw [ih (orbitStep R hn d x0)]
      unfold orbitStep
      rw [qEval_digitSub R hn lam (rationalBetaMul R x0) d,
        qEval_rationalBetaMul R hn lam hroot x0]
      rw [List.length_cons]
      have hreindex : (∑ i ∈ Finset.range (rest.length + 1),
          ((d :: rest).getD i 0 : ℝ) * lam ^ (rest.length + 1 - 1 - i)) =
          (∑ i ∈ Finset.range rest.length,
              (rest.getD i 0 : ℝ) * lam ^ (rest.length - 1 - i)) +
            (d : ℝ) * lam ^ rest.length := by
        rw [Finset.sum_range_succ']
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [List.getD_cons_succ]
        congr 2
        omega
      rw [hreindex]
      have hpow : lam ^ (rest.length + 1) = lam * lam ^ rest.length := by ring
      rw [hpow]
      ring

/-- Closed-form admissible relation an exact `k`-cycle produces: `rel'_0 =
d_{k-1} + 1`, `rel'_j = d_{k-1-j}` for `j ≥ 1`. Digits stay exact integers
throughout -- the orbit itself runs over `ℚ` (`QCoordinateState`'s own
field), but a genuine greedy digit is always a nonnegative integer, so this
is where that fact gets used, not rounded. -/
def relationOfCycle (digits : List ℤ) : List ℤ :=
  let k := digits.length
  (List.range k).map fun j =>
    if j = 0 then digits.getD (k - 1) 0 + 1 else digits.getD (k - 1 - j) 0

theorem getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

theorem relationOfCycle_nonneg (digits : List ℤ) (hd : ∀ d ∈ digits, 0 ≤ d) :
    ∀ k, 0 ≤ (relationOfCycle digits).getD k 0 := by
  intro k
  unfold relationOfCycle
  by_cases hk : k < digits.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range]
    split
    · next h =>
        have := hd (digits.getD (digits.length - 1) 0) (getD_mem_of_lt digits 0 (by omega))
        omega
    · next h =>
        exact hd _ (getD_mem_of_lt digits 0 (by omega))
  · rw [List.getD_eq_default _ _ (by simpa using hk)]

theorem relationOfCycle_pos_constant (digits : List ℤ) (hd : ∀ d ∈ digits, 0 ≤ d)
    (hne : digits ≠ []) :
    0 < (relationOfCycle digits).getD 0 0 := by
  unfold relationOfCycle
  have hk : 0 < digits.length := List.length_pos_of_ne_nil hne
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range, Nat.sub_zero]
  have hpos := hd (digits.getD (digits.length - 1) 0) (getD_mem_of_lt digits 0 (by omega))
  simp only [List.getD_eq_getElem?_getD] at hpos ⊢
  simp
  linarith

/-- The unit vector `(1, 0, ..., 0)` evaluates to exactly `1` at any point. -/
theorem qEval_unit (R : ExactPowerBasisRing) (hn : 0 < R.rank) (lam : ℝ) :
    qEval R lam (fun i => if i = (⟨0, hn⟩ : Fin R.rank) then 1 else 0) = 1 := by
  unfold qEval
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin R.rank)]
  · have e : qcoeff (fun i : Fin R.rank => if i = ⟨0, hn⟩ then (1 : ℚ) else 0)
        (⟨0, hn⟩ : Fin R.rank).1 = (fun i : Fin R.rank => if i = ⟨0, hn⟩ then (1 : ℚ) else 0)
          ⟨0, hn⟩ := qcoeff_inRange _ _
    rw [e]; simp
  · intro i _ hi
    have e : qcoeff (fun j : Fin R.rank => if j = ⟨0, hn⟩ then (1 : ℚ) else 0) i.1 =
        (fun j : Fin R.rank => if j = ⟨0, hn⟩ then (1 : ℚ) else 0) i := qcoeff_inRange _ _
    rw [e]; simp [if_neg hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The main theorem.** If the orbit started from the unit vector, run for
`k` steps against *any* irreducible-Pisot witness `(β, hroot)` for a ring `R`
of *any* rank, returns to that same unit vector, with every digit along the
way nonnegative, then the recorded digits give an exact admissible relation
`rel'` of length `k` -- nonnegative coefficients, positive constant term --
with `β ^ k = Σ rel'_j β^j` exactly. No search assumption, no `Classical.choice`:
this is a direct consequence of `qEval_orbitAfter` plus the cycle-closure
hypothesis, which a caller must supply (by running the exact, decidable
orbit and checking vector equality, or by any other exact means). -/
theorem relationOfCycle_isRoot
    (R : ExactPowerBasisRing) (hn : 0 < R.rank) (lam : ℝ)
    (hroot : lam ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ))
    (digits : List ℤ) (hk : 0 < digits.length) (hd : ∀ d ∈ digits, 0 ≤ d)
    (hcycle : orbitAfter R hn (digits.map (fun d : ℤ => (d : ℚ)))
        (fun i => if i = (⟨0, hn⟩ : Fin R.rank) then 1 else 0) =
      (fun i => if i = (⟨0, hn⟩ : Fin R.rank) then 1 else 0)) :
    lam ^ digits.length =
      ∑ j : Fin digits.length, ((relationOfCycle digits).getD j.1 0 : ℝ) * lam ^ (j : ℕ) := by
  have htelescope := qEval_orbitAfter R hn lam hroot (digits.map (fun d : ℤ => (d : ℚ)))
    (fun i => if i = (⟨0, hn⟩ : Fin R.rank) then 1 else 0)
  rw [hcycle, qEval_unit R hn lam, List.length_map] at htelescope
  have hgoal : (1 : ℝ) = lam ^ digits.length -
      ∑ i ∈ Finset.range digits.length,
        ((digits.map (fun d : ℤ => (d : ℚ))).getD i 0 : ℝ) * lam ^ (digits.length - 1 - i) := by
    linarith [htelescope]
  have hcast : ∀ i, ((digits.map (fun d : ℤ => (d : ℚ))).getD i 0 : ℝ) = (digits.getD i 0 : ℝ) := by
    intro i
    by_cases hi : i < digits.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
      push_cast; ring
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by simpa using hi)]
      simp
  simp only [hcast] at hgoal
  set k := digits.length with hkdef
  -- Canonical reversal: the forward sum over `relationOfCycle`'s digits
  -- (indexed `j`, entry `digits_{k-1-j}`) is the same multiset of terms as
  -- the backward sum in `hgoal` (indexed `i`, entry `digits_i * lam^(k-1-i)`),
  -- via the one canonical reindexing lemma for this shape: `sum_range_reflect`.
  have hreflect : (∑ i ∈ Finset.range k, (digits.getD i 0 : ℝ) * lam ^ (k - 1 - i)) =
      ∑ j ∈ Finset.range k, (digits.getD (k - 1 - j) 0 : ℝ) * lam ^ j := by
    rw [← Finset.sum_range_reflect (fun j => (digits.getD (k - 1 - j) 0 : ℝ) * lam ^ j) k]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [show k - 1 - (k - 1 - i) = i from by omega]
  rw [hreflect] at hgoal
  rw [Fin.sum_univ_eq_sum_range
    (f := fun j => ((relationOfCycle digits).getD j 0 : ℝ) * lam ^ j)]
  have hsplit : ∀ j ∈ Finset.range k,
      ((relationOfCycle digits).getD j 0 : ℝ) * lam ^ j =
        (digits.getD (k - 1 - j) 0 : ℝ) * lam ^ j +
          (if j = 0 then (1 : ℝ) else 0) * lam ^ j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    unfold relationOfCycle
    rw [← hkdef, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_map, List.getElem_range]
    split
    · next h => rw [h, Nat.sub_zero]; push_cast; ring
    · next h => simp [h]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hindicator : (∑ j ∈ Finset.range k, (if j = 0 then (1 : ℝ) else 0) * lam ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  rw [hindicator]
  linarith [hgoal]


/-- The orbit's evaluation is exactly the generic digit-word recurrence of
`GreedyWord`; this ties the power-basis orbit to the generic closed form. -/
theorem qEval_orbitAfter_eq_greedyApplyWord (R : ExactPowerBasisRing)
    (hn : 0 < R.rank) (lam : ℝ)
    (hroot : lam ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ)) :
    ∀ (digits : List ℚ) (x0 : QCoordinateState R.rank),
      qEval R lam (orbitAfter R hn digits x0) =
        greedyApplyWord lam (digits.map fun d => (d : ℝ)) (qEval R lam x0) := by
  intro digits
  induction digits with
  | nil => intro x0; rfl
  | cons d tail ih =>
      intro x0
      have h1 : orbitAfter R hn (d :: tail) x0 = orbitAfter R hn tail (orbitStep R hn d x0) := rfl
      rw [h1, ih, orbitStep, qEval_digitSub, qEval_rationalBetaMul R hn lam hroot]
      rfl

end ParryAdmissible
end Substitutions
end Foundations
