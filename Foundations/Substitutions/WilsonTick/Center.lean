import Foundations.Substitutions.WilsonTick.Staple

/-! The center-difference term for two Wilson configurations with shared exterior data.

Two configurations `U, U'` (two replicas, or two conditioned copies) give staples `S, S'` at a link
`e`. The one-link comparison (`Radial.center_split`) leaves `β ‖S - S'‖² / |S|²` as the only term
without the radial `1/β` gain. Here that term is bounded on the actual Wilson block.

* `prod3_diff`: for unitary factors, `‖X Y Z - X' Y' Z'‖ ≤ ‖X - X'‖ + ‖Y - Y'‖ + ‖Z - Z'‖`.
* `Xm_diff`: a step factor moves by exactly the link disagreement `dlink`.
* `staple_diff`: one face's staple moves by at most the disagreements of its other three links.
* `center_term`: `‖S - S'‖ ≤ ∑_{p ∈ P} ∑_{j = 1,2,3} d(link p (k p + j))`.
* `center_shared`: if `U, U'` agree on a set of exterior links, those links drop out of the sum.
* `center_sq`: `β ‖S - S'‖² ≤ 3 |P| · ∑_{p, j} β d²`. With `|P|` incident faces, each disagreement
  re-enters the link's comparison with weight `12 · 3 |P| / |S|²` (from `center_split`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson
open scoped Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side}

/-- Unitary factors: products move by at most the sum of the factor moves. -/
theorem prod3_diff (X Y Z X' Y' Z' : G.Mat) (hY : Y * star Y = 1) (hZ : Z * star Z = 1)
    (hX' : star X' * X' = 1) (hY' : star Y' * Y' = 1) :
    ‖X * Y * Z - X' * Y' * Z'‖ ≤ ‖X - X'‖ + ‖Y - Y'‖ + ‖Z - Z'‖ := by
  have e : X * Y * Z - X' * Y' * Z' = (X - X') * (Y * Z) + X' * ((Y - Y') * Z) + (X' * Y') * (Z - Z') := by
    noncomm_ring
  rw [e]
  have hYZ : (Y * Z) * star (Y * Z) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc Z, hZ, one_mul, hY]
  have hXY : star (X' * Y') * (X' * Y') = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star X'), hX', one_mul, hY']
  have n1 : ‖(X - X') * (Y * Z)‖ = ‖X - X'‖ := Gauge.frob_mul_eq _ _ hYZ
  have n2 : ‖X' * ((Y - Y') * Z)‖ = ‖Y - Y'‖ := by
    rw [Gauge.mul_frob_eq _ _ hX', Gauge.frob_mul_eq _ _ hZ]
  have n3 : ‖(X' * Y') * (Z - Z')‖ = ‖Z - Z'‖ := Gauge.mul_frob_eq _ _ hXY
  calc _ ≤ ‖(X - X') * (Y * Z)‖ + ‖X' * ((Y - Y') * Z)‖ + ‖(X' * Y') * (Z - Z')‖ :=
        (norm_add_le _ _).trans (by linarith [norm_add_le ((X - X') * (Y * Z)) (X' * ((Y - Y') * Z))])
    _ = _ := by rw [n1, n2, n3]

lemma Xm_unitary (U : Config G n) (p : Face (Per n)) (k : Fin 4) :
    Xm U p k * star (Xm U p k) = 1 ∧ star (Xm U p k) * Xm U p k = 1 :=
  ⟨G.mat_mul_star _, G.mat_star_mul _⟩

/-- A step factor moves by exactly the link disagreement. -/
lemma Xm_diff (U U' : Config G n) (p : Face (Per n)) (k : Fin 4) :
    ‖Xm U p k - Xm U' p k‖ = dlink U U' (flink p k) := by
  have h := Bm_norm U U' p k
  unfold Bm at h
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  linarith

/-- One face's staple moves by at most the disagreements of its other three links. -/
theorem staple_diff (U U' : Config G n) (p : Face (Per n)) (k : Fin 4) :
    ‖staple U p k - staple U' p k‖ ≤
      dlink U U' (flink p (k + 1)) + dlink U U' (flink p (k + 2)) + dlink U U' (flink p (k + 3)) := by
  have hb := prod3_diff (Xm U p (k + 1)) (Xm U p (k + 2)) (Xm U p (k + 3))
    (Xm U' p (k + 1)) (Xm U' p (k + 2)) (Xm U' p (k + 3))
    (Xm_unitary U p _).1 (Xm_unitary U p _).1 (Xm_unitary U' p _).2 (Xm_unitary U' p _).2
  rw [Xm_diff, Xm_diff, Xm_diff] at hb
  unfold staple
  split_ifs
  · rw [← star_sub, Matrix.star_eq_conjTranspose, Matrix.frobenius_norm_conjTranspose]; exact hb
  · exact hb

/-- **Center term** on the actual Wilson block. -/
theorem center_term (U U' : Config G n) (P : Finset (Face (Per n))) (k : Face (Per n) → Fin 4) :
    ‖∑ p ∈ P, staple U p (k p) - ∑ p ∈ P, staple U' p (k p)‖ ≤
      ∑ p ∈ P, (dlink U U' (flink p (k p + 1)) + dlink U U' (flink p (k p + 2)) +
        dlink U U' (flink p (k p + 3))) := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => staple_diff U U' p (k p))

/-- Shared exterior data: links on which the two configurations agree contribute nothing. -/
lemma dlink_shared (U U' : Config G n) (l : Edge (Site n)) (h : U l = U' l) : dlink U U' l = 0 := by
  simp [dlink, h]

open Classical in
/-- **Shared exterior data**: only the links where `U, U'` differ enter the center term. -/
theorem center_shared (U U' : Config G n) (P : Finset (Face (Per n))) (k : Face (Per n) → Fin 4)
    (Ext : Set (Edge (Site n))) (hE : ∀ l ∈ Ext, U l = U' l) :
    ‖∑ p ∈ P, staple U p (k p) - ∑ p ∈ P, staple U' p (k p)‖ ≤
      ∑ p ∈ P, ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (if flink p (k p + j) ∈ Ext then 0 else dlink U U' (flink p (k p + j))) := by
  refine (center_term U U' P k).trans (Finset.sum_le_sum fun p _ => ?_)
  have hj : ∀ j : Fin 4, dlink U U' (flink p (k p + j)) =
      (if flink p (k p + j) ∈ Ext then 0 else dlink U U' (flink p (k p + j))) := fun j => by
    split_ifs with h
    · exact dlink_shared U U' _ (hE _ h)
    · rfl
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← hj 1, ← hj 2, ← hj 3, add_assoc]

/-- **Squared center term**: each neighbor disagreement re-enters with weight `3 |P|`. -/
theorem center_sq (U U' : Config G n) (P : Finset (Face (Per n))) (k : Face (Per n) → Fin 4)
    {β : ℝ} (hβ : 0 ≤ β) :
    β * ‖∑ p ∈ P, staple U p (k p) - ∑ p ∈ P, staple U' p (k p)‖ ^ 2 ≤
      3 * P.card * ∑ p ∈ P, ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), β * dlink U U' (flink p (k p + j)) ^ 2 := by
  have h0 := center_term U U' P k
  set D : Face (Per n) × Fin 4 → ℝ := fun q => dlink U U' (flink q.1 (k q.1 + q.2))
  have hsum : ∑ p ∈ P, (dlink U U' (flink p (k p + 1)) + dlink U U' (flink p (k p + 2)) +
      dlink U U' (flink p (k p + 3))) = ∑ q ∈ P ×ˢ ({1, 2, 3} : Finset (Fin 4)), D q := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  rw [hsum] at h0
  have hcs := sq_sum_le_card_mul_sum_sq (s := P ×ˢ ({1, 2, 3} : Finset (Fin 4))) (f := D)
  have hcard : (P ×ˢ ({1, 2, 3} : Finset (Fin 4))).card = 3 * P.card := by
    rw [Finset.card_product]; simp [mul_comm]
  rw [hcard] at hcs
  have hD : 0 ≤ ∑ q ∈ P ×ˢ ({1, 2, 3} : Finset (Fin 4)), D q :=
    Finset.sum_nonneg fun q _ => norm_nonneg _
  have hsq : ‖∑ p ∈ P, staple U p (k p) - ∑ p ∈ P, staple U' p (k p)‖ ^ 2 ≤
      (∑ q ∈ P ×ˢ ({1, 2, 3} : Finset (Fin 4)), D q) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hr : ∑ p ∈ P, ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), β * dlink U U' (flink p (k p + j)) ^ 2 =
      β * ∑ q ∈ P ×ˢ ({1, 2, 3} : Finset (Fin 4)), D q ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
  rw [hr]
  push_cast at hcs
  nlinarith [mul_le_mul_of_nonneg_left hsq hβ, mul_le_mul_of_nonneg_left hcs hβ]

end

end Foundations.Substitutions.WilsonTick.Orient
