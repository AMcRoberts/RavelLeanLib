import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerDimensionAndPresentation

/-!
# Height boundedness and the balance on the canonical tower

From `canArakelovHeight_telescoping`, with no further input:

* `canHeight_balance_iff`: the canonical height `canArakelovHeight` is bounded on the tower iff
  the partial sums of `balanceDefect r n = 2·canStepExp n − (16 − r)[L : ℚ]` beyond the stable
  depth are bounded. If `canStepExp` is stable at `d_∞`, it is bounded iff
  `2 d_∞ = (16 − r)[L : ℚ]`.
* `bounded_iff_partial_sums` and `eq_zero_of_linear_bounded`: the real-sequence facts behind it.

So the balance is equivalent to a uniform height bound on the tower. Neither side is proved
here.
-/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped BigOperators
noncomputable section

section RealTelescoping

/-- A sequence with telescoping increments from `N` is bounded iff the partial sums of the
increments from `N` are bounded. -/
theorem bounded_iff_partial_sums (h δ : ℕ → ℝ) (N : ℕ)
    (htel : ∀ k : ℕ, h (N + k) - h N = ∑ j ∈ Finset.range k, δ (N + j)) :
    (∃ B : ℝ, ∀ n, |h n| ≤ B) ↔ ∃ C : ℝ, ∀ k : ℕ, |∑ j ∈ Finset.range k, δ (N + j)| ≤ C := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨2 * B, fun k => ?_⟩
    rw [← htel k]
    calc |h (N + k) - h N| ≤ |h (N + k)| + |h N| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB _) (hB _)
      _ = 2 * B := by ring
  · rintro ⟨C, hC⟩
    refine ⟨∑ i ∈ Finset.range N, |h i| + |h N| + C, fun n => ?_⟩
    have hs : 0 ≤ ∑ i ∈ Finset.range N, |h i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rcases lt_or_ge n N with hn | hn
    · have := Finset.single_le_sum (f := fun i => |h i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr hn)
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have := abs_nonneg (h N)
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have e : h (N + k) = h N + (h (N + k) - h N) := by ring
      rw [e, htel k]
      have := abs_add_le (h N) (∑ j ∈ Finset.range k, δ (N + j))
      linarith [hC k]

/-- A linear sequence `k ↦ k * c` is bounded only if `c = 0`. -/
theorem eq_zero_of_linear_bounded (c C : ℝ) (h : ∀ k : ℕ, |(k : ℝ) * c| ≤ C) : c = 0 := by
  by_contra hc
  have hpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |c|)
  have h1 := h k
  rw [abs_mul, Nat.abs_cast] at h1
  have : C < (k : ℝ) * |c| := by rwa [div_lt_iff₀ hpos] at hk
  linarith

end RealTelescoping

section CanonicalHeightBalance
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

/-- The signed balance discrepancy of a step: `2 d_n - (16 - r) [L : ℚ]`. -/
def balanceDefect (r n : ℕ) : ℝ :=
  2 * (canStepExp A d L eq n : ℝ) - ((16 - r : ℕ) : ℝ) * (Module.finrank ℚ L : ℝ)

theorem stepHeightDefect_eq_balanceDefect (r n : ℕ) :
    stepHeightDefect L p (16 - r) (canStepExp A d L eq n) =
      -(Real.log p / (2 * Module.finrank ℚ L)) * balanceDefect A d L eq r n := by
  have hf : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  unfold stepHeightDefect balanceDefect
  field_simp
  ring

/-- **The canonical height is bounded iff the balance discrepancies have bounded partial
sums**, and once `canStepExp` is stable at `d_∞`, **iff `2 d_∞ = (16 - r) [L : ℚ]`.** -/
theorem canHeight_balance_iff :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ((∃ B : ℝ, ∀ n, |canArakelovHeight A d L eq n| ≤ B) ↔
        ∃ C : ℝ, ∀ k : ℕ,
          |∑ j ∈ Finset.range k, balanceDefect A d L eq r (M + 1 + j)| ≤ C) ∧
      ∀ N₀ d_inf : ℕ, (∀ n ≥ N₀, canStepExp A d L eq n = d_inf) →
        ((∃ B : ℝ, ∀ n, |canArakelovHeight A d L eq n| ≤ B) ↔
          2 * d_inf = (16 - r) * Module.finrank ℚ L) := by
  obtain ⟨M, r, hiff, hle, htel⟩ := canArakelovHeight_telescoping A d L eq
  have hκ : Real.log p / (2 * Module.finrank ℚ L) ≠ 0 := by
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hf : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
    exact (div_pos (Real.log_pos hp) (by linarith)).ne'
  -- boundedness ↔ bounded partial sums of balance defects from any base `N ≥ M + 1`
  have key : ∀ N ≥ M + 1, ((∃ B : ℝ, ∀ n, |canArakelovHeight A d L eq n| ≤ B) ↔
      ∃ C : ℝ, ∀ k : ℕ, |∑ j ∈ Finset.range k, balanceDefect A d L eq r (N + j)| ≤ C) := by
    intro N hN
    rw [bounded_iff_partial_sums _ (fun n => stepHeightDefect L p (16 - r) (canStepExp A d L eq n)) N
      (htel N hN)]
    have hs : ∀ k, ∑ j ∈ Finset.range k, stepHeightDefect L p (16 - r) (canStepExp A d L eq (N + j)) =
        -(Real.log p / (2 * Module.finrank ℚ L)) *
          ∑ j ∈ Finset.range k, balanceDefect A d L eq r (N + j) := fun k => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => stepHeightDefect_eq_balanceDefect A d L eq r (N + j)
    simp_rw [hs, abs_mul, abs_neg]
    have hpos : 0 < |Real.log p / (2 * Module.finrank ℚ L)| := abs_pos.mpr hκ
    constructor
    · rintro ⟨C, hC⟩
      exact ⟨C / |Real.log p / (2 * Module.finrank ℚ L)|, fun k => by
        rw [le_div_iff₀ hpos, mul_comm]; exact hC k⟩
    · rintro ⟨C, hC⟩
      exact ⟨|Real.log p / (2 * Module.finrank ℚ L)| * C, fun k =>
        mul_le_mul_of_nonneg_left (hC k) hpos.le⟩
  refine ⟨M, r, hiff, hle, key (M + 1) le_rfl, fun N₀ d_inf hconst => ?_⟩
  rw [key (max (M + 1) N₀) (le_max_left _ _)]
  have hlin : ∀ k, ∑ j ∈ Finset.range k, balanceDefect A d L eq r (max (M + 1) N₀ + j) =
      (k : ℝ) * (2 * (d_inf : ℝ) - ((16 - r : ℕ) : ℝ) * (Module.finrank ℚ L : ℝ)) := fun k => by
    rw [Finset.sum_congr rfl fun j _ => by
      unfold balanceDefect
      rw [hconst _ (le_trans (le_max_right _ _) (Nat.le_add_right _ _))]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hlin]
  constructor
  · rintro ⟨C, hC⟩
    have h0 := eq_zero_of_linear_bounded _ C hC
    have h1 : ((2 * d_inf : ℕ) : ℝ) = (((16 - r) * Module.finrank ℚ L : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1
  · intro hbal
    refine ⟨0, fun k => ?_⟩
    have h1 : (2 * (d_inf : ℝ) - ((16 - r : ℕ) : ℝ) * (Module.finrank ℚ L : ℝ)) = 0 := by
      have := congrArg (fun m : ℕ => (m : ℝ)) hbal
      push_cast at this ⊢
      linarith
    rw [h1, mul_zero, abs_zero]

end CanonicalHeightBalance
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
