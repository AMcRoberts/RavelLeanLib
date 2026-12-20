import Foundations.Substitutions.WilsonTick.RavelPhysicalBlockLoss

/-! # The complete physical crossing square between translated reads -/
namespace Foundations.Substitutions.WilsonTick
open Finset MeasureTheory YangMills Filter
noncomputable section
namespace WilsonStrip
variable {C : ℕ → ℝ} {L s : ℕ} {a : ℝ} (S : WilsonStrip C L s a)

/-- Normalized change of read over b ticks, including the initial cut. -/
def displacement (b : ℕ) := ‖S.readVector 0 - S.readVector b‖^2

theorem displacement_eq (b : ℕ) :
    S.displacement b = 1 - 2*S.V b + S.V (2*b) := by
  rw [displacement,norm_sub_sq_real,survival,survival,read_inner,mul_zero,zero_add,start_one]

theorem integrated_velocity (b : ℕ) :
    a • (∑ i ∈ range b, S.velocity i) = S.readVector 0 - S.readVector b := by
  simp only [velocity,← Finset.smul_sum,sum_range_sub',smul_smul,mul_inv_cancel₀ S.mesh.ne',one_smul]

theorem crossing_square (b : ℕ) :
    a^2 * (∑ i ∈ range b, ∑ j ∈ range b, S.rate (i+j)) = S.displacement b := by
  rw [displacement,← S.integrated_velocity,← real_inner_self_eq_norm_sq,
    real_inner_smul_left,real_inner_smul_right,sum_inner]
  simp_rw [inner_sum,S.velocity_inner]
  ring

theorem mixed_seam {b : ℕ} (fit : 2*(s+2*b) ≤ L) :
    S.displacement b ≤ 1 - S.V b ∧ 1-S.displacement b ≤ 2*S.V b := by
  have h := S.decreasing (i := b) (j := 2*b) (by omega) fit
  rw [displacement_eq]
  constructor <;> linarith [S.V_nn (2*b)]

/-- Between the two choices of where to place the seam, the price
differs by at most the first translated drop. -/
theorem seam_shift {b : ℕ} (fit : 2*(s+2*b+1) ≤ L) :
    0 ≤ S.displacement b - S.jointCharge b ∧
    S.displacement b - S.jointCharge b ≤ 1 - S.V 1 := by
  have h := S.one_step_down (show b ≤ 2*b by omega)
  have j := S.fall (i := b) (by omega)
  have e : S.displacement b - S.jointCharge b =
      a^2 * (∑ i ∈ range b, ∑ k ∈ range b, (S.rate (i+k)-S.rate (i+k+1))) := by
    rw [← crossing_square,← cross_exact,← mul_sub]
    simp only [sum_sub_distrib]
  constructor
  · rw [e]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i hi => sum_nonneg fun k hk =>
      sub_nonneg.mpr (S.rate_fall (by have := mem_range.mp hi; have := mem_range.mp hk; omega)))
  · rw [displacement_eq,jointCharge]
    linarith

/-- All factors are in the same units. In particular the boundary area
does not acquire a separate likelihood multiplier at each intermediate cut. -/
theorem trace_square {b : ℕ} (fit : s+2*b+3 ≤ L) (w : ℝ) :
    (w*C s) * (a^2 * ∑ i ∈ range b, ∑ j ∈ range b, S.rate (i+j)) =
      w * (C s - 2*C (s+b) + C (s+2*b)) := by
  rw [crossing_square,displacement_eq,S.read_ratio (by omega),S.read_ratio fit]
  have h := S.base
  field_simp

theorem retained_area {b : ℕ} (fit : 2*(s+2*b) ≤ L) {w : ℝ} (hw : 0 ≤ w) :
    let mass := w * C s
    mass - 2 * (w * C (s+b)) ≤ mass * S.displacement b ∧
      mass * S.displacement b ≤ mass - w * C (s+b) := by
  have pos := mul_nonneg hw S.base.le
  obtain ⟨h1,h2⟩ := S.mixed_seam fit
  have eq : w * C s * S.V b = w * C (s+b) := by
    rw [S.read_ratio (by have := S.start; omega),mul_assoc,mul_div_cancel₀ _ S.base.ne']
  dsimp only
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 pos,mul_le_mul_of_nonneg_left h2 pos]

end WilsonStrip
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.trace_square
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.seam_shift
