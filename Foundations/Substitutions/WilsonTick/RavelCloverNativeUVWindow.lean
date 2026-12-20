import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTick

/-! # Uniform two-sided comparison on every finite window in lattice units -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

theorem weight_window {D r J : ℝ} (dp : 0 < D) (rp : 0 < r) (lo : 2 ≤ r*D)
    (hi : r*D ≤ J) (large : J^2 ≤ D) :
    (Real.log D)^2 ≤ D^8*zoomWeight r ∧
    D^8*zoomWeight r ≤ J^8*(Real.log D)^2 := by
  have jp : 0 < J := by linarith
  have d1 : 1 < D := by nlinarith
  have ld := Real.log_pos d1
  have up : r⁻¹ ≤ D := (inv_le_iff_one_le_mul₀ rp).mpr (by linarith)
  have down : D ≤ (r⁻¹)^2 := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    have b := (pow_le_pow_left₀ (by positivity) hi 2).trans large
    rw [mul_pow] at b
    exact le_of_mul_le_mul_left (by nlinarith only [b]) dp
  have l := Real.log_le_log dp down
  rw [Real.log_pow] at l
  push_cast at l
  have h := Real.log_le_log (inv_pos.mpr rp) up
  rw [zoomWeight,← mul_assoc,← mul_pow,mul_comm D]
  have x : 0 < Real.log r⁻¹ := by linarith
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) lo 8
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right c (sq_nonneg _))
    nlinarith [pow_le_pow_left₀ ld.le l 2]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi 8)
    (pow_le_pow_left₀ x.le h 2) (sq_nonneg _) (by positivity)

theorem tick_window (hg : g.IsSimple) (hs : 0 < slope) (J : ℕ) (jp : 0 < J) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p, ∀ r : ℝ,
      2 ≤ r*((N:ℝ)+2) → r*((N:ℝ)+2) ≤ J →
      c * relative g slope N p ≤ signal g slope N p r ∧
        signal g slope N p r ≤ C * relative g slope N p := by
  obtain ⟨l,lp,u,up,h⟩ := tick_profile hg hs J
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  refine ⟨l,lp,(J:ℝ)^8*u,by positivity,?_⟩
  filter_upwards [h,far.eventually_ge_atTop ((J:ℝ)^2)] with N bounds large p r lo hi
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  change 2 ≤ r*D at lo
  change r*D ≤ J at hi
  have rp := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) lo) dp.le
  obtain ⟨a,b⟩ := weight_window dp rp lo hi large
  let j := oddScale r N - 1
  have k : 1 ≤ oddScale r N := Nat.le_floor (by change (↑(1:ℕ):ℝ) ≤ r*D/2; push_cast; linarith)
  have z : (oddScale r N:ℝ) ≤ r*D/2 := Nat.floor_le (by positivity)
  have le : oddScale r N ≤ J := by exact_mod_cast (by linarith : (oddScale r N:ℝ) ≤ J)
  obtain ⟨low,high⟩ := bounds p j ((Nat.sub_le _ _).trans le)
  have eq : 2*j+3 = oddAddress N r := by unfold j oddAddress; omega
  rw [eq] at low high
  let X := raw g slope N p (oddAddress N r)
  have xp : 0 ≤ X := (pos_of_mul_pos_right (lp.trans_le low) (sq_nonneg _)).le
  have e : signal g slope N p r = (D^8 * zoomWeight r * X) * relative g slope N p := by
    change zoomWeight r * (scale g slope N p ^ 2 * X) =
      _ * (scale g slope N p ^ 2 / D^8)
    field_simp
  rw [e]
  have nn := relative_nn g slope N p
  exact ⟨mul_le_mul_of_nonneg_right (low.trans (mul_le_mul_of_nonneg_right a xp)) nn,
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right b xp).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left high (by positivity))) nn⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
