import Foundations.Substitutions.WilsonTick.RavelCutInverse

/-! # Complete return contraction and ultraviolet normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology
noncomputable section

theorem cut_zero {F : ℝ → ℝ} {A : ℝ}
    (cap : ∀ t, 0 < t → t ≤ endRadius → |zoomWeight t * F t| ≤ A)
    (h : UVRead (localSquare F) 0) : UVRead F 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := (cut_system cap).scale_negligible (by norm_num) (half_pos he)
  have b := hk k le_rfl
  rw [one_pow,mul_one] at b
  have e := Metric.tendsto_nhds.mp (uv_rebuild_zero h k) _ (half_pos he)
  have wide := div_pos end_pos (by positivity : (0:ℝ) < 3^k)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds wide),e] with r hr fit a
  have f : 3^k*r ≤ endRadius := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (le_of_lt fit)
  have u := (cut_le_worst cap k hr f).trans b
  unfold cutError at u
  rw [mul_sub] at u
  rw [Real.dist_eq,sub_zero] at a ⊢
  rcases abs_le.mp u with ⟨u1,u2⟩
  rcases abs_lt.mp a with ⟨a1,a2⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def squareFraction : ℝ := 1 - 2/2^8 + 1/3^8

theorem squareFraction_pos : 0 < squareFraction := by norm_num [squareFraction]

theorem cut_reconstruct {F : ℝ → ℝ} {A a : ℝ}
    (cap : ∀ t, 0 < t → t ≤ endRadius → |zoomWeight t * F t| ≤ A) :
    UVRead F a ↔ UVRead (localSquare F) (squareFraction * a) := by
  have eq : squareFraction * a = a-(2*(a/2^8)-a/3^8) := by unfold squareFraction; ring
  rw [eq]
  refine ⟨uv_square,fun h => ?_⟩
  let G := fun r => a / zoomWeight r
  have exactG (r : ℝ) (hp : 0 < r) (hr : r ≤ endRadius) : zoomWeight r * G r = a :=
    mul_div_cancel₀ _ (zoomWeight_pos hp ((hr.trans end_small).trans_lt radius_lt)).ne'
  have g : UVRead G a := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds end_pos)] with r hp hi
    exact (exactG r hp (le_of_lt hi)).symm
  let H := fun r => F r - G r
  have bound : ∀ t, 0 < t → t ≤ endRadius → |zoomWeight t * H t| ≤ A + |a| := by
    intro t ht fit
    unfold H
    rw [mul_sub,exactG t ht fit]
    exact (abs_sub _ _).trans (add_le_add_left (cap t ht fit) _)
  have z : UVRead (localSquare H) 0 := by
    have l := uv_square g
    unfold UVRead at *
    have b := h.sub l
    rw [sub_self] at b
    refine b.congr fun r => ?_
    unfold localSquare cutReturn H
    ring
  have c := cut_zero bound z
  unfold UVRead at *
  have v := c.add g
  rw [zero_add] at v
  refine v.congr fun r => ?_
  unfold H
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cut_reconstruct
