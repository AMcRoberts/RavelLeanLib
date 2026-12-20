import Foundations.Substitutions.WilsonTick.RavelColorScale

/-! # Quadratic transverse loss in the actual Wilson law

Subtract the Lie-algebra term before squaring. The exponential chart gives a
quadratic error in distance, hence a quadratic error in plaquette price after
squaring. The complementary region is paid for by the same squared price.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}
section Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem quadratic_exp (n : ℕ) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ X : MatC n, ‖X‖ < r →
      ‖NormedSpace.exp X - 1 - X‖ ≤ C * ‖X‖^2 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)
    (𝔸 := MatC n)).isBigO_sub_partialSum_pow 2
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hb.bound
  refine ⟨C,hC,r,hr,fun X hX => ?_⟩
  have he := hs (show X ∈ Metric.ball (0 : MatC n) r by simpa using hX)
  rw [sub_sub]
  simpa [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
    NormedSpace.expSeries_apply_eq,Real.norm_of_nonneg] using! he

theorem transverse_quadratic (g : GaugeGroup) :
    ∃ B > (0:ℝ), ∀ u : g.image, transverseSize u ^ 2 ≤ B * holonomyEnergy u ^ 2 := by
  obtain ⟨C,hC,r,hr,hb⟩ := quadratic_exp g.n
  obtain ⟨s,hs,hbl⟩ := exp_bilipschitz g.n
  obtain ⟨chart,hchart,hlog⟩ := group_near_one_small g (lt_min hr hs)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hchart
  let M := 2 * (((g.n+1 : ℕ) : ℝ)^2)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨max ((4*C*M)^2) (M^2/η^2),by positivity,fun u => ?_⟩
  have hp : ‖gm g u - 1‖ ^ 2 ≤ M * holonomyEnergy u := opNorm_sq_le_holonomyEnergy u
  by_cases hu : ‖gm g u - 1‖ < η
  · obtain ⟨X,hX,hsmall,he⟩ := hlog (gm g u) ⟨u,rfl⟩
      (hball (by rwa [Metric.mem_ball,dist_eq_norm]))
    have h₁ := hb X (lt_min_iff.mp hsmall).1
    have h₂ := (hbl X 0 (lt_min_iff.mp hsmall).2 (by simpa using hs)).1
    rw [he,NormedSpace.exp_zero,sub_zero] at h₂
    rw [he] at h₁
    have hd : transverseSize u ≤ dist (gm g u - 1) X := Metric.infDist_le_dist_of_mem hX
    rw [dist_eq_norm] at hd
    have hx : ‖X‖ ^ 2 ≤ 4 * (M * holonomyEnergy u) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg X) (show ‖X‖ ≤ 2 * ‖gm g u - 1‖ by linarith) 2]
    have hz : transverseSize u ≤ 4*C*M * holonomyEnergy u :=
      (hd.trans h₁).trans ((mul_le_mul_of_nonneg_left hx hC.le).trans_eq (by ring))
    refine (pow_le_pow_left₀ Metric.infDist_nonneg hz 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  have hd : transverseSize u ≤ dist (gm g u - 1) 0 :=
    Metric.infDist_le_dist_of_mem g.lieAlgebra.zero_mem
  rw [dist_zero_right] at hd
  refine (pow_le_pow_left₀ Metric.infDist_nonneg hd 2).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < η^2),← mul_pow M]
  exact (mul_le_mul hp ((pow_le_pow_left₀ hη.le (le_of_not_gt hu) 2).trans hp)
    (sq_nonneg _) ((sq_nonneg _).trans hp)).trans_eq (pow_two _).symm
end Chart


/-- Rooted color energy in the same normalization as the plaquette price. -/
def tangentPrice (x : Site l) (d : Directions) (U : Configuration g l) :=
  ‖rootedColor x d U‖^2 / 2

theorem tangentPrice_continuous (x : Site l) (d : Directions) :
    Continuous (tangentPrice (g := g) x d) :=
  (((rootedColor_continuous x d).norm).pow 2).div_const _

theorem tangentPrice_error (g : GaugeGroup) :
    ∃ K > (0:ℝ), ∀ {l : ℕ+} (x : Site l) (d : Directions) (U : Configuration g l),
      tangentPrice x d U ≤ plaqEnergy x d U ∧
      plaqEnergy x d U - tangentPrice x d U ≤ K * plaqEnergy x d U ^ 2 := by
  obtain ⟨B,hB,h⟩ := transverse_quadratic g
  let m := ((g.n+1 : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m*B/2,by positivity,fun {l} x d U => ?_⟩
  have e : holonomyEnergy (framePlaquette x d U) = plaqEnergy x d U :=
    plaqEnergy_gauge x d (rootFrame U) U
  obtain ⟨ha,hb⟩ := curvature_loss (framePlaquette x d U)
  have hc := hb.trans (mul_le_mul_of_nonneg_left (h _) hm.le)
  rw [e] at ha hc
  unfold tangentPrice rootedColor
  constructor <;> linarith

/-- The entire product cost of replacing two energies by their tangent
energies is cubic in the two prices, irrespective of their separation. -/
theorem tangent_product_error {K a b u v : ℝ} (hk : 0 ≤ K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a) (hb : v ≤ b)
    (hl : a-u ≤ K*a^2) (hr : b-v ≤ K*b^2) :
    0 ≤ a*b-u*v ∧ a*b-u*v ≤ K*(a^3+b^3) := by
  have a0 := hu.trans ha
  have b0 := hv.trans hb
  refine ⟨sub_nonneg.mpr (mul_le_mul ha hb hv a0), ?_⟩
  calc
    _ = (a-u)*b + u*(b-v) := by ring
    _ ≤ K*a^2*b + a*(K*b^2) := add_le_add (mul_le_mul_of_nonneg_right hl b0)
      (mul_le_mul ha hr (sub_nonneg.mpr hb) a0)
    _ ≤ _ := by
      have h := mul_nonneg hk (mul_nonneg (add_nonneg a0 b0) (sq_nonneg (a-b)))
      linarith

end
end Foundations.Substitutions.WilsonTick
