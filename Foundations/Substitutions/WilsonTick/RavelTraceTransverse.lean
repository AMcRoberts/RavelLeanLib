import Foundations.Substitutions.WilsonTick.RavelTraceCoefficient

/-! # Weak-coupling concentration of the transported Wilson curvature -/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory Filter Topology
noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {g : GaugeGroup} {l : ℕ+}

def transverseSize (u : g.image) :=
  Metric.infDist (gm g u - 1) (g.lieAlgebra : Set (MatC g.n))

theorem transverseSize_continuous (g : GaugeGroup) :
    Continuous (transverseSize (g := g)) := by
  have h : Continuous (gm g) := continuous_subtype_val.comp continuous_subtype_val
  exact (Metric.continuous_infDist_pt _).comp (h.sub continuous_const)

private theorem transverse_near (g : GaugeGroup) {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ u : g.image, ‖gm g u - 1‖ < η →
      transverseSize u ≤ c * ‖gm g u - 1‖ := by
  let k : NNReal := ⟨c/2,by positivity⟩
  have hk : 0 < k := by change 0 < c/2; positivity
  obtain ⟨s,hs,happ⟩ := (exp_strict g.n).approximates_deriv_on_nhds (c := k) (Or.inr hk)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,hr,hbl⟩ := exp_bilipschitz g.n
  obtain ⟨chart,hchart,hlog⟩ := group_near_one_small g (lt_min hδ hr)
  obtain ⟨η,hη,hsub⟩ := Metric.mem_nhds_iff.mp hchart
  refine ⟨η,hη,fun u hu => ?_⟩
  obtain ⟨X,hX,hsmall,he⟩ := hlog (gm g u) ⟨u,rfl⟩
    (hsub (by rwa [Metric.mem_ball,dist_eq_norm]))
  have h₁ := happ X (hball (by simpa using (lt_min_iff.mp hsmall).1))
    0 (mem_of_mem_nhds hs)
  change ‖NormedSpace.exp X - NormedSpace.exp (0 : MatC g.n) - (X-0)‖ ≤ c/2 * ‖X-0‖ at h₁
  rw [he,NormedSpace.exp_zero,sub_zero] at h₁
  have h₂ := (hbl X 0 (lt_min_iff.mp hsmall).2 (by simpa using hr)).1
  rw [he,NormedSpace.exp_zero,sub_zero] at h₂
  have hd : transverseSize u ≤ dist (gm g u - 1) X := Metric.infDist_le_dist_of_mem hX
  rw [dist_eq_norm] at hd
  exact hd.trans (h₁.trans (by nlinarith))

theorem transverse_energy (g : GaugeGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ u : g.image, transverseSize u ^ 2 ≤
      ε * holonomyEnergy u + B * holonomyEnergy u ^ 2 := by
  let M := 2 * (((g.n+1 : ℕ) : ℝ)^2)
  have hM : 0 < M := by unfold M; positivity
  let c := Real.sqrt (ε/M)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨η,hη,h⟩ := transverse_near g hc
  refine ⟨M^2/η^2,by positivity,fun u => ?_⟩
  have hp : ‖gm g u - 1‖ ^ 2 ≤ M * holonomyEnergy u := opNorm_sq_le_holonomyEnergy u
  have he := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hp) hM
  by_cases hs : ‖gm g u - 1‖ < η
  · have b := pow_le_pow_left₀ Metric.infDist_nonneg (h u hs) 2
    rw [mul_pow,show c^2 = ε/M from Real.sq_sqrt (by positivity)] at b
    refine b.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ ε/M)).trans_eq
      (by field_simp)
  have hd : transverseSize u ≤ dist (gm g u - 1) 0 :=
    Metric.infDist_le_dist_of_mem g.lieAlgebra.zero_mem
  rw [dist_zero_right] at hd
  refine (pow_le_pow_left₀ Metric.infDist_nonneg hd 2).trans
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < η^2),← mul_pow M]
  exact (mul_le_mul hp ((pow_le_pow_left₀ hη.le (le_of_not_gt hs) 2).trans hp)
    (sq_nonneg _) (by positivity)).trans_eq (pow_two _).symm


/-- All positions and directions share one coupling threshold. The transport
may traverse the entire period. Its action leaves each local energy unchanged. -/
theorem wilson_transverse_vanishes (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      β ≤ (l.val : ℝ) → ∀ (x : Site l) (d : Directions),
        β * (∫ U, transverseSize (framePlaquette x d U)^2 ∂wilsonLaw g l β haar) ≤ δ := by
  obtain ⟨D,_,mom⟩ := wilson_plaquette_inverse_coupling_moments g haar
  let ε := δ / (4 * Real.exp D)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hB,bound⟩ := transverse_energy g hε
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (16 * B * Real.exp D / δ)] with β hb hr l h hl hh hL x d
  have hp : 0 < β := by linarith
  let μ := wilsonLaw g l β haar
  let f (U : Configuration g l) := β / 2 * plaqEnergy x d U
  have hc : Continuous f := (plaqEnergy_continuous x d).const_mul _
  have h₁ : (∫ U, f U ∂μ) ≤ Real.exp D := by
    simpa only [f,μ,pow_one,Nat.factorial_one,Nat.cast_one,one_mul] using mom l h hl hh β hb hL x d 1
  have h₂ : (∫ U, f U ^ 2 ∂μ) ≤ 2 * Real.exp D := by
    simpa only [f,μ,show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat] using mom l h hl hh β hb hL x d 2
  have i₁ : Integrable (fun U => 2 * ε * f U) μ :=
    (hc.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun U => 4 * B / β * f U ^ 2) μ :=
    ((hc.pow 2).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₀ : Integrable (fun U => β * transverseSize (framePlaquette x d U)^2) μ :=
    ((((transverseSize_continuous g).comp (framePlaquette_continuous x d)).pow 2).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ U, 2 * ε * f U + 4 * B / β * f U ^ 2 ∂μ := by
      apply integral_mono i₀ (i₁.add i₂)
      intro U
      have b := mul_le_mul_of_nonneg_left (bound (framePlaquette x d U)) hp.le
      have eq : holonomyEnergy (framePlaquette x d U) = plaqEnergy x d U :=
        plaqEnergy_gauge x d (rootFrame U) U
      rw [eq] at b
      refine b.trans_eq ?_
      simp only [Pi.add_apply,f]
      field_simp
      ring
    _ ≤ 2 * ε * Real.exp D + 4 * B / β * (2 * Real.exp D) := by
      rw [integral_add i₁ i₂, integral_const_mul (2*ε),integral_const_mul (4*B/β)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ ≤ δ := by
      have first : 2 * ε * Real.exp D = δ/2 := by unfold ε; field_simp; ring
      have last : 4 * B / β * (2 * Real.exp D) ≤ δ/2 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ hp]
        linarith [(div_le_iff₀ hδ).mp hr]
      linarith

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilson_transverse_vanishes
