import Foundations.Substitutions.WilsonTick.RavelBlockGate

/-! # The effective law of an ordered coarse Wilson face -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology BoundedContinuousFunction
noncomputable section

def levelCoupling (s : ℝ) (M : ℕ) := s * Real.log ((2:ℝ)^M)

theorem levelCoupling_eq (s : ℝ) (M : ℕ) :
    levelCoupling s M = s * (M * Real.log 2) := by
  rw [levelCoupling,Real.log_pow]

theorem levelCoupling_pos {s : ℝ} (hs : 0 < s) (M : ℕ) : 0 ≤ levelCoupling s M := by
  rw [levelCoupling_eq]
  exact mul_nonneg hs.le (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le)

theorem depth_budget {s z : ℝ} (_hs : 0 < s) (_hz : 0 ≤ z) (small : 96*s*z ≤ 1)
    {M m : ℕ} (deep : 8 ≤ M) (fit : 2*m ≤ M) :
    Real.exp (24*levelCoupling s M*z) - 1 ≤ (2:ℝ)^(M-m)/4 := by
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have n : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have b : 24 * levelCoupling s M * z ≤ ((M-m-2:ℕ):ℝ) * Real.log 2 := by
    rw [levelCoupling_eq]
    have h : (M:ℝ) ≤ 4 * ((M-m-2:ℕ):ℝ) := by
      exact_mod_cast (show M ≤ 4*(M-m-2) by omega)
    have k := mul_le_mul_of_nonneg_right small (mul_nonneg n p.le)
    linarith [mul_le_mul_of_nonneg_right h p.le]
  have e := Real.exp_le_exp.mpr b
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at e
  apply (sub_le_self _ zero_le_one).trans (e.trans_eq _)
  rw [eq_div_iff (by norm_num : (4:ℝ) ≠ 0),show (4:ℝ) = 2^2 by norm_num,
    ← pow_add,Nat.sub_add_cancel (by omega)]

variable {g : GaugeGroup} {L : ℕ+} {s : ℝ} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem coarse_excitation (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ (L : ℕ+), (∀ j, 1 < (dyadicLen L j).val) →
      ∀ M m : ℕ, 8 ≤ M → 2*m ≤ M →
        c ≤ ∫ U, blockFace L m M U ∂wilsonLaw g (dyadicLen L M) (levelCoupling s M) haar := by
  obtain ⟨δ,hδ,h⟩ := small_price_interval (gaugeCore g) (gaugeCore_simple hg)
  let z := min δ (1/(96*s))
  have zp : 0 < z := lt_min hδ (by positivity)
  obtain ⟨u,hu⟩ := h z ⟨zp.le,min_le_left _ _⟩
  have small : 96*s*z ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 96*s)).mp (min_le_right _ _)
  refine ⟨z/8,by positivity,fun L len M m deep fit => ?_⟩
  have b := depth_budget hs zp.le small deep fit
  rw [← hu] at b zp ⊢
  exact coarse_price_lower haar len (by omega) (levelCoupling_pos hs M) u zp b

/-- The lower bound survives simultaneously at every fixed coarsening
level. This is a statement about ordered products, not local insertions. -/
theorem solenoid_excitation (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) :
    ∃ c > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L m)),
        (∀ m, (ν (m + 1)).map (dyadicDown_continuous L m (m + 1)).measurable.aemeasurable = ν m) ∧
        (∀ m (F : Configuration g (dyadicLen L m) →ᵇ ℝ),
          Tendsto (fun j => ∫ U, F (dyadicDown L m (φ j) U)
              ∂wilsonLaw g (dyadicLen L (φ j)) (levelCoupling s (φ j)) haar)
            atTop (𝓝 (∫ U, F U ∂(ν m : Measure (Configuration g (dyadicLen L m)))))) ∧
        ∀ m, c ≤ ∫ U, plaqEnergy 0 baseFace U ∂(ν m : Measure (Configuration g (dyadicLen L m))) := by
  obtain ⟨c,hc,h⟩ := coarse_excitation haar hg hs
  obtain ⟨φ,hφ,ν,step,conv⟩ := dyadic_tower_limit_integral g L (levelCoupling s) haar
  refine ⟨c,hc,φ,hφ,ν,step,conv,fun m => ?_⟩
  let F : Configuration g (dyadicLen L m) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨plaqEnergy 0 baseFace,plaqEnergy_continuous _ _⟩
  apply ge_of_tendsto (conv m F)
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 8,
    hφ.tendsto_atTop.eventually_ge_atTop (2*m)] with j deep fit
  exact h L len (φ j) m deep fit

theorem native_face_small {s : ℝ} (hs : 0 < s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ+,
      (∫ U, plaqEnergy 0 baseFace U ∂wilsonLaw g (dyadicLen L m) (levelCoupling s m) haar) ≤ ε := by
  obtain ⟨D,_,h⟩ := wilson_plaquette_inverse_coupling_moments g haar
  have mesh : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have beta : Tendsto (levelCoupling s) atTop atTop :=
    (Real.tendsto_log_atTop.comp mesh).const_mul_atTop hs
  have log : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ratio : Tendsto (fun m : ℕ => levelCoupling s m / (2:ℝ)^m) atTop (𝓝 0) := by
    simpa only [levelCoupling,mul_div_assoc,mul_zero,Function.comp_apply] using (log.comp mesh).const_mul s
  filter_upwards [eventually_ge_atTop (2:ℕ),beta.eventually_ge_atTop 2,
    beta.eventually_ge_atTop (2*Real.exp D/ε),ratio.eventually (gt_mem_nhds zero_lt_one)]
    with m hm hb hx hr L
  have len : (dyadicLen L m).val = 2 * (dyadicLen L (m-1)).val := by
    have e := dyadicLen_succ L (m-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
  have half : 2 ≤ (dyadicLen L (m-1)).val := by
    change 2 ≤ 2^(m-1)*L.val
    have q : 2 ≤ 2^(m-1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m-1 by omega)
    exact q.trans (le_mul_of_one_le_right (Nat.zero_le _) L.pos)
  have fit : levelCoupling s m ≤ ((dyadicLen L m).val:ℝ) := by
    apply ((div_le_one (by positivity : (0:ℝ) < 2^m)).mp hr.le).trans
    exact_mod_cast (show 2^m ≤ (dyadicLen L m).val from le_mul_of_one_le_right (Nat.zero_le _) L.pos)
  have b := h _ _ len half _ hb fit 0 baseFace 1
  simp only [pow_one,integral_const_mul,Nat.factorial_one,Nat.cast_one,one_mul] at b
  apply le_of_mul_le_mul_left _ (show 0 < levelCoupling s m by linarith)
  linarith [(div_le_iff₀ he).mp hx]

/-- Compare on the same coarse link space. Both measures have already
been normalized to probability before taking this difference. -/
theorem dyadic_face_separation (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ+, (∀ j, 1 < (dyadicLen L j).val) →
      ∀ M : ℕ, 2*m ≤ M →
      let T := dyadicWilsonTower g L (levelCoupling s)
      c ≤ (∫ V, plaqEnergy 0 baseFace V ∂(T.readAt haar M m).toMeasure) -
        (∫ V, plaqEnergy 0 baseFace V ∂(T.law haar m).toMeasure) := by
  obtain ⟨c,hc,h⟩ := coarse_excitation haar hg hs
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [native_face_small haar hs (half_pos hc),eventually_ge_atTop (4:ℕ)]
    with m small large L len M fit T
  have e : (∫ V, plaqEnergy 0 baseFace V ∂(T.readAt haar M m).toMeasure) =
      ∫ U, blockFace L m M U ∂wilsonLaw g (dyadicLen L M) (levelCoupling s M) haar := by
    rw [WilsonTower.readAt,ProbabilityMeasure.toMeasure_map]
    exact integral_map (T.down_cont m M).measurable.aemeasurable
      (plaqEnergy_continuous 0 baseFace).aestronglyMeasurable
  rw [e]
  have b : (∫ V, plaqEnergy 0 baseFace V ∂(T.law haar m).toMeasure) ≤ c/2 := small L
  linarith [h L len M m (by omega) fit]


end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.solenoid_excitation

#print axioms Foundations.Substitutions.WilsonTick.dyadic_face_separation
