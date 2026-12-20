import Foundations.Substitutions.WilsonTick.RavelTraceThermalBounds

/-! # Coupling response and the total centered Wilson trace -/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory Filter Topology
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]

def wilsonAverage (F : Configuration g l → ℝ) (β : ℝ) :=
  ∫ U, F U ∂wilsonLaw g l β haar

private def numerator (F : Configuration g l → ℝ) (β : ℝ) :=
  ∫ U, Real.exp (-β * wilsonEnergy U) * F U ∂(Measure.pi fun _ : Site l × Axis => haar)

private theorem numerator_deriv {F : Configuration g l → ℝ} (hF : Continuous F)
    {β : ℝ} (hb : 0 < β) :
    HasDerivAt (numerator haar F) (-numerator haar (fun U => wilsonEnergy U * F U) β) β := by
  let S := (wilsonEnergy : Configuration g l → ℝ)
  let f (b : ℝ) U := Real.exp (-b * S U) * F U
  let df (b : ℝ) U := -(Real.exp (-b * S U) * (S U * F U))
  let μ := Measure.pi fun _ : Site l × Axis => haar
  have hS : Continuous S := wilsonEnergy_continuous
  have cf (b) : Continuous (f b) := (Real.continuous_exp.comp (hS.const_mul _)).mul hF
  have cd (b) : Continuous (df b) :=
    ((Real.continuous_exp.comp (hS.const_mul _)).mul (hS.mul hF)).neg
  have hi : Integrable (fun U => ‖S U * F U‖) μ :=
    (hS.mul hF).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : HasDerivAt (fun b => ∫ U, f b U ∂μ) (∫ U, df β U ∂μ) β := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
      (bound := fun U => ‖S U * F U‖) (Ioi_mem_nhds hb)
      (Eventually.of_forall fun b => (cf b).aestronglyMeasurable)
      ((cf β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cd β).aestronglyMeasurable ?_ hi ?_).2
    · refine Eventually.of_forall fun U b h => ?_
      have hs : 0 ≤ S U := wilsonEnergy_nonneg U
      have he : Real.exp (-b * S U) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt h)) hs)
      unfold df
      rw [norm_neg,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) he
    · refine Eventually.of_forall fun U b _ => ?_
      unfold f df
      have der := (((hasDerivAt_id' b).neg.mul_const (S U)).exp.mul_const (F U))
      simp only [Pi.neg_apply] at der
      convert der using 1 <;> first | rfl | ring
  unfold df at h
  rw [integral_neg] at h
  exact h

private theorem numerator_eq (F : Configuration g l → ℝ) (β : ℝ) :
    numerator haar F β = wilsonAverage haar F β * wilsonPartition l β haar := by
  unfold wilsonAverage
  rw [integral_wilsonLaw, ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  have hp := wilsonPartition_pos l β haar
  field_simp

/-- Exact response of a Wilson observable to the common coupling. -/
theorem wilsonAverage_deriv {F : Configuration g l → ℝ} (hF : Continuous F)
    {β : ℝ} (hb : 0 < β) :
    HasDerivAt (wilsonAverage haar F)
      (wilsonAverage haar F β * wilsonAverage (l := l) haar wilsonEnergy β -
        wilsonAverage haar (fun U => wilsonEnergy U * F U) β) β := by
  have hf := numerator_deriv haar hF hb
  have hz := numerator_deriv (l := l) haar (F := fun _ => 1) continuous_const hb
  simp only [mul_one] at hz
  have hZ : HasDerivAt (fun b => wilsonPartition l b haar)
      (-numerator (l := l) haar wilsonEnergy β) β := by
    have e : numerator (l := l) haar (fun _ => 1) = fun b => wilsonPartition l b haar := by
      funext b
      simp [numerator,wilsonPartition]
    rw [e] at hz
    exact hz
  have hp := wilsonPartition_pos l β haar
  have h := hf.div hZ hp.ne'
  have eq : (numerator haar F / fun b => wilsonPartition l b haar) = wilsonAverage haar F := by
    funext b
    rw [Pi.div_apply,numerator_eq, mul_div_cancel_right₀ _ (wilsonPartition_pos l b haar).ne']
  rw [eq,numerator_eq,numerator_eq,numerator_eq] at h
  convert h using 1 <;> first | rfl | (field_simp; ring)

def wilsonSusceptibility (l : ℕ+) (β : ℝ) :=
  wilsonAverage haar (fun U : Configuration g l => wilsonEnergy U ^ 2) β -
    (wilsonAverage (l := l) haar wilsonEnergy β) ^ 2

theorem susceptibility_deriv (l : ℕ+) {β : ℝ} (hb : 0 < β) :
    HasDerivAt (wilsonAverage (l := l) haar wilsonEnergy)
      (-wilsonSusceptibility haar l β) β := by
  simpa only [wilsonSusceptibility, pow_two, neg_sub] using
    wilsonAverage_deriv (l := l) haar wilsonEnergy_continuous hb

theorem wilsonSusceptibility_eq (l : ℕ+) (β : ℝ) :
    wilsonSusceptibility haar l β =
      ∫ U, (wilsonEnergy U - wilsonAverage (l := l) haar wilsonEnergy β)^2
        ∂wilsonLaw g l β haar := by
  let μ := wilsonLaw g l β haar
  let m := wilsonAverage (l := l) haar wilsonEnergy β
  have h : Continuous (wilsonEnergy : Configuration g l → ℝ) := wilsonEnergy_continuous
  have hi : Integrable wilsonEnergy μ := h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => wilsonEnergy U ^ 2) μ :=
    (h.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (U : Configuration g l) : (wilsonEnergy U - m)^2 =
      (wilsonEnergy U ^ 2 - (2*m)*wilsonEnergy U) + m^2 := by ring
  change _ = ∫ U, (wilsonEnergy U - m)^2 ∂μ
  simp_rw [e]
  have ha := integral_add (hj.sub (hi.const_mul (2*m))) (integrable_const (m^2))
  simp only [Pi.sub_apply] at ha
  rw [ha, integral_sub hj (hi.const_mul _), integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  change _ = (wilsonAverage haar (fun U : Configuration g l => wilsonEnergy U ^ 2) β -
    2*m*m) + m^2
  unfold wilsonSusceptibility
  dsimp only [m]
  ring


/-- Summing the two half-weights restores each temporal plaquette exactly once. -/
theorem sum_symE_eq_action (U : Configuration g l) : ∑ x, symE x U = wilsonEnergy U := by
  have e : (∑ x, temporalE (x - eT l) U) = ∑ x, temporalE x U :=
    (Equiv.subRight (eT l)).sum_comp (fun x => temporalE x U)
  have split (x : Site l) : spatialE x U + temporalE x U = ∑ d, plaqEnergy x d U := by
    unfold spatialE temporalE
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp only [symE,Finset.sum_add_distrib,← Finset.sum_div,e,wilsonEnergy_eq_sum,Fintype.sum_prod_type]
  simp_rw [← split,Finset.sum_add_distrib]
  ring

theorem susceptibility_sum_rule (l : ℕ+) (β : ℝ) :
    wilsonSusceptibility haar l β = (l.val : ℝ)^4 *
      ∑ x, sliceTwo (wilsonLaw g l β haar) 0 x := by
  let μ := wilsonLaw g l β haar
  let F (x : Site l) (U : Configuration g l) := symE x U - sliceMean μ
  have hc (x) : Continuous (F x) := (symE_continuous x).sub continuous_const
  have hi (x y) : Integrable (fun U => F x U * F y U) μ :=
    ((hc x).mul (hc y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m : wilsonAverage (l := l) haar wilsonEnergy β = ∑ _x : Site l, sliceMean μ := by
    change (∫ U, wilsonEnergy U ∂μ) = _
    simp_rw [← sum_symE_eq_action]
    rw [integral_finsetSum _ fun x _ =>
      (symE_continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun x _ => sliceMean_eq haar x
  have total (U : Configuration g l) :
      (wilsonEnergy U - wilsonAverage (l := l) haar wilsonEnergy β)^2 =
        ∑ x, ∑ y, F x U * F y U := by
    rw [m, ← sum_symE_eq_action, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  have row (x : Site l) : ∑ y, sliceTwo μ x y = ∑ y, sliceTwo μ 0 y := by
    rw [← Equiv.sum_comp (Equiv.addRight x) (sliceTwo μ x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e := sliceTwo_shift (β := β) haar 0 y x
    rw [zero_add] at e
    exact e
  rw [wilsonSusceptibility_eq]
  simp_rw [total]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  simp_rw [integral_finsetSum _ fun y _ => hi _ y]
  change (∑ x, ∑ y, sliceTwo μ x y) = _
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have card : Fintype.card (Site l) = l.val^4 := by
    rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 4 from Fintype.card_fin 4]
  rw [card,Nat.cast_pow]

/-- A coupling in any positive window controls the entire zero-momentum
response by the incoming mean action divided by the width. -/
theorem susceptibility_window (l : ℕ+) {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    ∃ β ∈ Set.Ioo b (b+w),
      w * wilsonSusceptibility haar l β ≤ wilsonAverage (l := l) haar wilsonEnergy b := by
  let E := wilsonAverage (l := l) haar wilsonEnergy
  have cont : ContinuousOn E (Set.Icc b (b+w)) := fun x hx =>
    (susceptibility_deriv haar l (hb.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨β,hβ,he⟩ := exists_hasDerivAt_eq_slope E (fun x => -wilsonSusceptibility haar l x)
    (lt_add_of_pos_right b hw) cont (fun x hx => susceptibility_deriv haar l (hb.trans hx.1))
  rw [add_sub_cancel_left,eq_div_iff hw.ne'] at he
  have pos : 0 ≤ E (b+w) := integral_nonneg wilsonEnergy_nonneg
  exact ⟨β,hβ,by linarith⟩

variable [haar.IsHaarMeasure]

/-- A finite-volume coupling adjustment of at most one, uniform in the
admissible incoming coupling, gives an extensive variance bound. -/
theorem trace_sum_window (hd : 0 < Module.finrank ℝ g.lieAlgebra) :
    ∃ C > 0, ∀ (l : ℕ+) (b : ℝ), 2 ≤ b → b ≤ (l.val : ℝ) →
      ∃ β ∈ Set.Ioo b (b+1), b * ∑ x, sliceTwo (wilsonLaw g l β haar) 0 x ≤ C := by
  obtain ⟨_,_,C,hC,scale⟩ := wilson_energy_inverse_coupling haar hd
  refine ⟨C,hC,fun l b hb hl => ?_⟩
  obtain ⟨β,hβ,h⟩ := susceptibility_window haar l (by linarith : 0 < b) zero_lt_one
  refine ⟨β,hβ,?_⟩
  rw [one_mul,susceptibility_sum_rule] at h
  have hpos : 0 < (l.val : ℝ)^4 := by have := l.pos; positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = b * ((l.val : ℝ)^4 * ∑ x, sliceTwo (wilsonLaw g l β haar) 0 x) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b)).trans (scale l b hb hl).2



/-- Recenter the trace token when changing the coupling. The correction is
constant in the gauge configuration, so it preserves the original stencil. -/
def responseCenter (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) (β : ℕ → ℕ → ℝ)
    (N p : ℕ) : RavelTraceToken → ℂ
  | .trace c =>
    let W := ravelWilsonFamily g slope
    let m := fun b => sliceMean (wilsonLaw g (ravelLattice g slope N p) b W.haar)
    c * Complex.ofReal (Z N * (m (W.beta N p) - m (β N p)))
  | _ => 0

def responseFamily (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) (β : ℕ → ℕ → ℝ) :
    WilsonFamily g :=
  { ravelTraceWilsonFamily g slope Z with
    beta := β
    insertion := fun N p v x U =>
      (ravelTraceWilsonFamily g slope Z).insertion N p v x U + responseCenter g slope Z β N p v }

theorem response_trace (slope : ℝ) (Z : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (N p : ℕ)
    (c : ℂ) (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) :
    (responseFamily g slope Z β).insertion N p (.trace c) x U =
      c * Complex.ofReal (Z N * (symE x U - sliceMean (wilsonLaw g (ravelLattice g slope N p)
        (β N p) (ravelWilsonFamily g slope).haar))) := by
  change c * ravelTraceInsertion slope Z N p x U + responseCenter g slope Z β N p (.trace c) = _
  simp only [ravelTraceInsertion,responseCenter,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

/-- The regulated family permits the coupling to depend on both indices.
Select all couplings before specifying a volume order. -/
theorem exists_regular_response_family (g : GaugeGroup) (hg : g.IsSimple)
    {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) :
    ∃ schedule : ℕ → ℕ → ℝ, let C := responseFamily g slope Z schedule
    WilsonRegularity C ∧
      C.denominator = (ravelWilsonFamily g slope).denominator ∧
      C.period = (ravelWilsonFamily g slope).period ∧
      (∀ N p : ℕ, C.beta N p ∈ Set.Icc (slope * Real.log ((N : ℝ)+2))
        (slope * Real.log ((N : ℝ)+2) + 1)) ∧
      ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        let l := C.period p * C.denominator N
        (slope * Real.log ((N : ℝ)+2)) *
          ∑ x, sliceTwo (wilsonLaw g l (C.beta N p) C.haar) 0 x ≤ K := by
  classical
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨X,hX,Y,_,hne⟩ := hg.1
  have hx : (⟨X,hX⟩ : g.lieAlgebra) ≠ 0 := by
    intro hz
    have h := congrArg Subtype.val hz
    change X = 0 at h
    simp [h] at hne
  have : Nontrivial g.lieAlgebra := ⟨⟨⟨X,hX⟩,0,hx⟩⟩
  obtain ⟨K,hK,win⟩ := trace_sum_window W.haar Module.finrank_pos
  let b (N : ℕ) := slope * Real.log ((N : ℝ)+2)
  let L (N p) := W.period p * W.denominator N
  have select (N p : ℕ) : ∃ β ∈ Set.Icc (b N) (b N+1),
      2 ≤ b N → b N ≤ ((L N p).val : ℝ) →
        b N * ∑ x, sliceTwo (wilsonLaw g (L N p) β W.haar) 0 x ≤ K := by
    by_cases h : 2 ≤ b N ∧ b N ≤ ((L N p).val : ℝ)
    · obtain ⟨β,hw,hb⟩ := win (L N p) (b N) h.1 h.2
      exact ⟨β,⟨hw.1.le,hw.2.le⟩,fun _ _ => hb⟩
    · exact ⟨b N,⟨le_rfl,by linarith⟩,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose β hb bound using select
  let C := responseFamily g slope Z β
  have mesh : Tendsto (fun N : ℕ => (N : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have logs := Real.tendsto_log_atTop.comp mesh
  refine ⟨β,?_,rfl,rfl,hb,K,hK,?_⟩
  · have reg := ravelTraceWilsonFamily_regular (g := g) hs Z
    have loc (v : C.Token) : ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (L N p)),
        let sites := stencil.image fun z => (fun i => (z i : ZMod (L N p).val)) + x
        ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
          C.insertion N p v x U = C.insertion N p v x V := by
      obtain ⟨S,hS⟩ := reg.localSupport v
      exact ⟨S,fun N p x U V h => congrArg (· + responseCenter g slope Z β N p v)
        (hS N p x U V h)⟩
    refine ⟨⟨slope,hs,fun ε hε => ?_⟩,
      fun N p v x => (reg.continuous N p v x).add continuous_const,
      fun N p v x t U => congrArg (· + responseCenter g slope Z β N p v)
        (reg.invariant N p v x t U),loc⟩
    filter_upwards [logs.eventually_gt_atTop (1/ε)] with N hN p
    change 1/ε < Real.log ((N : ℝ)+2) at hN
    have pos := lt_trans (by positivity : 0 < 1/ε) hN
    have h1 := (div_lt_iff₀ hε).mp hN
    have e : (C.mesh N)⁻¹ = (N : ℝ)+2 := by
      simp [C,responseFamily,ravelTraceWilsonFamily,WilsonFamily.mesh,ravelWilsonFamily]
    rw [e]
    change |β N p / Real.log ((N : ℝ)+2) - slope| < ε
    obtain ⟨lo,hi⟩ := hb N p
    unfold b at lo hi
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ pos).mpr lo)),sub_lt_iff_lt_add,
      div_lt_iff₀ pos]
    nlinarith
  · have hcoupling : Tendsto b atTop atTop := logs.const_mul_atTop hs
    have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have ratio : Tendsto (fun N => b N / ((N : ℝ)+2)) atTop (𝓝 0) := by
      simpa only [b,mul_div_assoc,mul_zero,Function.comp_apply] using (small.comp mesh).const_mul slope
    filter_upwards [hcoupling.eventually_ge_atTop 2, ratio.eventually (gt_mem_nhds zero_lt_one)] with
      N hN hr p
    apply bound N p hN
    apply ((div_le_one (by positivity : 0 < (N : ℝ)+2)).mp hr.le).trans
    have hp : 1 ≤ (W.period p).val := (W.period p).pos
    change (N : ℝ)+2 ≤ ((W.period p * W.denominator N).val : ℝ)
    rw [PNat.mul_coe,show (W.denominator N).val = N+2 from rfl]
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (N+2)) hp

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.susceptibility_deriv

#print axioms Foundations.Substitutions.WilsonTick.trace_sum_window

#print axioms Foundations.Substitutions.WilsonTick.exists_regular_response_family
