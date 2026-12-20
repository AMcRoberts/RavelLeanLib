import Foundations.Substitutions.WilsonTick.RavelScaleMixing

/-! # Centering the trace after the ordered-product limit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {l L : ℕ+} {m : ℕ} {s : ℝ} {φ : ℕ → ℕ}

def LocalEditLaw (μ : Measure (Configuration g l)) (e : Site l × Axis) :=
  ∀ F : Configuration g l → ℝ, Continuous F →
    IsLocallyConstant (fun v : g.image => ∫ U, F (editLink e v U) ∂μ)

variable {μ : Measure (Configuration g l)} [IsProbabilityMeasure μ] {e : Site l × Axis}

theorem LocalEditLaw.derivative_zero (law : LocalEditLaw μ e) {v : WilsonColor g}
    {F D : Configuration g l → ℝ} (h : LinkDerivative e v F D) :
    (∫ U, D U ∂μ) = 0 := by
  let f (t : ℝ) (U : Configuration g l) := F (linkFlow e v t U)
  let d (t : ℝ) (U : Configuration g l) := D (linkFlow e v t U)
  have cf (t) : Continuous (f t) := h.value.comp (editLink_continuous _ _)
  have cd (t) : Continuous (d t) := h.rate.comp (editLink_continuous _ _)
  have fixed (t) : (∫ U, f t U ∂μ) = ∫ U, F U ∂μ := by
    have c : Continuous (fun t : ℝ => (gaugeCore g).lieExp (t • v)) :=
      (gaugeCore g).lieExp_cont.comp (continuous_id.smul continuous_const)
    have eq : IsLocallyConstant (fun t : ℝ => ∫ U, f t U ∂μ) :=
      (law F h.value).comp_continuous c
    refine (eq.apply_eq_of_preconnectedSpace t 0).trans ?_
    simp only [f,linkFlow_zero]
  obtain ⟨B,hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ h.rate.continuousOn
  have hd : HasDerivAt (fun t => ∫ U, f t U ∂μ) (∫ U, d 0 U ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := d)
      (bound := fun _ => B) (Filter.univ_mem : Set.univ ∈ 𝓝 (0:ℝ))
      (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
      ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cd 0).aestronglyMeasurable
      (Eventually.of_forall fun U t _ => hB (linkFlow e v t U) trivial)
      (integrable_const _) (Eventually.of_forall fun U t _ => h.along U t)).2
  simp_rw [fixed] at hd
  have eq := hd.unique (hasDerivAt_const _ _)
  simpa only [d,linkFlow_zero] using eq


variable (S : ContactSplit (gaugeCore g)) (x : Site l) (d : Directions)

def orbitPrice (U : Configuration g l) :=
  residualPrice S (plaquette U x d.val.1 d.val.2)

theorem orbitPrice_continuous : Continuous (orbitPrice S x d) :=
  ((S.finiteDefect_continuous.comp (plaquette_continuous _ _ _)).neg).div_const _

/-- Every observable independent of the distinguished link pairs only with
the fixed matrix sector plus a scalar. This applies to arbitrary component
groups. No replacement by a Wilson law at the coarse coupling is used. -/
theorem local_orbit_pair (hl : 2 ≤ l.val) (law : LocalEditLaw μ (x,d.val.1))
    {F : Configuration g l → ℝ} (hf : Continuous F)
    (away : ∀ u U, F (editLink (x,d.val.1) u U) = F U) :
    (∫ U, plaqEnergy x d U * F U ∂μ) =
      channelConstant S * (∫ U, F U ∂μ) + ∫ U, orbitPrice S x d U * F U ∂μ := by
  let β : ℝ := 0
  have r : (∫ U, transferredPrice S x d β U * F U ∂μ) =
      channelConstant S * (∫ U, F U ∂μ) + ∫ U, orbitPrice S x d U * F U ∂μ := by
    have i : Integrable (fun U => orbitPrice S x d U * F U) μ :=
      wilsonRealInt ((orbitPrice_continuous S x d).mul hf)
    simp only [price_channels,β,zero_mul,sub_zero,add_mul]
    change (∫ U, channelConstant S * F U + orbitPrice S x d U * F U ∂μ) = _
    rw [integral_add (show Integrable (fun U => channelConstant S * F U) μ from
      (wilsonRealInt hf).const_mul _) i,integral_const_mul]
  apply Eq.trans _ r
  let D := ((gaugeCore g).repDim : ℝ)
  have hd : D ≠ 0 := Nat.cast_ne_zero.mpr (gaugeCore g).dimPos.ne'
  have eq (U : Configuration g l) :
      plaqEnergy x d U = (∑ i, (S.contact i 1 - channelRate S x d i U)) / D := by
    apply (eq_div_iff hd).mpr
    rw [mul_comm]
    exact S.price_contact _
  let a (i : S.Index) (U : Configuration g l) := S.contact i 1 * F U
  let b (i : S.Index) (U : Configuration g l) := channelRate S x d i U * F U
  let c (i : S.Index) (U : Configuration g l) :=
    paidRate S x d β i U * F U
  have ha (i) : Integrable (a i) μ := wilsonRealInt (hf.const_mul _)
  have hb (i) : Integrable (b i) μ := wilsonRealInt ((channelRate_continuous S x d i).mul hf)
  have hc (i) : Integrable (c i) μ := wilsonRealInt ((paidRate_continuous S x d β i).mul hf)
  simp only [eq,transferredPrice,div_mul_eq_mul_div,Finset.sum_mul,sub_mul,integral_div]
  congr 1
  change (∫ U, ∑ i, (a i U - b i U) ∂μ) = ∫ U, ∑ i, (a i U - c i U) ∂μ
  have ab (i) : Integrable (fun U => a i U - b i U) μ := (ha i).sub (hb i)
  have ac (i) : Integrable (fun U => a i U - c i U) μ := (ha i).sub (hc i)
  rw [integral_finsetSum _ fun i _ => ab i,integral_finsetSum _ fun i _ => ac i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (ha i) (hb i),integral_sub (ha i) (hc i)]
  cases i with
  | inr j => rfl
  | inl k =>
    have z := law.derivative_zero ((channel_derivative S x d hl k).mul (linkDerivative_away hf away))
    simp only [mul_zero,add_zero] at z
    have zero : (∫ U, b (.inl k) U ∂μ) = 0 := z
    simp only [zero,c,paidRate,channelFactor,β,zero_mul,integral_zero]

theorem local_centered_pair (hl : 2 ≤ l.val) (law : LocalEditLaw μ (x,d.val.1))
    {F : Configuration g l → ℝ} (hf : Continuous F)
    (away : ∀ u U, F (editLink (x,d.val.1) u U) = F U) :
    (∫ U, fluctuation μ (plaqEnergy x d) U * F U ∂μ) =
      ∫ U, fluctuation μ (orbitPrice S x d) U * F U ∂μ := by
  have mean : (∫ U, plaqEnergy x d U ∂μ) =
      channelConstant S + ∫ U, orbitPrice S x d U ∂μ := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      local_orbit_pair S x d hl law (F := fun _ => 1) continuous_const (fun _ _ => rfl)
  have a {G : Configuration g l → ℝ} (cg : Continuous G) :
      (∫ U, fluctuation μ G U * F U ∂μ) =
        (∫ U, G U * F U ∂μ) - (∫ U, G U ∂μ) * (∫ U, F U ∂μ) := by
    have i : Integrable (fun U => G U * F U) μ := wilsonRealInt (cg.mul hf)
    simp only [fluctuation,sub_mul]
    rw [integral_sub i ((wilsonRealInt hf).const_mul _),integral_const_mul]
  rw [a (plaqEnergy_continuous _ _),a (orbitPrice_continuous _ _ _),
    local_orbit_pair S x d hl law hf away,mean]
  ring

theorem local_centered_connected [PreconnectedSpace g.image] (hl : 2 ≤ l.val)
    (law : LocalEditLaw μ (x,d.val.1))
    {F : Configuration g l → ℝ} (hf : Continuous F)
    (away : ∀ u U, F (editLink (x,d.val.1) u U) = F U) :
    (∫ U, fluctuation μ (plaqEnergy x d) U * F U ∂μ) = 0 := by
  obtain ⟨T⟩ := contact_split_exists (gaugeCore g)
  have z (U : Configuration g l) : orbitPrice T x d U = 0 := by
    unfold orbitPrice residualPrice
    erw [connected_defect_zero T (plaquette U x d.val.1 d.val.2),neg_zero,zero_div]
  rw [local_centered_pair T x d hl law hf away]
  simp [fluctuation,z]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.local_centered_pair
#print axioms Foundations.Substitutions.WilsonTick.local_centered_connected
