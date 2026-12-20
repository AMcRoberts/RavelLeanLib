import Foundations.Substitutions.WilsonTick.RavelGreenTail

/-! # Subpower control of Green entries along every regular Wilson family -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section

theorem log_cost {K s : ℝ} (hk : 0 < K) (hs : 0 < s) (d n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ D β : ℝ, 1 ≤ D → D ≤ t^n → 0 ≤ β →
      β ≤ s * Real.log D → K * (β^d*t)^2 ≤ t^4 := by
  have h : Tendsto (fun t : ℝ => K * (s * n)^(d*2) * (Real.log t ^ (d*2) / t))
      atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,mul_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (d*2) one_ne_zero).const_mul
        (K * (s * n)^(d*2))
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with t ht h1
  intro D β hD hn hb hβ
  have tp : 0 < t := by linarith
  have hle : β ≤ s * n * Real.log t := by
    have a := Real.log_le_log (by linarith : 0 < D) hn
    rw [Real.log_pow] at a
    rw [mul_assoc]
    exact hβ.trans (mul_le_mul_of_nonneg_left a hs.le)
  have hcost : K * β^(d*2) ≤ t := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hle (d*2)) hk.le).trans
    rw [mul_pow,← mul_assoc]
    rw [← mul_div_assoc,div_lt_iff₀ tp,one_mul] at ht
    exact ht.le
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcost (sq_nonneg t)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide))

/-- For each pair of sites, crossing the threshold t⁴ costs at most meshᵏ
whenever the mesh denominator is at most tⁿ. Both powers are arbitrary.
The mesh threshold is common to all physical periods. -/
theorem kernel_mesh_tail {g : GaugeGroup} (hg : g.IsSimple) {C : WilsonFamily g}
    (reg : WilsonRegularity C) (n k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, let L := C.period p * C.denominator N
      ∀ x y : Site L, ∀ t : ℝ, 1 ≤ t → (C.mesh N)⁻¹ ≤ t^n →
        (wilsonLaw g L (C.beta N p) C.haar).real (largeKernel g L x y (t^4)) ≤ C.mesh N ^ k := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  obtain ⟨s,hs,run⟩ := reg.running
  obtain ⟨K,hk,B,_,m,h⟩ := uniform_kernel_tail hg C.haar (n*(k+1))
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (log_cost hk (by positivity : 0 < 2*s) (finrank ℝ g.lieAlgebra + 1) n)
  have hd : Tendsto (fun N => (C.mesh N)⁻¹) atTop atTop := by
    simpa only [WilsonFamily.mesh,inv_inv,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp C.denominatorStrict.tendsto_atTop
  have hlog := Real.tendsto_log_atTop.comp hd
  have low := hlog.const_mul_atTop (half_pos hs)
  filter_upwards [run _ (half_pos hs),low.eventually_ge_atTop (max b 0),
    hd.eventually_gt_atTop 1,hd.eventually_ge_atTop B,hd.eventually_gt_atTop (a^n),
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop m] with N hr hlow hD hB hA hm
  intro p L x y t ht hnt
  let D := (C.mesh N)⁻¹
  have ld : 0 < Real.log D := Real.log_pos hD
  have lo : max b 0 ≤ s/2 * Real.log D := hlow
  have r := abs_lt.mp (hr p)
  have h₁ : max b 0 ≤ C.beta N p := by
    apply lo.trans
    apply le_of_lt
    exact (lt_div_iff₀ ld).mp (by unfold D; linarith)
  have h₂ : C.beta N p ≤ 2*s * Real.log D :=
    (div_le_iff₀ ld).mp (by unfold D; linarith)
  have at' : a ≤ t := by
    by_contra! h'
    exact (not_le_of_gt hA) (hnt.trans (pow_le_pow_left₀ (by linarith) h'.le n))
  have bd := ha t at' D _ hD.le hnt ((le_max_right _ _).trans h₁) h₂
  have ml : m ≤ L.val :=
    hm.trans (le_mul_of_one_le_left (Nat.zero_le _) (C.period p).pos)
  apply le_trans _ ((hb _ ((le_max_left _ _).trans h₁) ml x y t ht).trans ?_)
  · refine measureReal_mono ?_
    rintro U ⟨v,hv⟩
    exact ⟨v,(mul_le_mul_of_nonneg_right bd (norm_nonneg v)).trans_lt hv⟩
  · have dp : 0 < D := lt_trans zero_lt_one hD
    rw [pow_mul]
    have ep : C.mesh N ^ k = 1 / D^k := by simp [D]
    rw [ep,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans _ (pow_le_pow_left₀ dp.le hnt (k+1))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hB (by positivity)

private theorem sum_pointColor {g : GaugeGroup} {l : ℕ+} (F : ColorL2 g l) :
    (∑ y : Site l, pointColor y (F y)) = F := by
  apply WithLp.ofLp_injective
  funext x
  let ev : ColorL2 g l →ₗ[ℝ] WilsonColor g := {
    toFun := fun f => f x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change ev (∑ y : Site l, pointColor y (F y)) = F x
  rw [map_sum,Finset.sum_eq_single x]
  · change (Pi.single x (F x) : Site l → WilsonColor g) x = F x
    rw [Pi.single_eq_same]
  · intro z _ hz
    exact Pi.single_eq_of_ne (Ne.symm hz) _
  · simp

/-- No independence between the source and the Wilson field is required. -/
theorem green_on_source {g : GaugeGroup} {l : ℕ+} {U : Configuration g l} {R : ℝ}
    (x : Site l) (h : ∀ y, U ∉ largeKernel g l x y R) (F : ColorL2 g l) :
    ‖colorGreen U F x‖ ≤ R * ∑ y, ‖F y‖ := by
  let ev : ColorL2 g l →ₗ[ℝ] WilsonColor g := {
    toFun := fun f => f x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change ‖ev (colorGreen U F)‖ ≤ _
  conv_lhs => rw [← sum_pointColor F,map_sum,map_sum]
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun y _ => le_of_not_gt fun hgt => h y ⟨F y,hgt⟩

def largeGreen (g : GaugeGroup) (l : ℕ+) (R : ℝ) : Set (Configuration g l) :=
  {U | ∃ (x : Site l) (F : ColorL2 g l), R * (∑ y, ‖F y‖) < ‖colorGreen U F x‖}

/-- Uniform bound for the full ℓ¹ to ℓ∞ response on every polynomially
growing physical box. In particular this applies to every fixed period. -/
theorem green_mesh_tail {g : GaugeGroup} (hg : g.IsSimple) {C : WilsonFamily g}
    (reg : WilsonRegularity C) (n k q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, (C.period p).val ≤ (C.denominator N).val ^ q →
      let L := C.period p * C.denominator N
      ∀ t : ℝ, 1 ≤ t → (C.mesh N)⁻¹ ≤ t^n →
        (wilsonLaw g L (C.beta N p) C.haar).real (largeGreen g L (t^4)) ≤ C.mesh N ^ k := by
  have : IsProbabilityMeasure C.haar := C.probability
  let r := (q+1)*8
  filter_upwards [kernel_mesh_tail hg reg n (r+k)] with N h
  intro p hp L t ht hd
  let μ := wilsonLaw g L (C.beta N p) C.haar
  let A := fun z : Site L × Site L => largeKernel g L z.1 z.2 (t^4)
  have sub : largeGreen g L (t^4) ⊆ ⋃ z ∈ (Finset.univ : Finset (Site L × Site L)), A z := by
    rintro U ⟨x,F,hf⟩
    by_contra hn
    apply (not_lt_of_ge (green_on_source (U := U) (R := t^4) x _ F)) hf
    intro y hy
    exact hn (Set.mem_iUnion₂.mpr ⟨(x,y),Finset.mem_univ _,hy⟩)
  apply (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun z _ => h p z.1 z.2 t ht hd)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  let D := (C.denominator N).val
  have card : Fintype.card (Site L) = L.val^4 := by
    rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 4 from Fintype.card_fin 4]
  have cl : L.val ≤ D^(q+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ hp
  have cnt : (Fintype.card (Site L × Site L) : ℝ) ≤ (D:ℝ)^r := by
    exact_mod_cast (show Fintype.card (Site L × Site L) ≤ D^r by
      rw [Fintype.card_prod,card,← pow_add]
      unfold r
      rw [pow_mul]
      exact Nat.pow_le_pow_left cl 8)
  have dpos : (0:ℝ) < D := by exact_mod_cast (C.denominator N).pos
  change _ * ((D:ℝ)⁻¹)^(r+k) ≤ ((D:ℝ)⁻¹)^k
  apply (mul_le_mul_of_nonneg_right cnt (by positivity)).trans_eq
  rw [pow_add,← mul_assoc,inv_pow,mul_inv_cancel₀ (by positivity),one_mul]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.green_mesh_tail
