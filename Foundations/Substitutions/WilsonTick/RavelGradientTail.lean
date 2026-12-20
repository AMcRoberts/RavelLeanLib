import Foundations.Substitutions.WilsonTick.RavelGreenMesh

/-! # Uniform control of the full covariant gradient in ℓ² -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section

def weakGradient (g : GaugeGroup) (l : ℕ+) (R : ℝ) :=
  {U : Configuration g l | ∃ F : ColorL2 g l, R * ‖colorGradient U F‖^2 < ‖F‖^2}

private theorem gradient_tail {g : GaugeGroup} (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      ∀ ε > 0, ε ≤ 1 → ∀ I : Finset (Fin l.val), finrank ℝ g.lieAlgebra ≤ I.card →
      (wilsonLaw g l β haar).real (weakGradient g l (spineCost (l := l) I / ε^2)) ≤
          (l.val:ℝ)^4 * (3 ^ finrank ℝ g.lieAlgebra * (C * β ^ finrank ℝ g.lieAlgebra) ^ I.card *
            ε ^ (I.card - finrank ℝ g.lieAlgebra)) := by
  obtain ⟨C,hc,h⟩ := nearParallel_decay hg haar
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with β hb
  intro l hl ε he h1 I hi
  let μ := wilsonLaw g l β haar
  let A := nearParallel g l I ε
  let E (z : Site l) := shiftConf z ⁻¹' A
  have sub : weakGradient g l (spineCost (l := l) I / ε^2) ⊆
      ⋃ z ∈ (Finset.univ : Finset (Site l)), E z := by
    rintro U ⟨F,hF⟩
    by_contra hn
    have b := local_coercivity U F I he Finset.univ
      (fun z hz h' => hn (Set.mem_iUnion₂.mpr ⟨z,hz,h'⟩))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm _ (ε^2)] at hF
    rw [← PiLp.norm_sq_eq_of_L2] at b
    exact (not_lt_of_ge b) hF
  have each (z : Site l) : μ.real (E z) ≤ μ.real A := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have a := Measure.le_map_apply (μ := μ) (shiftConf_continuous z).measurable.aemeasurable A
    rw [show μ.map (shiftConf z) = μ from wilsonLaw_map_shiftConf z β haar] at a
    exact a
  apply (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun z _ => (each z).trans (hb hl ε he h1 I hi))).trans_eq
  have card : Fintype.card (Site l) = l.val^4 := by
    rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 4 from Fintype.card_fin 4]
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow]

theorem uniform_gradient_tail {g : GaugeGroup} (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (p : ℕ) :
    ∃ K > 0, ∃ B > 0, ∃ m : ℕ, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, m ≤ l.val →
      ∀ t : ℝ, 1 ≤ t → (wilsonLaw g l β haar).real
        (weakGradient g l (K * (β^(finrank ℝ g.lieAlgebra+1)*t)^2)) ≤ (l.val:ℝ)^4 * (B / t^p) := by
  let d := finrank ℝ g.lieAlgebra
  let m := d*(d+1) + p + 2
  have m2 : 2 ≤ m := by unfold m; omega
  have dm : d ≤ m := by unfold m; nlinarith
  obtain ⟨C,hc,h⟩ := gradient_tail hg haar
  have hk : 0 < loopBudget m := by
    have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    exact Finset.sum_pos (fun j _ => by positivity) Finset.univ_nonempty
  refine ⟨loopBudget m,hk,3^d*C^m,by positivity,m,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with β hb hβ
  intro l hl t ht
  let r := β^(d+1)*t
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) ht
  have hp : 0 < r := by linarith
  have card : (firstLoops (l := l) hl).card = m := by simp [firstLoops]
  have e := hb (m2.trans hl) (1/r) (by positivity) (one_div_le_one_div_of_le (by norm_num) hr |>.trans (by norm_num))
    (firstLoops (l := l) hl) (card.symm ▸ dm)
  rw [card,prefix_cost,one_div,inv_pow,div_inv_eq_mul] at e
  apply e.trans
  have a := cancel_cost hβ hc ht d m p (by unfold m; omega)
    (by unfold m; rw [Nat.mul_add]; simp; omega)
  rw [one_div] at a
  rw [mul_assoc ((3:ℝ)^finrank ℝ g.lieAlgebra),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)

theorem gradient_mesh_tail {g : GaugeGroup} (hg : g.IsSimple) {C : WilsonFamily g}
    (reg : WilsonRegularity C) (n k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, let L := C.period p * C.denominator N
      ∀ t : ℝ, 1 ≤ t → (C.mesh N)⁻¹ ≤ t^n →
        (wilsonLaw g L (C.beta N p) C.haar).real (weakGradient g L (t^4)) ≤ (L.val:ℝ)^4 * C.mesh N ^ k := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  obtain ⟨s,hs,run⟩ := reg.running
  obtain ⟨K,hk,B,_,m,h⟩ := uniform_gradient_tail hg C.haar (n*(k+1))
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
  intro p L t ht hnt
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
  apply le_trans _ ((hb _ ((le_max_left _ _).trans h₁) ml t ht).trans ?_)
  · refine measureReal_mono ?_
    rintro U ⟨v,hv⟩
    exact ⟨v,(mul_le_mul_of_nonneg_right bd (sq_nonneg _)).trans_lt hv⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have dp : 0 < D := lt_trans zero_lt_one hD
    rw [pow_mul]
    have ep : C.mesh N ^ k = 1 / D^k := by simp [D]
    rw [ep,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans _ (pow_le_pow_left₀ dp.le hnt (k+1))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hB (by positivity)


end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.gradient_mesh_tail
