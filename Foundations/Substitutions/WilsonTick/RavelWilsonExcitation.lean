import Foundations.Substitutions.WilsonTick.RavelPairedWilson

/-! # A boundary excitation of uniformly positive Wilson weight -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set
noncomputable section
open scoped Matrix.Norms.Frobenius
variable {g : GaugeGroup} {l : ℕ+}

theorem small_price_interval (G : YM.Gauge) (hg : G.Simple) :
    ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) δ, ∃ u : G.El, G.price u = r := by
  obtain ⟨X,hx,Y,_,hne⟩ := hg.1
  let v := G.colorIso.symm ⟨X,hx⟩
  have hv : G.colorMat v = X := congrArg Subtype.val (G.colorIso.apply_symm_apply ⟨X,hx⟩)
  have nv : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    exact hne (by rw [← hv]; simp)
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nv)]
  have ex : ∃ z : G.Color, 0 < G.price (G.lieExp z) := by
    by_contra! bad
    have eq (z) : G.lieExp z = 1 := by
      have a := G.chord_price (G.lieExp z)
      have b : G.chord (G.lieExp z) = 0 := by nlinarith [bad z]
      apply G.mat_injective
      rw [G.mat_one]
      unfold YM.Gauge.chord at b
      have hp : (0:ℝ) < G.repDim := Nat.cast_pos.mpr G.dimPos
      exact sub_eq_zero.mp (norm_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right (by positivity)))
    have comm (x : G.Color) : G.ad x w = 0 := by
      have ha := YM.UVNext.FreeStress.adjoint_derivative x w
      simp_rw [eq,G.adjoint_one] at ha
      exact ha.unique (hasDerivAt_const _ _)
    rw [central_zero hg comm,norm_zero] at hw
    exact zero_ne_one hw
  obtain ⟨z,hz⟩ := ex
  let f (t : ℝ) := G.price (G.lieExp (t • z))
  have cf : Continuous f := G.continuous_price.comp (G.lieExp_cont.comp
    (continuous_id.smul continuous_const))
  have one : G.lieExp 0 = 1 := G.mat_injective (by simp)
  have f0 : f 0 = 0 := by simp [f,one]
  refine ⟨_,hz,fun r hr => ?_⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc zero_le_one cf.continuousOn
    (show r ∈ Icc (f 0) (f 1) from ⟨f0.trans_le hr.1,by simpa [f] using hr.2⟩)
  exact ⟨G.lieExp (t • z),ht⟩

def faceGate (β K : ℝ) (U : Configuration g l) : ℝ :=
  min 1 (max 0 (β * plaqEnergy 0 baseFace U - K))

theorem faceGate_continuous (β K : ℝ) : Continuous (faceGate (g := g) (l := l) β K) :=
  continuous_const.min (continuous_const.max
    (((plaqEnergy_continuous _ _).const_mul _).sub continuous_const))

theorem gate_range (β K : ℝ) (U : Configuration g l) : faceGate β K U ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem gate_lower (β K : ℝ) (U : Configuration g l) :
    K * faceGate β K U ≤ β * plaqEnergy 0 baseFace U * faceGate β K U := by
  rcases le_total K (β * plaqEnergy 0 baseFace U) with h|h
  · exact mul_le_mul_of_nonneg_right h (gate_range β K U).1
  · simp [faceGate,max_eq_left (sub_nonpos.mpr h)]

private theorem price_move (G : YM.Gauge) (u P : G.El) :
    G.price u ≤ 2 * (G.price (u*P) + G.price P) := by
  have t := G.chord_triangle (u*P) P⁻¹
  rw [mul_inv_cancel_right,G.chord_inv] at t
  nlinarith [pow_le_pow_left₀ (G.chord_nonneg u) t 2,G.chord_price u,
    G.chord_price (u*P),G.chord_price P,sq_nonneg (G.chord (u*P)-G.chord P)]

def gateMass (K : ℝ) := (1 + 2*Real.exp (48*(K+1)))⁻¹

theorem gateMass_pos (K : ℝ) : 0 < gateMass K := by unfold gateMass; positivity

private theorem gate_cover (hl : 2 ≤ l.val) {β K : ℝ} (hb : 0 < β) (u : g.image)
    (hu : β * (gaugeCore g).price u = 4*(K+1)) (U : Configuration g l) :
    let B := faceGate (g := g) (l := l) β K
    let e : Site l × Axis := (0,0)
    1 ≤ B U + Real.exp (48*(K+1)) *
      (linkRatio β e u U * B (editLink e u U) + linkRatio β e u⁻¹ U * B (editLink e u⁻¹ U)) := by
  intro B e
  have nn (v : g.image) : 0 ≤ linkRatio β e v U * B (editLink e v U) :=
    mul_nonneg (Real.exp_pos _).le (gate_range _ _ _).1
  have active (V : Configuration g l) (h : K+1 ≤ β * plaqEnergy 0 baseFace V) : B V = 1 :=
    min_eq_left (le_max_of_le_right (by linarith))
  by_cases high : K+1 ≤ β * plaqEnergy 0 baseFace U
  · rw [active U high]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (add_nonneg (nn _) (nn _)))
  have jump (v : g.image) (hv : β * (gaugeCore g).price v = 4*(K+1)) :
      B (editLink e v U) = 1 := by
    apply active
    have eq : plaquette (editLink e v U) 0 0 1 = v * plaquette U 0 0 1 :=
      first_edit hl 0 baseFace v U
    change K+1 ≤ β * (gaugeCore g).price (plaquette (editLink e v U) 0 0 1)
    rw [eq]
    change ¬ K+1 ≤ β * (gaugeCore g).price (plaquette U 0 0 1) at high
    have p := mul_le_mul_of_nonneg_left (price_move (gaugeCore g) v (plaquette U 0 0 1)) hb.le
    have q : β * (gaugeCore g).price v ≤
        β * (2 * ((gaugeCore g).price (v * plaquette U 0 0 1) +
          (gaugeCore g).price (plaquette U 0 0 1))) := p
    linarith only [high,hv,q]
  have inv : β * (gaugeCore g).price u⁻¹ = 4*(K+1) :=
    (congrArg (β * ·) ((gaugeCore g).price_inv u)).trans hu
  apply le_add_of_nonneg_of_le (gate_range β K U).1
  rw [jump u hu,jump u⁻¹ inv,mul_one,mul_one,mul_add]
  have cost : β * (linkActionChange e u U + linkActionChange e u⁻¹ U) ≤ 96*(K+1) := by
    apply (mul_le_mul_of_nonneg_left (first_axis_pair_cost hl 0 u U) hb.le).trans
    linarith
  have pay (v : g.image) (h : β * linkActionChange e v U ≤ 48*(K+1)) :
      1 ≤ Real.exp (48*(K+1)) * linkRatio β e v U := by
    rw [linkRatio,← Real.exp_add,Real.one_le_exp_iff]
    linarith
  by_cases a : β * linkActionChange e u U ≤ 48*(K+1)
  · exact (pay _ a).trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  · exact (pay u⁻¹ (by linarith)).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

/-- The full action prices the two edits on one law. Any nonnegative
continuous exterior weight may bias that law, provided it is unchanged
by editing the selected link. All incident interactions are retained. -/
theorem weighted_gate_lower (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      ∀ F : Configuration g l → ℝ, Continuous F → (∀ U, 0 ≤ F U) →
      (∀ v U, F (editLink (0,0) v U) = F U) →
      let μ := wilsonLaw g l β haar
      gateMass K * (∫ U, F U ∂μ) ≤ ∫ U, faceGate β K U * F U ∂μ := by
  obtain ⟨δ,hd,h⟩ := small_price_interval (gaugeCore g) (gaugeCore_simple hg)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*(K+1)/δ)] with β hb hi
  intro l hl F hf hn fix μ
  obtain ⟨w,hu⟩ := h (4*(K+1)/β) ⟨by positivity,(div_le_iff₀ hb).mpr
    (by rw [mul_comm δ]; exact (div_le_iff₀ hd).mp hi)⟩
  let u : g.image := w
  have eq : β * (gaugeCore g).price u = 4*(K+1) := by unfold u; rw [hu,mul_div_cancel₀ _ hb.ne']
  let e : Site l × Axis := (0,0)
  let B := faceGate (g := g) (l := l) β K
  let A (U : Configuration g l) := B U * F U
  let V (v : g.image) (U : Configuration g l) := linkRatio β e v U * A (editLink e v U)
  let c := Real.exp (48*(K+1))
  have ca : Continuous A := (faceGate_continuous _ _).mul hf
  have int {f : Configuration g l → ℝ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iv (v) : Integrable (V v) μ :=
    int ((linkRatio_continuous β e v).mul (ca.comp (editLink_continuous e v)))
  have mass (v) : (∫ U, V v U ∂μ) = ∫ U, A U ∂μ := by
    have q := link_response haar β e v (ca.comp (editLink_continuous e v))
    have cancel (U : Configuration g l) : editLink e v (editLink e v⁻¹ U) = U := by
      simpa only [inv_inv] using editLink_inverse e v⁻¹ U
    simp only [Function.comp_apply,cancel] at q
    exact q
  have pay (U : Configuration g l) : F U ≤ A U + c * (V u U + V u⁻¹ U) := by
    have fixed (v) : F (editLink e v U) = F U := fix _ _
    simp only [V,A,fixed,← mul_assoc,← add_mul]
    have q := mul_le_mul_of_nonneg_right (gate_cover hl hb u eq U) (hn U)
    rw [one_mul] at q
    exact q
  have vs : Integrable (fun U => V u U + V u⁻¹ U) μ := (iv u).add (iv u⁻¹)
  have b := integral_mono (int hf) ((int ca).add (vs.const_mul c)) pay
  simp only [Pi.add_apply] at b
  rw [integral_add (int ca) (vs.const_mul c),integral_const_mul,integral_add (iv u) (iv u⁻¹),
    mass,mass] at b
  change (1+2*c)⁻¹ * (∫ U, F U ∂μ) ≤ ∫ U, A U ∂μ
  rw [inv_mul_le_iff₀ (by unfold c; positivity : 0 < 1+2*c)]
  linarith

theorem gate_lower_uniform (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      gateMass K ≤ ∫ U, faceGate β K U ∂wilsonLaw g l β haar := by
  filter_upwards [weighted_gate_lower hg haar hk] with β h l hl
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    h hl (fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ _ => rfl)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.weighted_gate_lower
