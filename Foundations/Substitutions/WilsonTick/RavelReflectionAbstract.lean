import Foundations.Substitutions.WilsonTick.RavelReflectionKernel

/-!
# Reflection positivity, abstract form (Osterwalder–Seiler)

Configurations split as `(X, Y, V)`: positive half `X`, mirrored negative half `Y`, crossing
links `V`, each with product Haar measure. Hypotheses:

* positive-half gauge transformations `γ W` preserve Haar measure and the half energy `Sp`;
* after writing `V = W W'⁻¹` and gauge-transforming each half by its own factor, the crossing
  energy becomes `-c ⟨a X, a Y⟩` (`hcross`).

Conclusion (`reflection_positive_abstract`):
`0 ≤ Re ∭ F X · conj (F Y) · exp (-(Sp X + Sp Y + Sc X Y V))`.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] {μG : Measure G} [IsProbabilityMeasure μG]
  [μG.IsMulRightInvariant]
variable {Pl Cr ι : Type*} [Fintype Pl] [Fintype Cr] [Fintype ι] [DecidableEq Cr]

local notation "νP" => Measure.pi fun _ : Pl => μG
local notation "νC" => Measure.pi fun _ : Cr => μG

private lemma bdd_integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {g : Ω → ℂ} (hg : Measurable g) (C : ℝ) (hC : ∀ ω, ‖g ω‖ ≤ C) : Integrable g ν :=
  Integrable.mono' (integrable_const C) hg.aestronglyMeasurable (Eventually.of_forall hC)

/-- Right multiplication by a fixed configuration preserves product Haar measure. -/
theorem pi_mul_right_measurePreserving (W' : Cr → G) :
    MeasurePreserving (fun V : Cr → G => V * W') νC νC :=
  measurePreserving_pi _ _ fun i => measurePreserving_mul_right μG (W' i)

/-- Writing a Haar configuration as `W W'⁻¹` with independent Haar factors. -/
theorem integral_split (φ : (Cr → G) → ℂ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ V, ‖φ V‖ ≤ C) :
    ∫ V, φ V ∂νC = ∫ W', ∫ W, φ (W * W'⁻¹) ∂νC ∂νC := by
  have h : ∀ W' : Cr → G, ∫ W, φ (W * W'⁻¹) ∂νC = ∫ V, φ V ∂νC := fun W' =>
    (pi_mul_right_measurePreserving (μG := μG) W'⁻¹).integral_comp
      (by exact (MeasurableEquiv.mulRight W'⁻¹).measurableEmbedding) φ
  simp_rw [h]
  simp

local notation "νPP" => Measure.prod (Measure.pi fun _ : Pl => μG) (Measure.pi fun _ : Pl => μG)
local notation "νCC" => Measure.prod (Measure.pi fun _ : Cr => μG) (Measure.pi fun _ : Cr => μG)

theorem reflection_floor_abstract
    (γ : (Cr → G) → (Pl → G) → (Pl → G))
    (hγm : Measurable fun p : (Pl → G) × (Cr → G) => γ p.2 p.1)
    (hγp : ∀ W, MeasurePreserving (γ W) νP νP)
    (Sp : (Pl → G) → ℝ) (hSpm : Measurable Sp) {Bp : ℝ} (hSpb : ∀ X, |Sp X| ≤ Bp)
    (hSpγ : ∀ W X, Sp (γ W X) = Sp X)
    (Sc : (Pl → G) → (Pl → G) → (Cr → G) → ℝ)
    (hScm : Measurable fun p : ((Pl → G) × (Pl → G)) × (Cr → G) => Sc p.1.1 p.1.2 p.2)
    {Bc : ℝ} (hScb : ∀ X Y V, |Sc X Y V| ≤ Bc)
    (a : (Pl → G) → ι → ℝ) (ham : ∀ i, Measurable fun X => a X i) {Ba : ℝ}
    (hab : ∀ X i, |a X i| ≤ Ba) {c : ℝ} (hc : 0 ≤ c)
    (hcross : ∀ W W' X Y, Sc (γ W X) (γ W' Y) (W * W'⁻¹) = -(c * ∑ i, a X i * a Y i))
    (F : (Pl → G) → ℂ) (hFm : Measurable F) {BF : ℝ} (hBF : 0 ≤ BF) (hFb : ∀ X, ‖F X‖ ≤ BF) (m : ℕ) :
    c^m / m.factorial * featurePower νP a
      (fun X => (∫ W, F (γ W X) ∂νC) * ((Real.exp (-Sp X) : ℝ) : ℂ)) m ≤ (∫ X, ∫ Y, ∫ V, F X * starRingEnd ℂ (F Y) *
      ((Real.exp (-(Sp X + Sp Y + Sc X Y V)) : ℝ) : ℂ) ∂νC ∂νP ∂νP).re := by
  set Φ : (Pl → G) → (Pl → G) → (Cr → G) → ℂ := fun X Y V =>
    F X * starRingEnd ℂ (F Y) * ((Real.exp (-(Sp X + Sp Y + Sc X Y V)) : ℝ) : ℂ)
  set M : ℝ := BF * BF * Real.exp (2 * Bp + Bc)
  have hBp : 0 ≤ Bp := (abs_nonneg _).trans (hSpb (fun _ => 1))
  have hΦb : ∀ X Y V, ‖Φ X Y V‖ ≤ M := by
    intro X Y V
    simp only [Φ, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (mul_le_mul (hFb X) (hFb Y) (norm_nonneg _) hBF)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    have := hSpb X; have := hSpb Y; have := hScb X Y V
    have := neg_abs_le (Sp X); have := neg_abs_le (Sp Y); have := neg_abs_le (Sc X Y V)
    linarith
  have hconj : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hΦV : ∀ X Y, Measurable (Φ X Y) := fun X Y => by
    have hS : Measurable fun V : Cr → G => Sc X Y V :=
      hScm.comp (f := fun V : Cr → G => ((X, Y), V)) (measurable_const.prodMk measurable_id)
    have hE : Measurable fun V : Cr → G => -(Sp X + Sp Y + Sc X Y V) :=
      (measurable_const.add hS).neg
    exact measurable_const.mul (Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hE))
  set Ψ : ((Pl → G) × (Pl → G)) × ((Cr → G) × (Cr → G)) → ℂ :=
    fun ω => Φ ω.1.1 ω.1.2 (ω.2.2 * ω.2.1⁻¹)
  have hΨm : Measurable Ψ := by
    have hV : Measurable fun ω : ((Pl → G) × (Pl → G)) × ((Cr → G) × (Cr → G)) =>
        ω.2.2 * ω.2.1⁻¹ := (measurable_snd.comp measurable_snd).mul
          (measurable_fst.comp measurable_snd).inv
    have hS : Measurable fun ω : ((Pl → G) × (Pl → G)) × ((Cr → G) × (Cr → G)) =>
        Sc ω.1.1 ω.1.2 (ω.2.2 * ω.2.1⁻¹) := hScm.comp (measurable_fst.prodMk hV)
    exact ((hFm.comp (measurable_fst.comp measurable_fst)).mul
      (hconj.comp (hFm.comp (measurable_snd.comp measurable_fst)))).mul
      (Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((((hSpm.comp (measurable_fst.comp measurable_fst)).add
          (hSpm.comp (measurable_snd.comp measurable_fst))).add hS).neg)))
  have hΨi : Integrable Ψ (Measure.prod νPP νCC) :=
    bdd_integrable hΨm M fun ω => hΦb _ _ _
  -- A: split the crossing links and gather into one product integral
  have stepA : (∫ X, ∫ Y, ∫ V, Φ X Y V ∂νC ∂νP ∂νP) = ∫ ω, Ψ ω ∂(Measure.prod νPP νCC) := by
    rw [integral_prod _ hΨi, integral_prod _ hΨi.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    rw [integral_split (Φ X Y) (hΦV X Y) M (hΦb X Y), integral_prod]
    exact bdd_integrable (hΨm.comp (measurable_const.prodMk measurable_id)) M fun q => hΦb _ _ _
  -- B: crossing links outside; gauge change of variables inside
  set K : (Pl → G) × (Pl → G) → ℝ := fun p =>
    Real.exp (-(Sp p.1) - Sp p.2 + c * ∑ i, a p.1 i * a p.2 i)
  set H : ((Cr → G) × (Cr → G)) → ((Pl → G) × (Pl → G)) → ℂ := fun q p =>
    F (γ q.2 p.1) * starRingEnd ℂ (F (γ q.1 p.2)) * ((K p : ℝ) : ℂ)
  have stepB : ∀ q, ∫ p, Ψ (p, q) ∂νPP = ∫ p, H q p ∂νPP := by
    intro q
    have hT : MeasurePreserving (Prod.map (γ q.2) (γ q.1)) νPP νPP :=
      (hγp q.2).prod (hγp q.1)
    have hmeas : Measurable fun p : (Pl → G) × (Pl → G) => Ψ (p, q) :=
      hΨm.comp (measurable_id.prodMk measurable_const)
    have e := integral_map (μ := νPP) hT.measurable.aemeasurable
      (hmeas.aestronglyMeasurable (μ := Measure.map (Prod.map (γ q.2) (γ q.1)) νPP))
    rw [hT.map_eq] at e
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Ψ, Φ, H, K, Prod.map_fst, Prod.map_snd, hSpγ, hcross]
    congr 3
    ring
  -- C: swap back, factor the gauge averages
  set A : (Pl → G) → ℂ := fun X => ∫ W, F (γ W X) ∂νC
  have hAm : Measurable A :=
    (StronglyMeasurable.integral_prod_right (ν := νC) (f := fun X W => F (γ W X))
      (hFm.comp hγm).stronglyMeasurable).measurable
  have hAb : ∀ X, ‖A X‖ ≤ BF := fun X => by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ W, ‖F (γ W X)‖ ∂νC ≤ ∫ _W, BF ∂νC :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun W => hFb _)
      _ = BF := by simp
  have hHm : Measurable fun z : ((Cr → G) × (Cr → G)) × ((Pl → G) × (Pl → G)) => H z.1 z.2 := by
    have hK : Measurable K := Real.continuous_exp.measurable.comp
      (((hSpm.comp measurable_fst).neg.sub (hSpm.comp measurable_snd)).add
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          ((ham i).comp measurable_fst).mul ((ham i).comp measurable_snd))))
    exact ((hFm.comp (hγm.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)))).mul
      (hconj.comp (hFm.comp (hγm.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)))))).mul
      (Complex.measurable_ofReal.comp (hK.comp measurable_snd))
  have hKb : ∀ p, |K p| ≤ Real.exp (2 * Bp + c * (Fintype.card ι * Ba ^ 2)) := by
    intro p
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hs : ∑ i, a p.1 i * a p.2 i ≤ Fintype.card ι * Ba ^ 2 := by
      calc ∑ i, a p.1 i * a p.2 i ≤ ∑ _i : ι, Ba ^ 2 := Finset.sum_le_sum fun i _ => by
            have h1 := hab p.1 i; have h2 := hab p.2 i
            calc a p.1 i * a p.2 i ≤ |a p.1 i * a p.2 i| := le_abs_self _
              _ = |a p.1 i| * |a p.2 i| := abs_mul _ _
              _ ≤ Ba * Ba := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
              _ = Ba ^ 2 := by ring
        _ = Fintype.card ι * Ba ^ 2 := by simp
    have := hSpb p.1; have := hSpb p.2
    have := neg_abs_le (Sp p.1); have := neg_abs_le (Sp p.2)
    nlinarith [mul_le_mul_of_nonneg_left hs hc]
  have hHi : Integrable (fun z : ((Cr → G) × (Cr → G)) × ((Pl → G) × (Pl → G)) => H z.1 z.2)
      (Measure.prod νCC νPP) :=
    bdd_integrable hHm (BF * BF * Real.exp (2 * Bp + c * (Fintype.card ι * Ba ^ 2))) fun z => by
      simp only [H, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hBF) (hKb _)
        (abs_nonneg _) (by positivity)
  have stepD : ∀ p, ∫ q, H q p ∂νCC = A p.1 * starRingEnd ℂ (A p.2) * ((K p : ℝ) : ℂ) := by
    intro p
    have : (fun q : (Cr → G) × (Cr → G) => H q p) =
        fun q => (starRingEnd ℂ (F (γ q.1 p.2)) * F (γ q.2 p.1)) * ((K p : ℝ) : ℂ) := by
      funext q; simp only [H]; ring
    rw [this, integral_mul_const, integral_prod_mul (f := fun W' => starRingEnd ℂ (F (γ W' p.2)))
      (g := fun W => F (γ W p.1)), integral_conj]
    ring
  -- assemble
  set ψ : (Pl → G) → ℂ := fun X => A X * ((Real.exp (-(Sp X)) : ℝ) : ℂ)
  have hfinal : (∫ X, ∫ Y, ∫ V, Φ X Y V ∂νC ∂νP ∂νP) =
      ∫ X, ∫ Y, ψ X * starRingEnd ℂ (ψ Y) *
        ((Real.exp (c * ∑ i, a X i * a Y i) : ℝ) : ℂ) ∂νP ∂νP := by
    rw [stepA, integral_prod_symm _ hΨi]
    simp_rw [stepB]
    rw [integral_integral_swap hHi]
    simp_rw [stepD]
    rw [← integral_prod (f := fun p : (Pl → G) × (Pl → G) =>
      ψ p.1 * starRingEnd ℂ (ψ p.2) * ((Real.exp (c * ∑ i, a p.1 i * a p.2 i) : ℝ) : ℂ))]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [ψ, K, map_mul, Complex.conj_ofReal]
      rw [show -(Sp p.1) - Sp p.2 + c * ∑ i, a p.1 i * a p.2 i =
        -(Sp p.1) + -(Sp p.2) + c * ∑ i, a p.1 i * a p.2 i by ring, Real.exp_add, Real.exp_add]
      push_cast; ring
    · refine bdd_integrable ?_ (BF * Real.exp Bp * (BF * Real.exp Bp) *
        Real.exp (c * (Fintype.card ι * Ba ^ 2))) fun p => ?_
      · exact ((hAm.comp measurable_fst).mul (Complex.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (hSpm.comp measurable_fst).neg))).mul
          (hconj.comp ((hAm.comp measurable_snd).mul (Complex.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (hSpm.comp measurable_snd).neg))))
          |>.mul (Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
              ((ham i).comp measurable_fst).mul ((ham i).comp measurable_snd)))))
      · have hψ : ∀ X, ‖ψ X‖ ≤ BF * Real.exp Bp := fun X => by
          simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hAb X) (Real.exp_le_exp.mpr (by linarith [neg_abs_le (Sp X), hSpb X]))
            (Real.exp_pos _).le hBF
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (mul_le_mul (hψ _) (hψ _) (norm_nonneg _) (by positivity))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ hc
        calc ∑ i, a p.1 i * a p.2 i ≤ ∑ _i : ι, Ba ^ 2 := Finset.sum_le_sum fun i _ => by
              have h1 := hab p.1 i; have h2 := hab p.2 i
              calc a p.1 i * a p.2 i ≤ |a p.1 i| * |a p.2 i| := by
                    rw [← abs_mul]; exact le_abs_self _
                _ ≤ Ba * Ba := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
                _ = Ba ^ 2 := by ring
          _ = Fintype.card ι * Ba ^ 2 := by simp
  change c^m / m.factorial * featurePower νP a ψ m ≤ (∫ X, ∫ Y, ∫ V, Φ X Y V ∂νC ∂νP ∂νP).re
  rw [hfinal]
  exact kernel_exp_floor (μ := νP)
    { v := a, f := ψ, v_meas := ham,
      f_meas := hAm.mul (Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hSpm.neg)),
      B := Ba, v_bound := hab, F := BF * Real.exp Bp, F_nonneg := by positivity,
      f_bound := fun X => by
        simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hAb X) (Real.exp_le_exp.mpr (by linarith [neg_abs_le (Sp X), hSpb X]))
          (Real.exp_pos _).le hBF } hc m

/-- **Reflection positivity (abstract Osterwalder–Seiler).** -/
theorem reflection_positive_abstract
    (γ : (Cr → G) → (Pl → G) → (Pl → G))
    (hγm : Measurable fun p : (Pl → G) × (Cr → G) => γ p.2 p.1)
    (hγp : ∀ W, MeasurePreserving (γ W) νP νP)
    (Sp : (Pl → G) → ℝ) (hSpm : Measurable Sp) {Bp : ℝ} (hSpb : ∀ X, |Sp X| ≤ Bp)
    (hSpγ : ∀ W X, Sp (γ W X) = Sp X)
    (Sc : (Pl → G) → (Pl → G) → (Cr → G) → ℝ)
    (hScm : Measurable fun p : ((Pl → G) × (Pl → G)) × (Cr → G) => Sc p.1.1 p.1.2 p.2)
    {Bc : ℝ} (hScb : ∀ X Y V, |Sc X Y V| ≤ Bc)
    (a : (Pl → G) → ι → ℝ) (ham : ∀ i, Measurable fun X => a X i) {Ba : ℝ}
    (hab : ∀ X i, |a X i| ≤ Ba) {c : ℝ} (hc : 0 ≤ c)
    (hcross : ∀ W W' X Y, Sc (γ W X) (γ W' Y) (W * W'⁻¹) = -(c * ∑ i, a X i * a Y i))
    (F : (Pl → G) → ℂ) (hFm : Measurable F) {BF : ℝ} (hBF : 0 ≤ BF) (hFb : ∀ X, ‖F X‖ ≤ BF) :
    0 ≤ (∫ X, ∫ Y, ∫ V, F X * starRingEnd ℂ (F Y) *
      ((Real.exp (-(Sp X + Sp Y + Sc X Y V)) : ℝ) : ℂ) ∂νC ∂νP ∂νP).re := by
  exact (mul_nonneg (by positivity) (featurePower_nonneg _ _ _ _)).trans
    (reflection_floor_abstract (μG := μG) γ hγm hγp Sp hSpm hSpb hSpγ Sc hScm hScb
      a ham hab hc hcross F hFm hBF hFb 0)

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.reflection_positive_abstract
