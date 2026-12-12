import Foundations.Substitutions.WilsonTick.Sphere
import Foundations.Substitutions.WilsonTick.Commutator

/-! The first-coordinate law of the unit-sphere measure of `ℍ`.

* `polar`: `∫_ℍ f (y / ‖y‖) w (‖y‖) dy = (∫ f dσ) · ∫_{r > 0} r³ w r` (Mathlib's polar decomposition
  `volume ≅ σ ⊗ r³ dr`).
* `coords`: `ψ (a, v) = a + v₀ i + v₁ j + v₂ k` is volume preserving from `ℝ × ℝ³` to `ℍ`.
-/

namespace Foundations.Substitutions.WilsonTick.Density

open MeasureTheory Metric Set Quaternion
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open scoped Real

noncomputable section

set_option autoImplicit false

/-- **Polar decomposition** on `ℍ`. -/
theorem polar (f : ℍ[ℝ] → ℝ) (w : ℝ → ℝ) :
    ∫ y, f (‖y‖⁻¹ • y) * w ‖y‖ = (∫ x, f x ∂σ) * ∫ r in Ioi (0 : ℝ), r ^ 3 * w r := by
  calc ∫ y, f (‖y‖⁻¹ • y) * w ‖y‖
      = ∫ y : ({(0 : ℍ[ℝ])}ᶜ : Set ℍ[ℝ]), f (‖y.1‖⁻¹ • y.1) * w ‖y.1‖
          ∂((volume : Measure ℍ[ℝ]).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun y => f (‖y‖⁻¹ • y) * w ‖y‖), restrict_compl_singleton]
    _ = ∫ p, f p.1 * w p.2 ∂(σ.prod (Measure.volumeIoiPow (Module.finrank ℝ ℍ[ℝ] - 1))) := by
        simpa [σ] using (volume : Measure ℍ[ℝ]).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => f p.1 * w p.2)
    _ = (∫ x, f x ∂σ) * ∫ r, w r ∂(Measure.volumeIoiPow (Module.finrank ℝ ℍ[ℝ] - 1)) :=
        integral_prod_mul (fun x : sphere (0 : ℍ[ℝ]) 1 => f x) (fun r : Ioi (0 : ℝ) => w r)
    _ = _ := by
        congr 1
        have hd : Module.finrank ℝ ℍ[ℝ] - 1 = 3 := by rw [Quaternion.finrank_eq_four]
        rw [hd]
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ 3) • w a,
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The coordinate map `ℝ × ℝ³ → ℍ`. -/
def ψ : ℝ × EuclideanSpace ℝ (Fin 3) ≃ᵐ ℍ[ℝ] :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.trans <|
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).trans
      linearIsometryEquivTuple.symm.toHomeomorph.toMeasurableEquiv

lemma ψ_comp (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (ψ (a, v)).re = a ∧ (ψ (a, v)).imI = v 0 ∧ (ψ (a, v)).imJ = v 1 ∧ (ψ (a, v)).imK = v 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ψ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] <;> rfl

lemma ψ_pres : MeasurePreserving ψ (volume.prod volume) volume := by
  have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 3))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have h3 := PiLp.volume_preserving_toLp (Fin 4)
  have h4 := linearIsometryEquivTuple.symm.measurePreserving
  exact h4.comp (h3.comp (h2.comp h1))

/-- **Coordinates**: integrals over `ℍ` as integrals over `ℝ × ℝ³`. -/
theorem coords (G : ℍ[ℝ] → ℝ) :
    ∫ y, G y = ∫ z : ℝ × EuclideanSpace ℝ (Fin 3), G (ψ z) ∂(volume.prod volume) :=
  (ψ_pres.integral_comp' G).symm

lemma norm_ψ_sq (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖ψ (a, v)‖ ^ 2 = a ^ 2 + ‖v‖ ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := ψ_comp a v
  rw [SU2.norm_sq_eq, h0, h1, h2, h3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]; ring

/-! ### The computation -/

/-- The radial cutoff. -/
def w (r : ℝ) : ℝ := if r < 1 then 1 else 0

/-- The integrand in coordinates `(a, ρ) = (Re y, |Im y|)`. -/
def g (h : ℝ → ℝ) (a ρ : ℝ) : ℝ := h (a / √(a ^ 2 + ρ ^ 2)) * w (√(a ^ 2 + ρ ^ 2))

lemma w_meas : Measurable w := Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma g_meas {h : ℝ → ℝ} (hh : Continuous h) : Measurable fun z : ℝ × ℝ => g h z.1 z.2 := by
  unfold g
  have hs : Measurable fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  exact (hh.measurable.comp (measurable_fst.div hs)).mul (w_meas.comp hs)

lemma arg_le (a ρ : ℝ) : |a / √(a ^ 2 + ρ ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (a ^ 2 + ρ ^ 2)) with h0 | h0
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one h0]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ρ])

lemma w_ne (r : ℝ) (h : w r ≠ 0) : r < 1 := by
  unfold w at h; split_ifs at h with hr
  · exact hr
  · exact absurd rfl h

/-- Bounded with support in a finite-measure set: integrable. -/
lemma integrable_supp {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) (S : Set X) (hS : MeasurableSet S) (hμ : μ S < ⊤) (M : ℝ)
    (hb : ∀ x, |f x| ≤ M) (hsupp : ∀ x, f x ≠ 0 → x ∈ S) : Integrable f μ := by
  have : f = S.indicator f := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      by_contra hne; exact hx (hsupp x hne)
  rw [this, integrable_indicator_iff hS]
  exact IntegrableOn.of_bound hμ hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

variable {h : ℝ → ℝ} (hh : Continuous h)
include hh

lemma h_bound : ∃ M, ∀ a ρ : ℝ, |g h a ρ| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hh.continuousOn
  refine ⟨M, fun a ρ => ?_⟩
  unfold g
  have hw : |w (√(a ^ 2 + ρ ^ 2))| ≤ 1 := by unfold w; split_ifs <;> simp
  have h1 : ‖h (a / √(a ^ 2 + ρ ^ 2))‖ ≤ M := hM _ (abs_le.mp (arg_le a ρ) |>.elim
    fun l r => ⟨l, r⟩)
  rw [abs_mul]
  rw [Real.norm_eq_abs] at h1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
  nlinarith [abs_nonneg (h (a / √(a ^ 2 + ρ ^ 2))), abs_nonneg (w (√(a ^ 2 + ρ ^ 2)))]

omit hh in
lemma g_supp (a ρ : ℝ) (hne : g h a ρ ≠ 0) : |a| ≤ 1 ∧ |ρ| ≤ 1 := by
  have hw : w (√(a ^ 2 + ρ ^ 2)) ≠ 0 := fun h0 => hne (by simp [g, h0])
  have hr := w_ne _ hw
  have h1 : a ^ 2 + ρ ^ 2 < 1 := by
    by_contra hc; push Not at hc
    have := Real.one_le_sqrt.mpr hc; linarith
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg a, sq_nonneg ρ]

omit hh in
lemma re_smul' (c : ℝ) (y : ℍ[ℝ]) : (c • y).re = c * y.re := by simp

omit hh in
/-- Step: `∫_ℍ h(Re y/|y|) w(|y|) = ∫_{ℝ×ℝ³} g(a, |v|)`. -/
lemma step_coords :
    ∫ y : ℍ[ℝ], h ((‖y‖⁻¹ • y).re) * w ‖y‖ =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin 3), g h z.1 ‖z.2‖ ∂(volume.prod volume) := by
  rw [coords]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨a, v⟩ := z
  have hn : ‖ψ (a, v)‖ = √(a ^ 2 + ‖v‖ ^ 2) := by
    rw [← norm_ψ_sq, Real.sqrt_sq (norm_nonneg _)]
  simp only [g, re_smul', (ψ_comp a v).1, hn, inv_mul_eq_div]

/-- Fubini and the radial formula in `ℝ³`. -/
lemma step_radial :
    ∫ z : ℝ × EuclideanSpace ℝ (Fin 3), g h z.1 ‖z.2‖ ∂(volume.prod volume) =
      (3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1)) *
        ∫ a : ℝ, ∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * g h a ρ := by
  obtain ⟨M, hM⟩ := h_bound hh
  have hint : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => g h z.1 ‖z.2‖)
      (volume.prod volume) := by
    refine integrable_supp _ ((g_meas hh).comp (measurable_fst.prodMk measurable_snd.norm))
      (Icc (-1) 1 ×ˢ closedBall 0 1) (measurableSet_Icc.prod measurableSet_closedBall)
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top) M (fun z => hM _ _)
      fun z hz => ?_
    obtain ⟨h1, h2⟩ := g_supp _ _ hz
    exact ⟨abs_le.mp h1 |>.elim fun l r => ⟨l, r⟩, by simpa using h2⟩
  rw [integral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) (g h a)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at this
  dsimp only
  rw [this]; simp [nsmul_eq_mul]; ring

/-- The half-plane integrand. -/
def F (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun ρ => ρ ^ 2 * g h p.1 ρ) p.2

/-- Fubini on the half plane. -/
lemma step_plane :
    ∫ a : ℝ, ∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * g h a ρ = ∫ p : ℝ × ℝ, F h p := by
  obtain ⟨M, hM⟩ := h_bound hh
  have hint : Integrable (F h) (volume.prod volume) := by
    refine integrable_supp _ ?_ (Icc (-1) 1 ×ˢ Icc (-1) 1) (measurableSet_Icc.prod measurableSet_Icc)
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top) M (fun p => ?_) fun p hp => ?_
    · unfold F
      exact (((measurable_snd.pow_const 2).mul (g_meas hh)).indicator
        (measurableSet_Ioi.preimage measurable_snd) : _)
    · unfold F indicator; split_ifs with h0
      · have hρ : |p.2| ≤ 1 ∨ g h p.1 p.2 = 0 := by
          by_cases hg : g h p.1 p.2 = 0
          · exact Or.inr hg
          · exact Or.inl (g_supp _ _ hg).2
        rcases hρ with hρ | hg
        · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have : p.2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ, sq_abs p.2]
          have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
          nlinarith [hM p.1 p.2, abs_nonneg (g h p.1 p.2), sq_nonneg p.2]
        · simp [hg]; exact (abs_nonneg _).trans (hM 0 0)
      · simpa using (abs_nonneg _).trans (hM 0 0)
    · unfold F indicator at hp; split_ifs at hp with h0
      · have hg : g h p.1 p.2 ≠ 0 := fun hz => hp (by simp [hz])
        obtain ⟨h1, h2⟩ := g_supp _ _ hg
        exact ⟨abs_le.mp h1 |>.elim fun l r => ⟨l, r⟩, abs_le.mp h2 |>.elim fun l r => ⟨l, r⟩⟩
      · exact absurd rfl hp
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [F]
  rw [integral_indicator measurableSet_Ioi]

omit hh in
lemma sin_pos_iff {θ : ℝ} (h1 : -π < θ) (h2 : θ < π) : 0 < Real.sin θ ↔ θ ∈ Ioo 0 π := by
  constructor
  · intro hs
    refine ⟨?_, h2⟩
    by_contra hc; push Not at hc
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hc h1.le]
  · rintro ⟨a, b⟩; exact Real.sin_pos_of_pos_of_lt_pi a b

omit hh in
/-- Polar coordinates in the half plane. -/
lemma step_polar :
    ∫ p : ℝ × ℝ, F h p = (∫ r in Ioi (0 : ℝ), r ^ 3 * w r) *
      ∫ θ in Ioo (0 : ℝ) π, Real.sin θ ^ 2 * h (Real.cos θ) := by
  rw [← integral_comp_polarCoord_symm]
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [ht]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g := fun p : ℝ × ℝ => (p.1 ^ 3 * w p.1) *
      (Ioo (0 : ℝ) π).indicator (fun θ => Real.sin θ ^ 2 * h (Real.cos θ)) p.2) ?_]
  · rw [Measure.volume_eq_prod, setIntegral_prod_mul (μ := volume) (ν := volume) (fun r : ℝ => r ^ 3 * w r)
      (fun θ : ℝ => (Ioo (0 : ℝ) π).indicator (fun θ => Real.sin θ ^ 2 * h (Real.cos θ)) θ)
      (Ioi 0) (Ioo (-π) π), setIntegral_indicator measurableSet_Ioo]
    have hset : Ioo (-π) π ∩ Ioo (0 : ℝ) π = Ioo 0 π := by
      ext θ; simp only [mem_inter_iff, mem_Ioo]; constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨a, b⟩; exact ⟨⟨by linarith [Real.pi_pos], b⟩, a, b⟩
    rw [hset]
  · rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    simp only [mem_Ioo] at hθ
    have hsymm : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
    have hnorm : √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
      have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this, Real.sqrt_sq hr.le]
    simp only [hsymm, F, g, smul_eq_mul]
    have hc : r * Real.cos θ / r = Real.cos θ := by field_simp
    by_cases hs : 0 < Real.sin θ
    · have hθ' : θ ∈ Ioo 0 π := (sin_pos_iff hθ.1 hθ.2).mp hs
      rw [indicator_of_mem (show r * Real.sin θ ∈ Ioi (0 : ℝ) from mul_pos hr hs),
        indicator_of_mem hθ']
      simp only [hnorm, hc]
      ring
    · have hθ' : θ ∉ Ioo 0 π := fun hm => hs ((sin_pos_iff hθ.1 hθ.2).mpr hm)
      have : r * Real.sin θ ∉ Ioi (0 : ℝ) := fun hm => hs (pos_of_mul_pos_right hm hr.le)
      rw [indicator_of_notMem this, indicator_of_notMem hθ']; ring

omit hh in
lemma R_val : ∫ r in Ioi (0 : ℝ), r ^ 3 * w r = 1 / 4 := by
  have : ∀ r, r ^ 3 * w r = (Iio (1 : ℝ)).indicator (fun r => r ^ 3) r := fun r => by
    unfold w indicator; by_cases hr : r < 1 <;> simp [hr]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Iio, show Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

/-- Substitution `t = cos θ`. -/
lemma step_subst :
    ∫ θ in Ioo (0 : ℝ) π, Real.sin θ ^ 2 * h (Real.cos θ) = ∫ t in (-1 : ℝ)..1, h t * √(1 - t ^ 2) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have key := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (g := fun t => h t * √(1 - t ^ 2))
    (fun x _ => Real.hasDerivAt_cos x) (Real.continuous_sin.neg.continuousOn) (by fun_prop)
  simp only [Real.cos_zero, Real.cos_pi, Function.comp_def] at key
  rw [intervalIntegral.integral_symm (-1) 1] at key
  have e : ∀ θ ∈ Set.uIcc 0 π, Real.sin θ ^ 2 * h (Real.cos θ) =
      -(h (Real.cos θ) * √(1 - Real.cos θ ^ 2) * -Real.sin θ) := fun θ hθ => by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_neg, key, neg_neg]

/-- **Unnormalized first-coordinate law**. -/
theorem first_coord_raw :
    ∫ x, h (x : ℍ[ℝ]).re ∂σ = (3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1)) *
      ∫ t in (-1 : ℝ)..1, h t * √(1 - t ^ 2) := by
  have hp := polar (fun y => h y.re) w
  rw [step_coords, step_radial hh, step_plane hh, step_polar, R_val, step_subst hh] at hp
  have : (∫ x, h (x : ℍ[ℝ]).re ∂σ) * (1 / 4) =
      (3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1)) *
        ((1 / 4) * ∫ t in (-1 : ℝ)..1, h t * √(1 - t ^ 2)) := hp.symm
  linarith

omit hh in
/-- **First-coordinate law of the sphere measure**:
`∫_{S³} h (Re x) dσ = σ(S³) · (2/π) ∫_{-1}^{1} h(t) √(1 - t²) dt`. -/
theorem first_coord (hh : Continuous h) :
    ∫ x, h (x : ℍ[ℝ]).re ∂σ = (σ univ).toReal * (2 / π) * ∫ t in (-1 : ℝ)..1, h t * √(1 - t ^ 2) := by
  have h1 := first_coord_raw (h := fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, one_mul, integral_sqrt_one_sub_sq, smul_eq_mul, mul_one] at h1
  rw [first_coord_raw hh, show (σ univ).toReal = σ.real univ from rfl, h1]
  have := Real.pi_pos
  field_simp
  try ring

end

end Foundations.Substitutions.WilsonTick.Density
