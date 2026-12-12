import Foundations.Substitutions.WilsonTick.Coupling

/-! The shared-noise coupling of two conditional SU(2) link updates.

Conditional laws: `law κ c = (f_κ σ).map (c · _)`, i.e. a centered draw `y ∼ f_κ σ`
(`f_κ = e^{κ Re y}/Z_κ`) moved to the center `c`; `law_integral` identifies it with the normalized
weight `e^{κ ⟪x, c⟫} dσ / Z_κ` of `OneLink.wilson_link_sphere`.

The coupling `cpl` of `law κ c` and `law κ' c'`:
* matched part: the overlap `min(f_κ, f_κ') σ`, pushed forward by `y ↦ (c y, c' y)` (the same
  radial and angular noise for both updates);
* unmatched part: the product of the residuals `(f_κ - min) σ` and `(f_κ' - min) σ`, moved to their
  centers and renormalized by `(1 - M)⁻¹`, where `M = ∫ min(f_κ, f_κ')`.

* `cpl_fst`, `cpl_snd`: the marginals are `law κ c` and `law κ' c'`.
* `defect_eq`, `defect_le`: `1 - M = ½ ∫ |f_κ' - f_κ| ≤ 8 K log (κ'/κ)` for `1 ≤ κ ≤ κ'`.
* `cpl_cost`: `∫ ‖x - x'‖² dcpl ≤ ‖c - c'‖² M + 4 (1 - M)`; on the matched event the distance is
  exactly the center mismatch `‖c - c'‖`.
* `cpl_cost_log`: `∫ ‖x - x'‖² dcpl ≤ ‖c - c'‖² + 32 K log (κ'/κ)`; for equal strengths
  (`κ = κ'`) this is exactly `‖c - c'‖²`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Quaternion ENNReal
open Foundations.Substitutions.WilsonTick.Bridge (S3 σ_univ_pos)
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (A K A_pos)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {κ κ' : ℝ}

lemma Zc_pos (hκ : 1 ≤ κ) : 0 < Zc κ := by
  rw [Zc_eq]; have := C_pos; have := A_pos hκ; unfold Cs; positivity

lemma fc_cont (κ : ℝ) : Continuous (fc κ) := by
  unfold fc
  exact (Real.continuous_exp.comp (continuous_const.mul
    (Quaternion.continuous_re.comp continuous_subtype_val))).div_const _

lemma fc_nonneg (hκ : 1 ≤ κ) (y : S3) : 0 ≤ fc κ y :=
  div_nonneg (Real.exp_pos _).le (Zc_pos hκ).le

lemma integrable_cont {f : S3 → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fc_int (hκ : 1 ≤ κ) : ∫ y, fc κ y ∂σ = 1 := by
  unfold fc; rw [integral_div]; exact div_self (Zc_pos hκ).ne'

/-- The overlap density. -/
def mn (κ κ' : ℝ) (y : S3) : ℝ := min (fc κ y) (fc κ' y)

lemma mn_cont : Continuous (mn κ κ') := (fc_cont κ).min (fc_cont κ')

/-- The matched mass. -/
def Mm (κ κ' : ℝ) : ℝ := ∫ y, mn κ κ' y ∂σ

lemma min_eq_half (a b : ℝ) : min a b = (a + b - |b - a|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring

/-- **Defect**: `1 - M = ½ ∫ |f_κ' - f_κ|`. -/
theorem defect_eq (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') :
    1 - Mm κ κ' = (1 / 2) * ∫ y, |fc κ' y - fc κ y| ∂σ := by
  unfold Mm mn
  simp_rw [min_eq_half]
  rw [integral_div, integral_sub (f := fun a => fc κ a + fc κ' a) (g := fun a => |fc κ' a - fc κ a|)
    ((integrable_cont (fc_cont κ)).add (integrable_cont (fc_cont κ')))
    (integrable_cont ((fc_cont κ').sub (fc_cont κ)).abs),
    integral_add (f := fun a => fc κ a) (g := fun a => fc κ' a) (integrable_cont (fc_cont κ))
    (integrable_cont (fc_cont κ')), fc_int hκ, fc_int hκ']
  ring

/-- **Defect bound**: `1 - M ≤ 8 K log (κ'/κ)`. -/
theorem defect_le (hκ : 1 ≤ κ) (hκκ : κ ≤ κ') : 1 - Mm κ κ' ≤ 8 * K * Real.log (κ' / κ) := by
  have hκ' := hκ.trans hκκ
  rw [defect_eq hκ hκ', sphere_l1 hκ hκ']
  have := rad_tv hκ hκκ
  linarith

lemma Mm_le (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') : Mm κ κ' ≤ 1 := by
  rw [← fc_int hκ]
  exact integral_mono (integrable_cont mn_cont) (integrable_cont (fc_cont κ)) fun y => min_le_left _ _

lemma Mm_nonneg (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') : 0 ≤ Mm κ κ' :=
  integral_nonneg fun y => le_min (fc_nonneg hκ y) (fc_nonneg hκ' y)

/-! ### The laws and the coupling -/

/-- Density measure from a real density. -/
def dens (f : S3 → ℝ) : Measure S3 := σ.withDensity fun y => ENNReal.ofReal (f y)

/-- The conditional link law with strength `κ` and center `c`. -/
def law (κ : ℝ) (c : ℍ[ℝ]) (hc : ‖c‖ = 1) : Measure S3 := (dens (fc κ)).map (lmul c hc)

lemma dens_univ {f : S3 → ℝ} (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) :
    dens f Set.univ = ENNReal.ofReal (∫ y, f y ∂σ) := by
  unfold dens
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal (integrable_cont hf) (Filter.Eventually.of_forall h0)]

lemma dens_finite {f : S3 → ℝ} (hf : Continuous f) : IsFiniteMeasure (dens f) :=
  isFiniteMeasure_withDensity_ofReal (integrable_cont hf).2

lemma lmul_meas (c : ℍ[ℝ]) (hc : ‖c‖ = 1) : Measurable (lmul c hc) := (lmul_emb c hc).measurable

/-- **Law identification**: `∫ F d(law κ c) = Z_κ⁻¹ ∫ F(x) e^{κ⟪x,c⟫} dσ`. -/
theorem law_integral (hκ : 1 ≤ κ) (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (F : ℍ[ℝ] → ℝ) :
    ∫ x, F x ∂law κ c hc = (Zc κ)⁻¹ * ∫ x, F x * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
  unfold law dens
  have hdm : Measurable fun y : S3 => ENNReal.ofReal (fc κ y) :=
    ENNReal.measurable_ofReal.comp (fc_cont κ).measurable
  rw [(lmul_emb c hc).integral_map,
    integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← translate_law c hc κ F, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (fc_nonneg hκ y), smul_eq_mul]
  have hl : ((lmul c hc y : S3) : ℍ[ℝ]) = c * y := rfl
  rw [hl]
  unfold fc; ring

/-- The pair map of the matched part. -/
def pair (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (y : S3) : S3 × S3 :=
  (lmul c hc y, lmul c' hc' y)

lemma pair_meas (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) : Measurable (pair c c' hc hc') :=
  (lmul_meas c hc).prodMk (lmul_meas c' hc')

/-- **The shared-noise coupling**. -/
def cpl (κ κ' : ℝ) (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) : Measure (S3 × S3) :=
  (dens (mn κ κ')).map (pair c c' hc hc') +
    ENNReal.ofReal (1 - Mm κ κ')⁻¹ •
      ((dens fun y => fc κ y - mn κ κ' y).map (lmul c hc)).prod
        ((dens fun y => fc κ' y - mn κ κ' y).map (lmul c' hc'))

lemma res_nonneg (y : S3) : 0 ≤ fc κ y - mn κ κ' y := by unfold mn; linarith [min_le_left (fc κ y) (fc κ' y)]
lemma res_nonneg' (y : S3) : 0 ≤ fc κ' y - mn κ κ' y := by unfold mn; linarith [min_le_right (fc κ y) (fc κ' y)]

lemma res_mass (hκ : 1 ≤ κ) : ∫ y, (fc κ y - mn κ κ' y) ∂σ = 1 - Mm κ κ' := by
  rw [integral_sub (integrable_cont (fc_cont κ)) (integrable_cont mn_cont), fc_int hκ]; rfl

lemma res_mass' (hκ' : 1 ≤ κ') : ∫ y, (fc κ' y - mn κ κ' y) ∂σ = 1 - Mm κ κ' := by
  rw [integral_sub (integrable_cont (fc_cont κ')) (integrable_cont mn_cont), fc_int hκ']; rfl

lemma dens_split {f g : S3 → ℝ} (_hf : Continuous f) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hfg : ∀ y, g y ≤ f y) : dens f = dens g + dens (fun y => f y - g y) := by
  unfold dens
  have hm : Measurable fun y => ENNReal.ofReal (g y) := ENNReal.measurable_ofReal.comp hg.measurable
  rw [← withDensity_add_left hm]
  congr 1; funext y
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (hg0 y) (by linarith [hfg y])]; congr 1; ring

/-- The renormalization: `(1 - M)⁻¹ (1 - M) • ν = ν` whenever `ν` has mass `1 - M`. -/
lemma renorm {X : Type*} [MeasurableSpace X] (m : ℝ) (hm : 0 ≤ m) (ν : Measure X)
    (hν : ν Set.univ = ENNReal.ofReal m) :
    (ENNReal.ofReal m⁻¹ * ENNReal.ofReal m) • ν = ν := by
  rcases eq_or_lt_of_le hm with h0 | hpos
  · have : ν = 0 := by rw [← Measure.measure_univ_eq_zero, hν, ← h0, ENNReal.ofReal_zero]
    rw [this, smul_zero]
  · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]

/-- **First marginal**. -/
theorem cpl_fst (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    (cpl κ κ' c c' hc hc').map Prod.fst = law κ c hc := by
  have := dens_finite (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont)
  have := dens_finite (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont)
  have hM := Mm_le hκ hκ'
  unfold cpl law
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_fst_prod,
    Measure.map_map measurable_fst (pair_meas c c' hc hc'),
    Measure.map_apply (lmul_meas c' hc') MeasurableSet.univ, Set.preimage_univ,
    dens_univ (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont) res_nonneg', res_mass' hκ', smul_smul,
    renorm _ (by linarith) _ ?_]
  · rw [dens_split (fc_cont κ) mn_cont (fun y => le_min (fc_nonneg hκ y) (fc_nonneg hκ' y))
      (fun y => min_le_left _ _), Measure.map_add _ _ (lmul_meas c hc)]
    rfl
  · rw [Measure.map_apply (lmul_meas c hc) MeasurableSet.univ, Set.preimage_univ,
      dens_univ (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont) res_nonneg, res_mass hκ]

/-- **Second marginal**. -/
theorem cpl_snd (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    (cpl κ κ' c c' hc hc').map Prod.snd = law κ' c' hc' := by
  have := dens_finite (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont)
  have := dens_finite (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont)
  have hM := Mm_le hκ hκ'
  unfold cpl law
  rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_snd_prod,
    Measure.map_map measurable_snd (pair_meas c c' hc hc'),
    Measure.map_apply (lmul_meas c hc) MeasurableSet.univ, Set.preimage_univ,
    dens_univ (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont) res_nonneg, res_mass hκ, smul_smul,
    renorm _ (by linarith) _ ?_]
  · rw [dens_split (fc_cont κ') mn_cont (fun y => le_min (fc_nonneg hκ y) (fc_nonneg hκ' y))
      (fun y => min_le_right _ _), Measure.map_add _ _ (lmul_meas c' hc')]
    rfl
  · rw [Measure.map_apply (lmul_meas c' hc') MeasurableSet.univ, Set.preimage_univ,
      dens_univ (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont) res_nonneg', res_mass' hκ']

lemma unit_dist (x x' : S3) : ‖(x : ℍ[ℝ]) - x'‖ ^ 2 ≤ 4 := by
  have hx : ‖(x : ℍ[ℝ])‖ = 1 := by simpa using x.2
  have hx' : ‖(x' : ℍ[ℝ])‖ = 1 := by simpa using x'.2
  have h := norm_sub_le (x : ℍ[ℝ]) x'
  rw [hx, hx'] at h
  nlinarith [norm_nonneg ((x : ℍ[ℝ]) - x')]

/-- **Coupling cost**: `E ‖x - x'‖² ≤ ‖c - c'‖² M + 4 (1 - M)`. -/
theorem cpl_cost (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂cpl κ κ' c c' hc hc' ≤
      ENNReal.ofReal (‖c - c'‖ ^ 2 * Mm κ κ' + 4 * (1 - Mm κ κ')) := by
  have := dens_finite (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont)
  have := dens_finite (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont)
  have hM := Mm_le hκ hκ'
  have hM0 := Mm_nonneg hκ hκ'
  have hmeas : Measurable fun q : S3 × S3 => ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := by
    apply ENNReal.measurable_ofReal.comp
    exact (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2).measurable
  unfold cpl
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_map hmeas (pair_meas c c' hc hc')]
  -- matched part: exactly the center mismatch
  have h1 : ∫⁻ y, ENNReal.ofReal (‖((pair c c' hc hc' y).1 : ℍ[ℝ]) - (pair c c' hc hc' y).2‖ ^ 2)
      ∂dens (mn κ κ') = ENNReal.ofReal (‖c - c'‖ ^ 2) * ENNReal.ofReal (Mm κ κ') := by
    have : ∀ y, ‖((pair c c' hc hc' y).1 : ℍ[ℝ]) - (pair c c' hc hc' y).2‖ = ‖c - c'‖ :=
      fun y => shared_dist c c' y
    simp_rw [this]
    rw [lintegral_const, dens_univ mn_cont (fun y => le_min (fc_nonneg hκ y) (fc_nonneg hκ' y))]
    rfl
  -- unmatched part: at most `4 (1 - M)²`
  have h2 : ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2)
      ∂(((dens fun y => fc κ y - mn κ κ' y).map (lmul c hc)).prod
        ((dens fun y => fc κ' y - mn κ κ' y).map (lmul c' hc'))) ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (1 - Mm κ κ') * ENNReal.ofReal (1 - Mm κ κ')) := by
    calc _ ≤ ∫⁻ _, ENNReal.ofReal 4 ∂(((dens fun y => fc κ y - mn κ κ' y).map (lmul c hc)).prod
          ((dens fun y => fc κ' y - mn κ κ' y).map (lmul c' hc'))) :=
          lintegral_mono fun q => ENNReal.ofReal_le_ofReal (unit_dist q.1 q.2)
      _ = _ := by
          rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod,
            Measure.map_apply (lmul_meas c hc) MeasurableSet.univ,
            Measure.map_apply (lmul_meas c' hc') MeasurableSet.univ, Set.preimage_univ,
            Set.preimage_univ, dens_univ (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont) res_nonneg,
            dens_univ (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont) res_nonneg', res_mass hκ, res_mass' hκ']
  rw [h1]
  have hres : ENNReal.ofReal (1 - Mm κ κ')⁻¹ *
      (ENNReal.ofReal 4 * (ENNReal.ofReal (1 - Mm κ κ') * ENNReal.ofReal (1 - Mm κ κ'))) ≤
      ENNReal.ofReal (4 * (1 - Mm κ κ')) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hM) with h0 | hpos
    · rw [← h0]; simp
    · rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  calc ENNReal.ofReal (‖c - c'‖ ^ 2) * ENNReal.ofReal (Mm κ κ') +
        ENNReal.ofReal (1 - Mm κ κ')⁻¹ * ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2)
          ∂(((dens fun y => fc κ y - mn κ κ' y).map (lmul c hc)).prod
            ((dens fun y => fc κ' y - mn κ κ' y).map (lmul c' hc')))
      ≤ ENNReal.ofReal (‖c - c'‖ ^ 2) * ENNReal.ofReal (Mm κ κ') +
          ENNReal.ofReal (4 * (1 - Mm κ κ')) := by
        gcongr
        exact (mul_le_mul' le_rfl h2).trans hres
    _ = ENNReal.ofReal (‖c - c'‖ ^ 2 * Mm κ κ' + 4 * (1 - Mm κ κ')) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by linarith)]

/-- **Coupling cost with the radial comparison**: `E ‖x - x'‖² ≤ ‖c - c'‖² + 32 K log (κ'/κ)`. -/
theorem cpl_cost_log (hκ : 1 ≤ κ) (hκκ : κ ≤ κ') (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂cpl κ κ' c c' hc hc' ≤
      ENNReal.ofReal (‖c - c'‖ ^ 2 + 32 * K * Real.log (κ' / κ)) := by
  have hκ' := hκ.trans hκκ
  refine (cpl_cost hκ hκ' c c' hc hc').trans (ENNReal.ofReal_le_ofReal ?_)
  have hM := Mm_le hκ hκ'
  have hM0 := Mm_nonneg hκ hκ'
  have hd := defect_le hκ hκκ
  nlinarith [sq_nonneg ‖c - c'‖]

/-- **Equal strengths**: the shared draw leaves exactly the center mismatch. -/
theorem cpl_cost_equal (hκ : 1 ≤ κ) (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂cpl κ κ c c' hc hc' ≤
      ENNReal.ofReal (‖c - c'‖ ^ 2) := by
  have := cpl_cost_log hκ le_rfl c c' hc hc'
  rwa [div_self (by linarith : κ ≠ 0), Real.log_one, mul_zero, add_zero] at this

end

end Foundations.Substitutions.WilsonTick.Orient
