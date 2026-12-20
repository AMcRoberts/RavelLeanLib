import Foundations.Substitutions.WilsonTick.RavelHaarBall
import Foundations.Substitutions.WilsonTick.RavelTemporalFrame
import Foundations.Substitutions.WilsonTick.RavelSpectralCount
import Foundations.Substitutions.WilsonTick.RavelEnergyLower

/-!
# The weak-coupling scale of a Wilson plaquette

Unitarity expresses the Wilson energy as the square of the matrix deviation
from the identity. The exponential chart and its Haar volume then give the
dimension-dependent scale for a single plaquette.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Module Set Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {g : GaugeGroup}

/-- Wilson energy of a group-valued plaquette. -/
def holonomyEnergy (u : g.image) : ℝ :=
  1 - (gm g u).trace.re / ((g.n + 1 : ℕ) : ℝ)

theorem holonomyEnergy_row (u : g.image) (i : Fin (g.n + 1)) :
    ∑ j : Fin (g.n + 1), ‖(gm g u - 1) i j‖ ^ 2 = 2 * (1 - (gm g u i i).re) := by
  let A := gm g u
  have hA : A * star A = 1 := Unitary.mul_star_self_of_mem u.1.2
  have hr := congrArg (fun B : MatC g.n => (B i i).re) hA
  have hrs : ∑ j : Fin (g.n + 1), ‖A i j‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hr
  have e (j : Fin (g.n + 1)) : ‖(A - 1) i j‖ ^ 2 =
      ‖A i j‖ ^ 2 + if j = i then 1 - 2 * (A i i).re else 0 := by
    by_cases hj : j = i
    · subst j
      rw [Matrix.sub_apply, Matrix.one_apply_eq, if_pos rfl,
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    · simp [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hj), hj]
  change ∑ j, ‖(A - 1) i j‖ ^ 2 = _
  simp_rw [e]
  rw [Finset.sum_add_distrib, hrs, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, A]
  ring

/-- Exact squared deviation of a unitary holonomy. -/
theorem holonomyEnergy_sq (u : g.image) :
    ∑ i : Fin (g.n + 1), ∑ j : Fin (g.n + 1), ‖(gm g u - 1) i j‖ ^ 2 =
      2 * ((g.n + 1 : ℕ) : ℝ) * holonomyEnergy u := by
  simp_rw [holonomyEnergy_row]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Complex.re_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    holonomyEnergy, Matrix.trace, Matrix.diag_apply]
  field_simp

private theorem holonomyEnergy_nonneg (u : g.image) : 0 ≤ holonomyEnergy u := by
  have he := holonomyEnergy_sq u
  have hn : 0 ≤ ∑ i : Fin (g.n + 1), ∑ j : Fin (g.n + 1), ‖(gm g u - 1) i j‖ ^ 2 := by
    positivity
  rw [he] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

private theorem norm_le_of_rows {A : MatC g.n} {r : ℝ} (hr : 0 ≤ r)
    (hrows : ∀ i, ∑ j, ‖A i j‖ ≤ r) : ‖A‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  have e (i : Fin (g.n + 1)) :
      (∑ j, ‖A i j‖₊) ≤ r.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum, Real.coe_toNNReal _ hr]
    exact hrows i
  have he : (Finset.univ.sup fun i : Fin (g.n + 1) => ∑ j, ‖A i j‖₊) ≤ r.toNNReal :=
    Finset.sup_le fun i _ => e i
  exact (NNReal.coe_le_coe.mpr he).trans_eq (Real.coe_toNNReal r hr)

private theorem entry_le_opNorm (A : MatC g.n) (i j : Fin (g.n + 1)) :
    ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : (∑ k, ‖A i k‖₊) ≤ Finset.univ.sup (fun i : Fin (g.n + 1) => ∑ k, ‖A i k‖₊) :=
    Finset.le_sup (f := fun k => ∑ j, ‖A k j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- A lower energy bound in the norm used by the logarithm chart. -/
theorem opNorm_sq_le_holonomyEnergy (u : g.image) :
    ‖gm g u - 1‖ ^ 2 ≤ 2 * (((g.n + 1 : ℕ) : ℝ) ^ 2) * holonomyEnergy u := by
  let A := gm g u - 1
  let m : ℝ := (g.n + 1 : ℕ)
  let c := 2 * m ^ 2 * holonomyEnergy u
  have hc : 0 ≤ c := by dsimp [c]; positivity [holonomyEnergy_nonneg u]
  have hr (i : Fin (g.n + 1)) : ∑ j, ‖A i j‖ ≤ Real.sqrt c := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖A i j‖)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hrow : ∑ j, ‖A i j‖ ^ 2 ≤ ∑ k, ∑ j, ‖A k j‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ∑ j, ‖A k j‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
    have htotal : ∑ k, ∑ j, ‖A k j‖ ^ 2 = 2 * m * holonomyEnergy u := holonomyEnergy_sq u
    rw [htotal] at hrow
    have e : (∑ j, ‖A i j‖) ^ 2 ≤ c := by
      calc
        _ ≤ m * ∑ j, ‖A i j‖ ^ 2 := by exact_mod_cast h
        _ ≤ m * (2 * m * holonomyEnergy u) := by gcongr
        _ = c := by dsimp [c]; ring
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg c)).mp (by rwa [Real.sq_sqrt hc])
  have h := pow_le_pow_left₀ (norm_nonneg A) (norm_le_of_rows (Real.sqrt_nonneg c) hr) 2
  rwa [Real.sq_sqrt hc] at h

/-- The reverse quadratic energy bound uses the same group norm. -/
theorem holonomyEnergy_le_opNorm_sq (u : g.image) :
    holonomyEnergy u ≤ (((g.n + 1 : ℕ) : ℝ) / 2) * ‖gm g u - 1‖ ^ 2 := by
  let A := gm g u - 1
  let m : ℝ := (g.n + 1 : ℕ)
  have hm : 0 < m := by dsimp [m]; positivity
  have h := holonomyEnergy_sq u
  change (∑ i, ∑ j, ‖A i j‖ ^ 2) = 2 * m * holonomyEnergy u at h
  have hle : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ m ^ 2 * ‖A‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin (g.n + 1), ∑ _j : Fin (g.n + 1), ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (entry_le_opNorm A i j) 2
      _ = _ := by simp [m, nsmul_eq_mul]; ring
  have hd := (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * m)).mp
    (show (2 * m) * holonomyEnergy u ≤ (2 * m) * (m / 2 * ‖A‖ ^ 2) by
      rw [← h, show 2 * m * (m / 2 * ‖A‖ ^ 2) = m ^ 2 * ‖A‖ ^ 2 by ring]
      exact hle)
  exact hd

/-- Exponential coordinates give quadratic energy sublevels with Haar
volume of order `r ^ dim g` at energy `r²`. -/
theorem haar_holonomy_sublevel (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    ∃ c > 0, ∃ C > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      c * r ^ finrank ℝ g.lieAlgebra ≤ (haar {u | holonomyEnergy u ≤ r ^ 2}).toReal ∧
        (haar {u | holonomyEnergy u ≤ r ^ 2}).toReal ≤ C * r ^ finrank ℝ g.lieAlgebra := by
  obtain ⟨δ, hδ, hbl⟩ := exp_bilipschitz g.n
  obtain ⟨chart, hchart, hlog⟩ := group_near_one_small g (half_pos hδ)
  obtain ⟨η, hη, hηchart⟩ := Metric.mem_nhds_iff.mp hchart
  obtain ⟨c, hc, p, hp, hlo⟩ := haar_expBall_ge g haar
  obtain ⟨C, hC, q, hq, hhi⟩ := haar_expBall_le g haar
  let m : ℝ := (g.n + 1 : ℕ)
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hm0 : 0 < m := by linarith
  let a := (2 * m)⁻¹
  let b := 4 * m
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; exact inv_le_one_of_one_le₀ (by linarith)
  have hb : 0 < b := by dsimp [b]; positivity
  let d := finrank ℝ g.lieAlgebra
  let r₀ := min (min p (δ / 2)) (min (q / b) (η / b))
  have hr₀ : 0 < r₀ := lt_min (lt_min hp (half_pos hδ)) (lt_min (div_pos hq hb) (div_pos hη hb))
  refine ⟨c * a ^ d, by positivity, C * b ^ d, by positivity, r₀, hr₀, ?_⟩
  intro r hr hl
  have hal : a * r ≤ r := by nlinarith
  have harδ : a * r < δ := hal.trans_lt
    (hl.trans (min_le_left _ _ |>.trans (min_le_right _ _)) |>.trans_lt (half_lt_self hδ))
  have hbrq : b * r ≤ q := by
    have h := hl.trans (min_le_right _ _ |>.trans (min_le_left _ _))
    exact (le_div_iff₀' hb).mp h
  have hbrη : b * r ≤ η := by
    have h := hl.trans (min_le_right _ _ |>.trans (min_le_right _ _))
    exact (le_div_iff₀' hb).mp h
  have hsub : expBall g (a * r) ⊆ {u | holonomyEnergy u ≤ r ^ 2} := by
    rintro u ⟨X, _, hX, he⟩
    have hdev := (hbl X 0 (hX.trans_lt harδ) (by simpa using hδ)).2
    rw [NormedSpace.exp_zero, sub_zero, he] at hdev
    have hle : ‖gm g u - 1‖ ≤ r / m := by
      have h := hdev.trans (mul_le_mul_of_nonneg_left hX (by norm_num))
      dsimp only [a] at h
      exact h.trans (by field_simp; linarith)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hEE := (holonomyEnergy_le_opNorm_sq u).trans (mul_le_mul_of_nonneg_left hh (by positivity))
    exact hEE.trans (by
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg _
      field_simp
      nlinarith)
  have hsup : {u | holonomyEnergy u ≤ r ^ 2} ⊆ expBall g (b * r) := by
    intro u hu
    have hdev := (opNorm_sq_le_holonomyEnergy u).trans (mul_le_mul_of_nonneg_left hu (by positivity))
    have hdev' : ‖gm g u - 1‖ ≤ 2 * m * r := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      exact hdev.trans (by
        have hh : 0 ≤ m ^ 2 * r ^ 2 := by positivity
        nlinarith)
    have huet : gm g u ∈ Metric.ball 1 η := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [b] at hbrη
      nlinarith [mul_pos hm0 hr]
    obtain ⟨X, hX, hn, hXu⟩ := hlog (gm g u) ⟨u, rfl⟩ (hηchart huet)
    have hsmall := (hbl X 0 (hn.trans (half_lt_self hδ)) (by simpa using hδ)).1
    rw [NormedSpace.exp_zero, sub_zero, hXu] at hsmall
    exact ⟨X, hX, by dsimp [b]; linarith, hXu⟩
  constructor
  · have hk := hlo (a * r) (mul_pos ha hr)
      (hal.trans (hl.trans (min_le_left _ _ |>.trans (min_le_left _ _))))
    rw [mul_pow, ← mul_assoc] at hk
    exact hk.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  · have hk := hhi (b * r) (mul_pos hb hr) hbrq
    rw [mul_pow, ← mul_assoc] at hk
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsup)).trans hk

private theorem holonomyEnergy_continuous : Continuous (holonomyEnergy (g := g)) := by
  have h : Continuous (gm g) := continuous_subtype_val.comp continuous_subtype_val
  exact continuous_const.sub ((Complex.continuous_re.comp h.matrix_trace).div_const _)

/-- The full single-plaquette integral is bounded by the dimension-specified
power. The upper tail is integrated against the exponential directly. -/
theorem zSingle_power_upper (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    ∃ C > 0, ∀ β : ℝ, 0 < β →
      zSingle g β haar ≤ ENNReal.ofReal (C * β ^ (-((finrank ℝ g.lieAlgebra : ℝ) / 2))) := by
  obtain ⟨_, _, C, hC, r₀, hr₀, bound⟩ := haar_holonomy_sublevel haar
  let d := finrank ℝ g.lieAlgebra
  let p := (d : ℝ) / 2
  let C' := max C (r₀ ^ d)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  have globally (r : ℝ) (hr : 0 < r) :
      haar {u | holonomyEnergy u ≤ r ^ 2} ≤ ENNReal.ofReal (C' * r ^ d) := by
    have hfin := measure_ne_top haar {u | holonomyEnergy u ≤ r ^ 2}
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hl : r ≤ r₀
    · exact (bound r hr hl).2.trans (by gcongr; exact le_max_left _ _)
    · have hμ : (haar {u | holonomyEnergy u ≤ r ^ 2}).toReal ≤ 1 := by
        have h := measure_mono (μ := haar) (Set.subset_univ {u | holonomyEnergy u ≤ r ^ 2})
        rw [measure_univ] at h
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
      refine hμ.trans ?_
      calc
        1 = (r₀ ^ d)⁻¹ * r₀ ^ d := (inv_mul_cancel₀ (pow_pos hr₀ _).ne').symm
        _ ≤ C' * r ^ d := mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hr₀.le (le_of_not_ge hl) _)
          (by positivity) hC'.le
  let Q := Real.Gamma (p + 1)
  have hp1 : 0 < p + 1 := by linarith
  have hQ : 0 < Q := Real.Gamma_pos_of_pos hp1
  refine ⟨C' * Q, mul_pos hC' hQ, fun β hβ => ?_⟩
  let F : g.image → ℝ → ℝ≥0∞ :=
    fun u t => if β * holonomyEnergy u < t then ENNReal.ofReal (Real.exp (-t)) else 0
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt (holonomyEnergy_continuous.measurable.comp measurable_fst |>.const_mul β)
      measurable_snd) (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_snd.neg).measurable)
      measurable_const
  have hpt (u : g.image) : ENNReal.ofReal (Real.exp (-β * holonomyEnergy u)) = ∫⁻ t, F u t := by
    rw [show -β * holonomyEnergy u = -1 * (β * holonomyEnergy u) by ring,
      exp_tail zero_lt_one, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    funext t
    simp [F, indicator, one_mul]
  have hslice (t : ℝ) : ∫⁻ u, F u t ∂haar =
      ENNReal.ofReal (Real.exp (-t)) * haar {u | β * holonomyEnergy u < t} := by
    have hs : MeasurableSet {u : g.image | β * holonomyEnergy u < t} :=
      measurableSet_lt (holonomyEnergy_continuous.measurable.const_mul β) measurable_const
    change ∫⁻ u, ({u | β * holonomyEnergy u < t} : Set g.image).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-t))) u ∂haar = _
    exact lintegral_indicator_const hs _
  let k := C' * β ^ (-p)
  have hk : 0 < k := by dsimp [k]; positivity
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ p * Real.exp (-t))) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_rpow_const hp).mul (Real.continuous_exp.comp continuous_neg)).measurable)
  have hint : IntegrableOn (fun t : ℝ => t ^ p * Real.exp (-t)) (Ioi 0) := by
    simpa only [add_sub_cancel_right, mul_comm] using Real.GammaIntegral_convergent hp1
  have hgamma :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ p * Real.exp (-t))) = ENNReal.ofReal Q := by
    have hpos : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t ^ p * Real.exp (-t) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t h => mul_nonneg
        (Real.rpow_nonneg (le_of_lt h) _) (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hpos]
    change ENNReal.ofReal _ = ENNReal.ofReal (Real.Gamma (p + 1))
    rw [Real.Gamma_eq_integral hp1]
    congr 1
    simp only [add_sub_cancel_right, mul_comm]
  change (∫⁻ u, ENNReal.ofReal (Real.exp (-β * holonomyEnergy u)) ∂haar) ≤ _
  simp_rw [hpt]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp_rw [hslice]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal k * ENNReal.ofReal (t ^ p * Real.exp (-t)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_mono
      intro t
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
        let r := Real.sqrt (t / β)
        have hr : 0 < r := Real.sqrt_pos.2 (div_pos ht hβ)
        have hrs : r ^ 2 = t / β := Real.sq_sqrt (div_nonneg ht.le hβ.le)
        have hb : {u : g.image | β * holonomyEnergy u < t} ⊆ {u | holonomyEnergy u ≤ r ^ 2} := by
          intro u hu
          rw [mem_ofPred_eq, hrs]
          exact (le_div_iff₀' hβ).2 hu.le
        have eq : C' * r ^ d = k * t ^ p := by
          have e : r ^ d = (t / β) ^ p := by
            rw [← Real.rpow_natCast]
            dsimp [r, p, d]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            congr 1
            ring
          rw [e, Real.div_rpow ht.le hβ.le, div_eq_mul_inv]
          dsimp [k]
          rw [Real.rpow_neg hβ.le]
          ring
        have hH := ((measure_mono (μ := haar) hb).trans (globally r hr))
        rw [eq] at hH
        calc
          _ ≤ ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (k * t ^ p) :=
            mul_le_mul' le_rfl hH
          _ = ENNReal.ofReal k * ENNReal.ofReal (t ^ p * Real.exp (-t)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hk.le]
            congr 1
            ring
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
        have hempty : {u : g.image | β * holonomyEnergy u < t} = ∅ := by
          ext u
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact not_lt_of_ge ((not_lt.mp ht).trans (mul_nonneg hβ.le (holonomyEnergy_nonneg u)))
        change ENNReal.ofReal (Real.exp (-t)) * haar {u | β * holonomyEnergy u < t} ≤ 0
        rw [hempty, measure_empty, mul_zero]
    _ = ENNReal.ofReal k * ENNReal.ofReal Q := by rw [lintegral_const_mul _ hmeas, hgamma]
    _ = _ := by rw [← ENNReal.ofReal_mul hk.le]; dsimp [k]; congr 1; ring


private theorem gm_norm_le_dimension (u : g.image) :
    ‖gm g u‖ ≤ ((g.n + 1 : ℕ) : ℝ) :=
  norm_le_of_rows (by positivity) fun i => calc
    _ ≤ ∑ _j : Fin (g.n + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ =>
      entry_norm_bound_of_unitary u.1.2 i j
    _ = _ := by simp

set_option maxHeartbeats 1500000 in
private theorem holonomyEnergy_inv (u : g.image) : holonomyEnergy u⁻¹ = holonomyEnergy u := by
  unfold holonomyEnergy
  change 1 - (Matrix.conjTranspose (gm g u)).trace.re / _ = _
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem norm_product_sub_one {R : Type*} [NormedRing R] (A B : R) :
    ‖A * B - 1‖ ≤ ‖A‖ * ‖B - 1‖ + ‖A - 1‖ := by
  rw [show A * B - 1 = A * (B - 1) + (A - 1) by
    rw [mul_sub, mul_one, sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le A (B - 1)) le_rfl)

private theorem dev_mul_opNorm (u v : g.image) :
    ‖gm g (u * v) - 1‖ ≤ ((g.n + 1 : ℕ) : ℝ) * ‖gm g v - 1‖ + ‖gm g u - 1‖ := by
  let A : MatC g.n := gm g u
  let B : MatC g.n := gm g v
  change ‖A * B - 1‖ ≤ ((g.n + 1 : ℕ) : ℝ) * ‖B - 1‖ + ‖A - 1‖
  have h := norm_product_sub_one A B
  have hu : ‖A‖ ≤ ((g.n + 1 : ℕ) : ℝ) := gm_norm_le_dimension u
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg (B - 1))) le_rfl)

/-- A small-energy condition on the exact free links controls the Wilson
action after the temporal frame is fixed. -/
theorem wilsonEnergy_le_of_link_energy {l : ℕ+} {r : ℝ} (hr : 0 ≤ r)
    (U : Configuration g l) (hU : ∀ e, holonomyEnergy (U e) ≤ r ^ 2) :
    wilsonEnergy U ≤ 192 * (((g.n + 1 : ℕ) : ℝ) ^ 9) * (l.val : ℝ) ^ 4 * r ^ 2 := by
  let m : ℝ := (g.n + 1 : ℕ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hm0 : 0 ≤ m := by linarith
  let k := 2 * m * r
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have dev (u : g.image) (hu : holonomyEnergy u ≤ r ^ 2) : ‖gm g u - 1‖ ≤ k := by
    refine (sq_le_sq₀ (norm_nonneg _) hk).mp ?_
    calc
      _ ≤ 2 * m ^ 2 * r ^ 2 := (opNorm_sq_le_holonomyEnergy u).trans
        (mul_le_mul_of_nonneg_left hu (by positivity))
      _ ≤ k ^ 2 := by dsimp [k]; nlinarith [sq_nonneg (m * r)]
  have hface (x : Site l) (d : Directions) : plaqEnergy x d U ≤ 32 * m ^ 9 * r ^ 2 := by
    let i := d.val.1
    let j := d.val.2
    let a := U (x, i)
    let b := U (x + Pi.single i 1, j)
    let c := (U (x + Pi.single j 1, i))⁻¹
    let e := (U (x, j))⁻¹
    have h1 : ‖gm g a - 1‖ ≤ k := dev a (hU _)
    have h2 : ‖gm g b - 1‖ ≤ k := dev b (hU _)
    have h3 : ‖gm g c - 1‖ ≤ k := dev c (by dsimp [c]; rw [holonomyEnergy_inv]; apply hU)
    have h4 : ‖gm g e - 1‖ ≤ k := dev e (by dsimp [e]; rw [holonomyEnergy_inv]; apply hU)
    have hd : ‖gm g (a * (b * (c * e))) - 1‖ ≤ 4 * m ^ 3 * k := by
      have hp := (dev_mul_opNorm c e).trans
        (add_le_add (mul_le_mul_of_nonneg_left h4 hm0) h3)
      have hq := (dev_mul_opNorm b (c * e)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hp hm0) h2)
      have ht := (dev_mul_opNorm a (b * (c * e))).trans
        (add_le_add (mul_le_mul_of_nonneg_left hq hm0) h1)
      refine ht.trans ?_
      have hm13 : m ≤ m ^ 3 := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ _ := pow_le_pow_right₀ hm1 (by norm_num)
      have hm23 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ hm1 (by norm_num)
      have hm03 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
      nlinarith [mul_le_mul_of_nonneg_right hm13 hk, mul_le_mul_of_nonneg_right hm23 hk,
        mul_le_mul_of_nonneg_right hm03 hk]
    have heq : plaquette U x i j = a * (b * (c * e)) := by simp only [plaquette, a, b, c, e]
    change holonomyEnergy (plaquette U x i j) ≤ _
    rw [heq]
    refine (holonomyEnergy_le_opNorm_sq _).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
        (by positivity)).trans_eq ?_)
    dsimp [k]
    ring
  unfold wilsonEnergy
  calc
    _ ≤ ∑ _p : Site l × Directions, 32 * m ^ 9 * r ^ 2 :=
      Finset.sum_le_sum fun p _ => hface p.1 p.2
    _ = _ := by
      have hc : Fintype.card (Site l × Directions) = l.val ^ 4 * 6 := by
        rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 from rfl]
        rfl
      simp [hc, m, nsmul_eq_mul]
      ring

/-- Matching powers on the two exact temporal-frame position sets.
The power (3l^4) is common to both estimates, with the seam counts
visible on each side. Constants are uniform in the coupling and the torus. -/
theorem wilsonPartition_temporal_powers (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    ∃ c > 0, ∃ C > 0, ∃ K > 0, ∀ (l : ℕ+) (β : ℝ), 1 ≤ β →
      let Z := ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U))
        ∂(Measure.pi fun _ : Site l × Axis => haar)
      let p := (finrank ℝ g.lieAlgebra : ℝ) / 2
      ENNReal.ofReal (Real.exp (-K * (l.val : ℝ) ^ 4)) *
          ENNReal.ofReal (c * β ^ (-p)) ^ (3 * l.val ^ 4 + l.val ^ 3) ≤ Z ∧
        Z ≤ ENNReal.ofReal (C * β ^ (-p)) ^ (3 * (l.val - 1) * l.val ^ 3) := by
  obtain ⟨c, hc, _, _, R, hR, hsub⟩ := haar_holonomy_sublevel haar
  obtain ⟨C, hC, hhi⟩ := zSingle_power_upper haar
  let d := finrank ℝ g.lieAlgebra
  let p := (d : ℝ) / 2
  let A := 192 * (((g.n + 1 : ℕ) : ℝ) ^ 9)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c * R ^ d, by positivity, C, hC, A * R ^ 2, by positivity, ?_⟩
  intro l β hβ
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  let r := R * β ^ (-(1 / 2 : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrl : r ≤ R := by
    dsimp [r]
    exact mul_le_of_le_one_right hR.le (Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num))
  have hscale : r ^ d = R ^ d * β ^ (-p) := by
    dsimp only [r, p]
    rw [mul_pow, ← Real.rpow_mul_natCast hβpos.le (-(1 / 2) : ℝ) d]
    have e : -(1 / 2 : ℝ) * (d : ℝ) = -((d : ℝ) / 2) := by ring
    rw [e]
  have hsq : r ^ 2 = R ^ 2 * β⁻¹ := by
    dsimp only [r]
    rw [mul_pow, ← Real.rpow_mul_natCast hβpos.le (-(1 / 2) : ℝ) 2]
    norm_num [Real.rpow_neg_one]
  let B : Set g.image := {u | holonomyEnergy u ≤ r ^ 2}
  have hB : MeasurableSet B := measurableSet_le holonomyEnergy_continuous.measurable measurable_const
  have hB1 : 1 ∈ B := by
    have he : holonomyEnergy (1 : g.image) = 0 := by
      unfold holonomyEnergy
      change 1 - (1 : MatC g.n).trace.re / _ = 0
      simp [div_self (by positivity : (↑g.n : ℝ) + 1 ≠ 0)]
    change holonomyEnergy (1 : g.image) ≤ r ^ 2
    rw [he]
    positivity
  have hμ : ENNReal.ofReal ((c * R ^ d) * β ^ (-p)) ≤ haar B := by
    have hh := (hsub r hr hrl).1
    rw [hscale, ← mul_assoc] at hh
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hE (U : Configuration g l) (hU : ∀ e, U e ∈ B) :
      wilsonEnergy U ≤ A * (l.val : ℝ) ^ 4 * r ^ 2 :=
    wilsonEnergy_le_of_link_energy hr.le U hU
  have hAeq : -β * (A * (l.val : ℝ) ^ 4 * r ^ 2) = -(A * R ^ 2) * (l.val : ℝ) ^ 4 := by
    rw [hsq]
    field_simp
  dsimp only
  constructor
  · have lower := wilsonPartition_temporal_lower haar B hB hB1 hβpos.le hE
    rw [hAeq] at lower
    exact (mul_le_mul' le_rfl (pow_le_pow_left' hμ _)).trans lower
  · exact (wilsonPartition_forward_lintegral_le (l := l) haar β hβpos.le).trans
      (pow_le_pow_left' (hhi β hβpos) _)

/-- A logarithmic version of the partition bounds with the same bulk
coefficient and both exact seam counts. -/
theorem wilsonPartition_temporal_log_bounds (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    ∃ c C : ℝ, ∃ K > 0, ∀ (l : ℕ+) (β : ℝ), 1 ≤ β →
      let L := (l.val : ℝ)
      let p := (finrank ℝ g.lieAlgebra : ℝ) / 2
      (-K * L ^ 4 + (3 * L ^ 4 + L ^ 3) * (c - p * Real.log β) ≤
          Real.log (wilsonPartition l β haar) ∧
        Real.log (wilsonPartition l β haar) ≤
          3 * (L - 1) * L ^ 3 * (C - p * Real.log β)) := by
  obtain ⟨c, hc, C, hC, K, hK, hb⟩ := wilsonPartition_temporal_powers haar
  refine ⟨Real.log c, Real.log C, K, hK, fun l β hβ => ?_⟩
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hZ := wilsonPartition_pos l β haar
  let p := (finrank ℝ g.lieAlgebra : ℝ) / 2
  let M := 3 * l.val ^ 4 + l.val ^ 3
  let m := 3 * (l.val - 1) * l.val ^ 3
  have hL : 1 ≤ l.val := l.pos
  let h := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have hh : Continuous h :=
    Real.continuous_exp.comp (continuous_const.mul wilsonEnergy_continuous)
  have hint : Integrable h (Measure.pi fun _ : Site l × Axis => haar) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nonneg : 0 ≤ wilsonPartition l β haar := hZ.le
  have heq : (∫⁻ U, ENNReal.ofReal (h U) ∂(Measure.pi fun _ : Site l × Axis => haar)) =
      ENNReal.ofReal (wilsonPartition l β haar) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Real.exp_nonneg _)).symm
  obtain ⟨hlo, hhi⟩ := hb l β hβ
  change ENNReal.ofReal (Real.exp (-K * (l.val : ℝ) ^ 4)) * ENNReal.ofReal (c * β ^ (-p)) ^ M ≤
    ∫⁻ U, ENNReal.ofReal (h U) ∂(Measure.pi fun _ : Site l × Axis => haar) at hlo
  change (∫⁻ U, ENNReal.ofReal (h U) ∂(Measure.pi fun _ : Site l × Axis => haar)) ≤
    ENNReal.ofReal (C * β ^ (-p)) ^ m at hhi
  rw [heq] at hlo hhi
  have lr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlo
  have ur := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hhi
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal nonneg,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hβ0.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hβ0.le _))] at lr ur
  have f (a : ℝ) (ha : 0 < a) (n : ℕ) :
      Real.log ((a * β ^ (-p)) ^ n) = (n : ℝ) * (Real.log a - p * Real.log β) := by
    rw [Real.log_pow, Real.log_mul ha.ne' (Real.rpow_pos_of_pos hβ0 _).ne',
      Real.log_rpow hβ0]
    ring
  have hLc := Real.log_le_log (by positivity : 0 < Real.exp (-K * (l.val : ℝ) ^ 4) *
    (c * β ^ (-p)) ^ M) lr
  have hUc := Real.log_le_log hZ ur
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, f c hc] at hLc
  rw [f C hC] at hUc
  constructor
  · push_cast [M] at hLc
    exact hLc
  · push_cast [m, Nat.cast_sub hL] at hUc
    exact hUc

/-- The exact seam volume is small enough at running coupling to control
the mean Wilson action on both sides at the inverse-coupling scale. -/
theorem wilson_energy_inverse_coupling (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (hd : 0 < finrank ℝ g.lieAlgebra) :
    ∃ c > 0, ∃ C > 0, ∀ (l : ℕ+) (β : ℝ), 2 ≤ β → β ≤ (l.val : ℝ) →
      let E := ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar
      c * (l.val : ℝ) ^ 4 ≤ β * E ∧ β * E ≤ C * (l.val : ℝ) ^ 4 := by
  obtain ⟨c, C, K, hK, logs⟩ := wilsonPartition_temporal_log_bounds haar
  let p := (finrank ℝ g.lieAlgebra : ℝ) / 2
  have hp : 0 < p := div_pos (by exact_mod_cast hd) (by norm_num)
  let D := K + 3 * |C| + 4 * |c| + 4 * p
  let D' := D + 3 * p * Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : 0 < D' := by dsimp [D']; positivity
  let A := Real.exp ((D + 1) / p)
  have hA : 1 < A := Real.one_lt_exp_iff.mpr (div_pos (by linarith) hp)
  have hAlog : p * Real.log A = D + 1 := by
    dsimp only [A]
    rw [Real.log_exp]
    field_simp
  refine ⟨(A - 1)⁻¹, inv_pos.mpr (sub_pos.mpr hA), 2 * D', by positivity, ?_⟩
  intro l β hβ hβL
  let L : ℝ := l.val
  let V := L ^ 4
  let S := L ^ 3
  let a := 3 * (L - 1) * S
  let b := 3 * V + S
  have hL : 2 ≤ L := hβ.trans hβL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hV : 0 < V := by dsimp [V]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSL : S * L = V := by dsimp [S, V]; ring
  have hSV : S ≤ V := by rw [← hSL]; nlinarith
  have haV : V ≤ a := by
    dsimp only [a]
    rw [← hSL, mul_comm S L]
    exact mul_le_mul_of_nonneg_right (by linarith) hS
  have ha0 : 0 ≤ a := hV.le.trans haV
  have ha3 : a ≤ 3 * V := by
    dsimp only [a]
    rw [← hSL]
    nlinarith
  have hb4 : b ≤ 4 * V := by dsimp only [b]; linarith
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hab : b = a + 4 * S := by dsimp [a, b, S, V]; ring
  have hβ0 : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlogL : Real.log β ≤ L := (Real.log_le_sub_one_of_pos hβ0).trans (by linarith)
  have hseam : 4 * p * S * Real.log β ≤ 4 * p * V := by
    rw [← hSL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogL (by positivity)
  have hcC : a * C ≤ 3 * V * |C| :=
    calc
      a * C ≤ a * |C| := mul_le_mul_of_nonneg_left (le_abs_self _) ha0
      _ ≤ _ := mul_le_mul_of_nonneg_right ha3 (abs_nonneg _)
  have hcb : -(b * c) ≤ 4 * V * |c| := by
    rw [← mul_neg]
    calc
      b * (-c) ≤ b * |c| := mul_le_mul_of_nonneg_left (neg_le_abs _) hb0
      _ ≤ _ := mul_le_mul_of_nonneg_right hb4 (abs_nonneg _)
  have hlo : -K * V + b * (c - p * Real.log β) ≤ Real.log (wilsonPartition l β haar) :=
    (logs l β hβ1).1
  have hhi : Real.log (wilsonPartition l β haar) ≤ a * (C - p * Real.log β) :=
    (logs l β hβ1).2
  let E := ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar
  change (A - 1)⁻¹ * V ≤ β * E ∧ β * E ≤ 2 * D' * V
  constructor
  · have hβA : β < A * β := by nlinarith
    have hh : 1 ≤ A * β := hβ1.trans hβA.le
    have hAhi := (logs l (A * β) hh).2
    change Real.log (wilsonPartition l (A * β) haar) ≤ a * (C - p * Real.log (A * β)) at hAhi
    rw [Real.log_mul (zero_lt_one.trans hA).ne' hβ0.ne'] at hAhi
    have hstep : V ≤ Real.log (wilsonPartition l β haar) -
        Real.log (wilsonPartition l (A * β) haar) := by
      have hgain := mul_le_mul_of_nonneg_right haV (by linarith : 0 ≤ D + 1)
      have hpoly : -K * V + b * (c - p * Real.log β) -
          a * (C - p * (Real.log A + Real.log β)) =
          -K * V + b * c - a * C - 4 * p * S * Real.log β + a * (D + 1) := by
        rw [← hAlog, hab]
        ring
      dsimp only [D] at hgain ⊢
      linarith only [hlo, hAhi, hpoly, hgain, hseam, hcC, hcb]
    have hj := wilson_energy_ge_log_ratio l hβA haar
    change (Real.log (wilsonPartition l β haar) - Real.log (wilsonPartition l (A * β) haar)) /
        (A * β - β) ≤ E at hj
    have hmul := (div_le_iff₀ (sub_pos.mpr hβA)).mp hj
    rw [inv_mul_eq_div, div_le_iff₀ (sub_pos.mpr hA)]
    exact hstep.trans (hmul.trans_eq (by ring))
  · have hh : 1 ≤ β / 2 := by linarith
    have hhalf := (logs l (β / 2) hh).2
    change Real.log (wilsonPartition l (β / 2) haar) ≤ a * (C - p * Real.log (β / 2)) at hhalf
    rw [Real.log_div hβ0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hhalf
    have hstep := wilson_energy_le_log_ratio l (show β / 2 < β by linarith) haar
    change (β - β / 2) * E ≤ Real.log (wilsonPartition l (β / 2) haar) -
      Real.log (wilsonPartition l β haar) at hstep
    have hgain := mul_le_mul_of_nonneg_right ha3
      (mul_nonneg hp.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    have hpoly : a * (C - p * (Real.log β - Real.log 2)) -
        (-K * V + b * (c - p * Real.log β)) =
          K * V + a * C - b * c + 4 * p * S * Real.log β + a * (p * Real.log 2) := by
      rw [hab]
      ring
    dsimp only [D', D]
    linarith only [hstep, hlo, hhalf, hpoly, hgain, hseam, hcC, hcb]

/-- Along the native running coupling the inverse-action bounds hold at
every physical volume, once the mesh is sufficiently fine. -/
theorem ravelWilson_running_inverse_action {g : GaugeGroup} (hg : g.IsSimple)
    {slope : ℝ} (hs : 0 < slope) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      let W := ravelWilsonFamily g slope
      let l := W.period p * W.denominator N
      let β := W.beta N p
      let E := ∫ U, wilsonEnergy U ∂wilsonLaw g l β W.haar
      c * (l.val : ℝ) ^ 4 ≤ β * E ∧ β * E ≤ C * (l.val : ℝ) ^ 4 := by
  obtain ⟨X, hX, Y, _, hXY⟩ := hg.1
  have hx : (⟨X, hX⟩ : g.lieAlgebra) ≠ 0 := by
    intro hz
    have h := congrArg Subtype.val hz
    change X = 0 at h
    simp [h] at hXY
  have : Nontrivial g.lieAlgebra := ⟨⟨⟨X, hX⟩, 0, hx⟩⟩
  have hd : 0 < finrank ℝ g.lieAlgebra := Module.finrank_pos
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨c, hc, C, hC, h⟩ := wilson_energy_inverse_coupling W.haar hd
  have hmesh : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hcoupling : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hmesh).const_mul_atTop hs
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, Function.comp_apply] using (hsmall.comp hmesh).const_mul slope
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [hcoupling.eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds zero_lt_one)] with
    N hN hr p
  have hb : slope * Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 2 :=
    (div_le_one (by positivity)).1 hr.le
  have hlen : (N : ℝ) + 2 ≤ ((W.period p * W.denominator N).val : ℝ) := by
    have hp : 1 ≤ (W.period p).val := (W.period p).pos
    have hd : (W.denominator N).val = N + 2 := rfl
    rw [PNat.mul_coe, hd]
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (N + 2)) hp
  exact h _ _ hN (hb.trans hlen)

end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.holonomyEnergy_sq
#print axioms Foundations.Substitutions.WilsonTick.haar_holonomy_sublevel
#print axioms Foundations.Substitutions.WilsonTick.zSingle_power_upper
#print axioms Foundations.Substitutions.WilsonTick.wilsonPartition_temporal_powers
#print axioms Foundations.Substitutions.WilsonTick.wilsonPartition_temporal_log_bounds
#print axioms Foundations.Substitutions.WilsonTick.wilson_energy_inverse_coupling
#print axioms Foundations.Substitutions.WilsonTick.ravelWilson_running_inverse_action
