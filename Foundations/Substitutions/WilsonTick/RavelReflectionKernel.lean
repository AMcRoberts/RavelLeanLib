import Mathlib

/-!
# The exponential kernel is positive definite (integral form)

The reflection-positivity argument for the Wilson action needs: for real feature vectors
`v x ∈ ℝ^ι` and `c ≥ 0`,

  `0 ≤ Re ∬ f(x) · conj f(y) · exp (c ⟨v x, v y⟩) dμ(x) dμ(y)`.

* `inner_pow_eq_sum_monomials`: `⟨a, b⟩ⁿ = Σ_g (∏ₖ a (g k)) (∏ₖ b (g k))`;
* `kernel_pow_eq`: each power kernel is `Σ_g |∫ f · monomial_g|²`;
* `kernel_exp_nonneg`: the exponential kernel, by dominated convergence of the exponential series.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- `⟨a, b⟩ⁿ` as a sum of products of monomials. -/
theorem inner_pow_eq_sum_monomials (a b : ι → ℝ) (n : ℕ) :
    (∑ i, a i * b i) ^ n = ∑ g : Fin n → ι, (∏ k, a (g k)) * (∏ k, b (g k)) := by
  classical
  rw [← Fin.prod_const n (∑ i, a i * b i), Finset.prod_univ_sum]
  refine Finset.sum_congr (by simp [Fintype.piFinset_univ]) fun g _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- A bounded measurable feature map and a bounded measurable test. -/
structure KernelData (X ι : Type*) [MeasurableSpace X] where
  v : X → ι → ℝ
  f : X → ℂ
  v_meas : ∀ i, Measurable fun x => v x i
  f_meas : Measurable f
  B : ℝ
  v_bound : ∀ x i, |v x i| ≤ B
  F : ℝ
  F_nonneg : 0 ≤ F
  f_bound : ∀ x, ‖f x‖ ≤ F

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private lemma integrable_of_bound {g : X → ℂ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ x, ‖g x‖ ≤ C) : Integrable g μ :=
  Integrable.mono' (integrable_const C) hg.aestronglyMeasurable (Eventually.of_forall hC)

/-- **Power kernels are sums of squares.** -/
theorem kernel_pow_eq (D : KernelData X ι) (n : ℕ) :
    (∫ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
      (((∑ i, D.v x i * D.v y i) ^ n : ℝ) : ℂ) ∂μ ∂μ) =
      ∑ g : Fin n → ι, (∫ x, D.f x * ((∏ k, D.v x (g k) : ℝ) : ℂ) ∂μ) *
        starRingEnd ℂ (∫ x, D.f x * ((∏ k, D.v x (g k) : ℝ) : ℂ) ∂μ) := by
  classical
  set h : (Fin n → ι) → X → ℂ := fun g x => D.f x * ((∏ k, D.v x (g k) : ℝ) : ℂ)
  set I : (Fin n → ι) → ℂ := fun g => ∫ x, h g x ∂μ
  have hPm : ∀ g : Fin n → ι, Measurable fun x => (∏ k, D.v x (g k) : ℝ) :=
    fun g => Finset.measurable_prod _ fun k _ => D.v_meas (g k)
  have hhm : ∀ g : Fin n → ι, Measurable (h g) := fun g =>
    D.f_meas.mul (Complex.measurable_ofReal.comp (hPm g))
  have hhb : ∀ (g : Fin n → ι) x, ‖h g x‖ ≤ D.F * D.B ^ n := by
    intro g x
    simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    refine mul_le_mul (D.f_bound x) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      ((norm_nonneg _).trans (D.f_bound x))
    calc ∏ k, |D.v x (g k)| ≤ ∏ _k : Fin n, D.B :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => D.v_bound x (g k)
      _ = D.B ^ n := by simp
  have hpt : ∀ x y, D.f x * starRingEnd ℂ (D.f y) * (((∑ i, D.v x i * D.v y i) ^ n : ℝ) : ℂ) =
      ∑ g, h g x * starRingEnd ℂ (h g y) := by
    intro x y
    rw [inner_pow_eq_sum_monomials, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [h, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have inner : ∀ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
      (((∑ i, D.v x i * D.v y i) ^ n : ℝ) : ℂ) ∂μ = ∑ g, h g x * starRingEnd ℂ (I g) := by
    intro x
    calc ∫ y, D.f x * starRingEnd ℂ (D.f y) * (((∑ i, D.v x i * D.v y i) ^ n : ℝ) : ℂ) ∂μ
        = ∫ y, ∑ g, h g x * starRingEnd ℂ (h g y) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun y => hpt x y)
      _ = ∑ g, ∫ y, h g x * starRingEnd ℂ (h g y) ∂μ := by
          refine integral_finsetSum _ fun g _ => ?_
          refine integrable_of_bound ((measurable_const.mul
            (Complex.continuous_conj.measurable.comp (hhm g)))) (‖h g x‖ * (D.F * D.B ^ n))
            fun y => ?_
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hhb g y) (norm_nonneg _)
      _ = ∑ g, h g x * starRingEnd ℂ (I g) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [integral_const_mul, integral_conj]
  calc (∫ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
        (((∑ i, D.v x i * D.v y i) ^ n : ℝ) : ℂ) ∂μ ∂μ)
      = ∫ x, ∑ g, h g x * starRingEnd ℂ (I g) ∂μ :=
        integral_congr_ae (Eventually.of_forall inner)
    _ = ∑ g, ∫ x, h g x * starRingEnd ℂ (I g) ∂μ := by
        refine integral_finsetSum _ fun g _ => ?_
        exact (integrable_of_bound (hhm g) _ (hhb g)).mul_const _
    _ = ∑ g, I g * starRingEnd ℂ (I g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [integral_mul_const]

theorem kernel_pow_nonneg (D : KernelData X ι) (n : ℕ) :
    0 ≤ (∫ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
      (((∑ i, D.v x i * D.v y i) ^ n : ℝ) : ℂ) ∂μ ∂μ).re := by
  rw [kernel_pow_eq, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ => ?_
  rw [Complex.mul_conj]
  exact Complex.normSq_nonneg _

def featurePower (μ : Measure X) (v : X → ι → ℝ) (f : X → ℂ) (n : ℕ) : ℝ :=
  ∑ g : Fin n → ι, Complex.normSq (∫ x, f x * ((∏ k, v x (g k) : ℝ) : ℂ) ∂μ)

theorem featurePower_nonneg (μ : Measure X) (v : X → ι → ℝ) (f : X → ℂ) (n : ℕ) :
    0 ≤ featurePower μ v f n := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Retain any chosen homogeneous degree in the reflection form. -/
theorem kernel_exp_floor (D : KernelData X ι) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    c^m / m.factorial * featurePower μ D.v D.f m ≤ (∫ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
      ((Real.exp (c * ∑ i, D.v x i * D.v y i) : ℝ) : ℂ) ∂μ ∂μ).re := by
  classical
  set s : X × X → ℝ := fun p => ∑ i, D.v p.1 i * D.v p.2 i
  set K : ℝ := Fintype.card ι * D.B ^ 2
  have hsm : Measurable s := Finset.measurable_sum _ fun i _ =>
    ((D.v_meas i).comp measurable_fst).mul ((D.v_meas i).comp measurable_snd)
  have hsb : ∀ p, |s p| ≤ K := by
    intro p
    calc |s p| ≤ ∑ i, |D.v p.1 i * D.v p.2 i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, D.B ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, sq]
          exact mul_le_mul (D.v_bound _ _) (D.v_bound _ _) (abs_nonneg _)
            ((abs_nonneg _).trans (D.v_bound p.1 i))
      _ = K := by simp [K]
  have hF : 0 ≤ D.F := D.F_nonneg
  set ff : X × X → ℂ := fun p => D.f p.1 * starRingEnd ℂ (D.f p.2)
  have hffm : Measurable ff :=
    (D.f_meas.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (D.f_meas.comp measurable_snd))
  have hffb : ∀ p, ‖ff p‖ ≤ D.F * D.F := fun p => by
    simp only [ff, norm_mul, Complex.norm_conj]
    exact mul_le_mul (D.f_bound _) (D.f_bound _) (norm_nonneg _) hF
  set S : ℕ → ℝ → ℝ := fun N t => ∑ n ∈ Finset.range N, (c * t) ^ n / n.factorial
  have hSb : ∀ N p, |S N (s p)| ≤ Real.exp (c * K) := by
    intro N p
    have hct : |c * s p| ≤ c * K := by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hsb p) hc
    calc |S N (s p)| ≤ ∑ n ∈ Finset.range N, |c * s p| ^ n / n.factorial := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [abs_div, abs_pow, Nat.abs_cast]
      _ ≤ Real.exp |c * s p| := Real.sum_le_exp_of_nonneg (abs_nonneg _) N
      _ ≤ Real.exp (c * K) := Real.exp_le_exp.mpr hct
  set k : ℕ → X × X → ℂ := fun N p => ff p * ((S N (s p) : ℝ) : ℂ)
  set kinf : X × X → ℂ := fun p => ff p * ((Real.exp (c * s p) : ℝ) : ℂ)
  have hkm : ∀ N, Measurable (k N) := fun N =>
    hffm.mul (Complex.measurable_ofReal.comp ((Finset.measurable_sum _ fun n _ =>
      ((measurable_const.mul hsm).pow_const n).div_const _)))
  -- pointwise convergence of the exponential series
  have hlim : ∀ p, Tendsto (fun N => k N p) atTop (𝓝 (kinf p)) := by
    intro p
    have hs := (NormedSpace.expSeries_div_hasSum_exp (c * s p)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at hs
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hs)
  have hdom : ∀ N, ∀ᵐ p ∂(μ.prod μ), ‖k N p‖ ≤ D.F * D.F * Real.exp (c * K) := fun N =>
    Eventually.of_forall fun p => by
      simp only [k, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hffb p) (hSb N p) (abs_nonneg _) (by positivity)
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ.prod μ)
    (fun _ => D.F * D.F * Real.exp (c * K)) (fun N => (hkm N).aestronglyMeasurable)
    (integrable_const _) hdom (Eventually.of_forall hlim)
  have hpart : ∀ N, m < N → c^m / m.factorial * featurePower μ D.v D.f m ≤ (∫ p, k N p ∂(μ.prod μ)).re := by
    intro N hm
    have hexp : ∀ p, k N p = ∑ n ∈ Finset.range N,
        ((c ^ n / n.factorial : ℝ) : ℂ) * (ff p * (((s p) ^ n : ℝ) : ℂ)) := by
      intro p
      simp only [k, S, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    have hint : ∀ n, Integrable (fun p => ff p * (((s p) ^ n : ℝ) : ℂ)) (μ.prod μ) := fun n =>
      Integrable.mono' (integrable_const (D.F * D.F * K ^ n))
        (hffm.mul (Complex.measurable_ofReal.comp (hsm.pow_const n))).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
          exact mul_le_mul (hffb p) (pow_le_pow_left₀ (abs_nonneg _) (hsb p) n)
            (by positivity) (by positivity))
    simp_rw [hexp]
    rw [integral_finsetSum _ fun n _ => (hint n).const_mul _, Complex.re_sum]
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.range N) ?_ (Finset.mem_range.mpr hm))
    · rw [integral_const_mul, Complex.re_ofReal_mul, integral_prod _ (hint m)]
      change _ ≤ c^m / m.factorial * (∫ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
        (((∑ i, D.v x i * D.v y i) ^ m : ℝ) : ℂ) ∂μ ∂μ).re
      rw [kernel_pow_eq,Complex.re_sum]
      simp only [Complex.mul_conj,Complex.ofReal_re,featurePower,le_refl]
    · intro n _
      rw [integral_const_mul, Complex.re_ofReal_mul]
      refine mul_nonneg (by positivity) ?_
      rw [integral_prod _ (hint n)]
      exact kernel_pow_nonneg D n
  have hre := (Complex.continuous_re.tendsto _).comp hconv
  have h0 : c^m / m.factorial * featurePower μ D.v D.f m ≤ (∫ p, kinf p ∂(μ.prod μ)).re :=
    ge_of_tendsto hre ((eventually_gt_atTop m).mono hpart)
  have hkinf : Integrable kinf (μ.prod μ) :=
    Integrable.mono' (integrable_const (D.F * D.F * Real.exp (c * K)))
      (hffm.mul (Complex.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hsm)))).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        simp only [kinf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (hffb p) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        calc c * s p ≤ |c * s p| := le_abs_self _
          _ = c * |s p| := by rw [abs_mul, abs_of_nonneg hc]
          _ ≤ c * K := mul_le_mul_of_nonneg_left (hsb p) hc)
  rw [integral_prod _ hkinf] at h0
  exact h0

/-- **The exponential kernel is positive definite.** -/
theorem kernel_exp_nonneg (D : KernelData X ι) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (∫ x, ∫ y, D.f x * starRingEnd ℂ (D.f y) *
      ((Real.exp (c * ∑ i, D.v x i * D.v y i) : ℝ) : ℂ) ∂μ ∂μ).re := by
  exact (mul_nonneg (by positivity) (featurePower_nonneg μ D.v D.f 0)).trans
    (kernel_exp_floor D hc 0)

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.kernel_pow_nonneg
#print axioms Foundations.Substitutions.WilsonTick.kernel_exp_nonneg
