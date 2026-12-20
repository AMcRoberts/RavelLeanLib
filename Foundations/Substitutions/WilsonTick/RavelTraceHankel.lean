import Foundations.Substitutions.WilsonTick.RavelTraceTarget
import Foundations.Substitutions.WilsonTick.RavelTraceMeasureLimit
import Foundations.Substitutions.WilsonTick.RavelSpectralContinuum

/-!
# Positive moments of the native trace kernel

The reflection Gram inequality applies to every finite set of time
translations. In the volume limit it controls all polynomial probes
of the time shift, including arbitrary finite differences.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology Set Polynomial
open scoped Polynomial ENNReal NNReal BoundedContinuousFunction

noncomputable section

/-- Positivity of all shifted Hankel forms on a moment sequence. -/
def HankelPositive (a : ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, ∀ v : Fin k → ℝ,
    0 ≤ ∑ i, ∑ j, v i * v j * a (n + i.val + j.val)

/-- Evaluate polynomial coefficients against a moment sequence. -/
def traceMoment (a : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ a).comp
    ((AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap.comp (Polynomial.toFinsuppIsoLinear ℝ).toLinearMap)

@[simp] theorem traceMoment_monomial (a : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    traceMoment a (monomial n c) = c * a n := by
  change Finsupp.linearCombination ℝ a (monomial n c).toFinsupp.coeff = _
  rw [Polynomial.toFinsupp_monomial, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul]

@[simp] theorem traceMoment_X_pow (a : ℕ → ℝ) (n : ℕ) :
    traceMoment a (X ^ n) = a n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, traceMoment_monomial, one_mul]

/-- Every time-shifted square is positive in the moment functional. -/
theorem traceMoment_shift_sq_nonneg {a : ℕ → ℝ} (H : HankelPositive a) (n : ℕ) (p : ℝ[X]) :
    0 ≤ traceMoment a (X ^ n * p ^ 2) := by
  let k := p.natDegree + 1
  have e : p = ∑ i : Fin k, monomial i.val (p.coeff i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i))]
    exact p.as_sum_range
  have expand : traceMoment a (X ^ n * p ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, p.coeff i.val * p.coeff j.val * a (n + i.val + j.val) := by
    calc
      _ = traceMoment a (X ^ n *
          ((∑ i : Fin k, monomial i.val (p.coeff i.val)) *
           (∑ j : Fin k, monomial j.val (p.coeff j.val)))) := by
          simpa only [pow_two] using congrArg (fun q : ℝ[X] => traceMoment a (X ^ n * (q * q))) e
      _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Polynomial.monomial_one_right_eq_X_pow, ← mul_assoc,
          Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, one_mul,
          traceMoment_monomial]
  rw [expand]
  exact H n k (fun i => p.coeff i.val)

/-- Once a positive log-convex sequence is bounded, it decreases. An increase
would propagate by at least the same positive increment at every later step. -/
private theorem antitone_of_bounded_logConvex (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (hlog : ∀ n, u (n + 1) ^ 2 ≤ u n * u (n + 2))
    (C : ℝ) (bound : ∀ n, u n ≤ C) : Antitone u := by
  apply antitone_nat_of_succ_le
  intro n
  by_contra! hup
  let δ := u (n + 1) - u n
  have hδ : 0 < δ := sub_pos.mpr hup
  have grow (j : ℕ) : δ ≤ u (n + j + 1) - u (n + j) := by
    induction j with
    | zero => simp [δ]
    | succ j ih =>
      have h₀ := h0 (n + j)
      have hs := hlog (n + j)
      have h₁ : u (n + j) < u (n + j + 1) := by linarith
      have inc : u (n + j + 1) - u (n + j) ≤ u (n + j + 2) - u (n + j + 1) := by
        by_contra! hlt
        have hneq : 0 < (u (n + j + 1) - u (n + j)) ^ 2 := sq_pos_of_pos (sub_pos.mpr h₁)
        have hh := mul_le_mul_of_nonneg_left hlt.le h₀
        nlinarith
      have e (n j : ℕ) : n + (j + 1) + 1 = n + j + 2 := by omega
      rw [e, show n + (j + 1) = n + j + 1 by omega]
      exact ih.trans inc
  have lower (j : ℕ) : u n + (j : ℝ) * δ ≤ u (n + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, show n + (j + 1) = n + j + 1 by omega]
      linarith [grow j]
  obtain ⟨j, hj⟩ := exists_nat_gt ((C - u n) / δ)
  have hj' := (div_lt_iff₀ hδ).mp hj
  linarith [lower j, bound (n + j)]

private theorem traceMoment_shift_sq_antitone {a : ℕ → ℝ} (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (p : ℝ[X]) :
    Antitone (fun n => traceMoment a (X ^ n * p ^ 2)) := by
  let u (n : ℕ) := traceMoment a (X ^ n * p ^ 2)
  have h0 : ∀ n, 0 ≤ u n := fun n => traceMoment_shift_sq_nonneg H n p
  have quad (n : ℕ) (t : ℝ) :
      0 ≤ u (n + 2) * (t * t) + (2 * u (n + 1)) * t + u n := by
    have h := traceMoment_shift_sq_nonneg H n (p + t • (X * p))
    have e : X ^ n * (p + t • (X * p)) ^ 2 =
        (t * t) • (X ^ (n + 2) * p ^ 2) + (2 * t) • (X ^ (n + 1) * p ^ 2) + X ^ n * p ^ 2 := by
      simp only [Algebra.smul_def, map_mul, map_ofNat, pow_succ]
      ring
    rw [e, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    dsimp [u]
    linarith only [h]
  have log (n : ℕ) : u (n + 1) ^ 2 ≤ u n * u (n + 2) := by
    have h := discrim_le_zero (quad n)
    unfold discrim at h
    nlinarith
  let k := (p ^ 2).natDegree + 1
  have hbound (n : ℕ) : u n ≤ (∑ i : Fin k, |(p ^ 2).coeff i.val| * M) := by
    have e : p ^ 2 = ∑ i : Fin k, monomial i.val ((p ^ 2).coeff i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => monomial i ((p ^ 2).coeff i))]
      exact (p ^ 2).as_sum_range
    have ex : u n = ∑ i : Fin k, (p ^ 2).coeff i.val * a (n + i.val) := by
      dsimp only [u]
      conv_lhs => rw [e]
      simp_rw [Finset.mul_sum, map_sum, ← Polynomial.monomial_one_right_eq_X_pow,
        Polynomial.monomial_mul_monomial, one_mul, traceMoment_monomial]
    rw [ex]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
  exact antitone_of_bounded_logConvex u h0 log _ hbound

/-- The native positive shift acts by a contraction. In moment coordinates
this is the nonnegativity of every shifted square times (1-X). -/
theorem traceMoment_shift_one_sub_X_nonneg {a : ℕ → ℝ} (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (n : ℕ) (p : ℝ[X]) :
    0 ≤ traceMoment a (X ^ n * ((1 - X) * p ^ 2)) := by
  have h := traceMoment_shift_sq_antitone H M hM p (Nat.le_succ n)
  rw [show (X : ℝ[X]) ^ n * ((1 - X) * p ^ 2) =
      X ^ n * p ^ 2 - X ^ (n + 1) * p ^ 2 by rw [pow_succ]; ring, map_sub]
  exact sub_nonneg.mpr h

/-- Every Bernstein weight of a bounded positive shift is nonnegative. -/
theorem traceMoment_bernstein_nonneg {a : ℕ → ℝ} (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (n i : ℕ) :
    0 ≤ traceMoment a (bernsteinPolynomial ℝ n i) := by
  have hp : 0 ≤ traceMoment a (X ^ i * (1 - X) ^ (n - i)) := by
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (n - i)
    · rw [hk, mul_comm 2 k, pow_mul]
      exact traceMoment_shift_sq_nonneg H i ((1 - X) ^ k)
    · rw [hk, pow_succ, mul_comm 2 k, pow_mul,
        mul_comm (((1 - X : ℝ[X]) ^ k) ^ 2) (1 - X)]
      exact traceMoment_shift_one_sub_X_nonneg H M hM i ((1 - X) ^ k)
  rw [bernsteinPolynomial, mul_assoc, show (n.choose i : ℝ[X]) = algebraMap ℝ ℝ[X] (n.choose i : ℝ)
    by simp only [map_natCast], ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) hp

/-- The factorial moments of a Bernstein basis are exact. -/
theorem trace_bernstein_factorial (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (k.descFactorial j : ℝ) • bernsteinPolynomial ℝ n k =
      (n.descFactorial j : ℝ) • (X : ℝ[X]) ^ j := by
  let f (k : ℕ) : ℝ[X] := (k.descFactorial j : ℝ) • bernsteinPolynomial ℝ n k
  have front : ∑ k ∈ Finset.range j, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)
    simp [f, h]
  have tail (k : ℕ) (hk : k ∈ Finset.range (n - j + 1)) :
      f (j + k) = ((n.descFactorial j : ℝ) • (X : ℝ[X]) ^ j) *
        bernsteinPolynomial ℝ (n - j) k := by
    have hc := Nat.choose_mul (n := n) (k := j + k) (s := j) (Nat.le_add_right _ _)
    have eq : (j + k).descFactorial j * n.choose (j + k) =
        n.descFactorial j * (n - j).choose k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      rw [show j.factorial * (j + k).choose j * n.choose (j + k) =
          j.factorial * (n.choose (j + k) * (j + k).choose j) by ring,
        hc, Nat.add_sub_cancel_left]
      ring
    have hsub : n - (j + k) = n - j - k := by omega
    have eqP : (((j + k).descFactorial j : ℕ) : ℝ[X]) * (n.choose (j + k) : ℝ[X]) =
        (n.descFactorial j : ℝ[X]) * ((n - j).choose k : ℝ[X]) := by exact_mod_cast eq
    simp only [f, bernsteinPolynomial, Algebra.smul_def, map_natCast, hsub, pow_add]
    rw [show ((j + k).descFactorial j : ℝ[X]) * ((n.choose (j + k) : ℝ[X]) *
        ((X : ℝ[X]) ^ j * X ^ k) * (1 - X) ^ (n - j - k)) =
        (((j + k).descFactorial j : ℝ[X]) * (n.choose (j + k) : ℝ[X])) *
        (X ^ j * X ^ k) * (1 - X) ^ (n - j - k) by ring, eqP]
    ring
  change (∑ k ∈ Finset.range (n + 1), f k) = _
  rw [show n + 1 = j + (n - j + 1) by omega, Finset.sum_range_add, front, zero_add]
  rw [Finset.sum_congr rfl tail, ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]

private theorem power_unitInterval_sub {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1)
    (j : ℕ) : x ^ j - y ^ j ≤ j * (x - y) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx0 := hy.trans hyx
    have hyj : y ^ j ≤ 1 := pow_le_one₀ hy (hyx.trans hx)
    have hj0 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx j)
    have hxs := mul_le_of_le_one_left hj0 hx
    have hys := mul_le_of_le_one_right (sub_nonneg.mpr hyx) hyj
    rw [Nat.cast_succ, pow_succ, pow_succ]
    nlinarith

private theorem normalized_factorial_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (j : ℕ) :
    let x := (k : ℝ) / (n : ℝ)
    let y := (k.descFactorial j : ℝ) / (n : ℝ) ^ j
    y ≤ x ^ j ∧ x ^ j ≤ y + (j : ℝ) ^ 2 / (n : ℝ) := by
  intro x y
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
  have h₁ : y ≤ x ^ j := by
    dsimp only [x, y]
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow k j) (by positivity)
  refine ⟨h₁, ?_⟩
  by_cases hj : j = 0
  · subst j; simp [y]
  let z := ((k + 1 - j : ℕ) : ℝ) / (n : ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzx : z ≤ x := div_le_div_of_nonneg_right (by
    have e : k + 1 - j ≤ k := by omega
    exact_mod_cast e) hn'.le
  have hzbound : z ^ j ≤ y := by
    dsimp only [z, y]
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.pow_sub_le_descFactorial k j) (by positivity)
  have hgap : x - z ≤ (j : ℝ) / (n : ℝ) := by
    dsimp only [x, z]
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    have h : k ≤ k + 1 - j + j := by omega
    have h' : (k : ℝ) ≤ ((k + 1 - j : ℕ) : ℝ) + (j : ℝ) := by exact_mod_cast h
    linarith
  have h := (power_unitInterval_sub hz hzx hx1 j).trans
    (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
  have hnrm : (j : ℝ) * ((j : ℝ) / (n : ℝ)) = (j : ℝ) ^ 2 / (n : ℝ) := by ring
  rw [hnrm] at h
  linarith

private def bernsteinAddress (n : ℕ) (i : Fin (n + 1)) : TraceEnergyCoordinate :=
  ⟨(i.val : ℝ) / (n : ℝ), by
    constructor
    · positivity
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
          (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

private def bernsteinAtom (n : ℕ) (i : Fin (n + 1)) : FiniteMeasure TraceEnergyCoordinate :=
  ⟨Measure.dirac (bernsteinAddress n i), inferInstance⟩

private def bernsteinTraceMeasure (a : ℕ → ℝ) (n : ℕ) : FiniteMeasure TraceEnergyCoordinate :=
  ∑ i : Fin (n + 1), (traceMoment a (bernsteinPolynomial ℝ n i.val)).toNNReal • bernsteinAtom n i

private theorem bernsteinTraceMeasure_integral (a : ℕ → ℝ) (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (n : ℕ) (f : TraceEnergyCoordinate →ᵇ ℝ) :
    (∫ x, f x ∂(bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate)) =
      ∑ i : Fin (n + 1), traceMoment a (bernsteinPolynomial ℝ n i.val) * f (bernsteinAddress n i) := by
  unfold bernsteinTraceMeasure
  rw [FiniteMeasure.toMeasure_sum]
  simp_rw [FiniteMeasure.toMeasure_smul, show ∀ i,
    (bernsteinAtom n i : Measure TraceEnergyCoordinate) = Measure.dirac (bernsteinAddress n i)
      from fun _ => rfl]
  rw [integral_finsetSum_measure (fun i _ => ?_)]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [ENNReal.smul_def, smul_eq_mul, integral_smul_measure, integral_dirac,
      ENNReal.coe_toReal, smul_eq_mul]
    rw [Real.coe_toNNReal _ (traceMoment_bernstein_nonneg H M hM _ _)]
  · exact (f.continuous.integrable_of_hasCompactSupport (μ := Measure.dirac (bernsteinAddress n i))
      (HasCompactSupport.of_compactSpace _)).smul_measure_nnreal

private theorem bernsteinTraceMeasure_mass (a : ℕ → ℝ) (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (n : ℕ) :
    ((bernsteinTraceMeasure a n).mass : ℝ) = a 0 := by
  have h := bernsteinTraceMeasure_integral a H M hM n (1 : TraceEnergyCoordinate →ᵇ ℝ)
  change (∫ _x, (1 : ℝ) ∂(bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate)) =
    ∑ i : Fin (n + 1), traceMoment a (bernsteinPolynomial ℝ n i.val) * 1 at h
  simp only [mul_one, integral_const, smul_eq_mul] at h
  rw [show ((bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate).real univ) =
      ((bernsteinTraceMeasure a n).mass : ℝ) by
    rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]] at h
  rw [h, Fin.sum_univ_eq_sum_range (fun i => traceMoment a (bernsteinPolynomial ℝ n i)),
    ← map_sum, bernsteinPolynomial.sum, ← pow_zero (X : ℝ[X]), traceMoment_X_pow]

private theorem factorialTraceSum (a : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) :
    (∑ i : Fin (n + 1), traceMoment a (bernsteinPolynomial ℝ n i.val) *
      (i.val.descFactorial j : ℝ)) = (n.descFactorial j : ℝ) * a j := by
  have h := congrArg (traceMoment a) (trace_bernstein_factorial n j hj)
  simp only [map_sum, map_smul, smul_eq_mul, traceMoment_X_pow] at h
  rw [Fin.sum_univ_eq_sum_range (fun k => traceMoment a (bernsteinPolynomial ℝ n k) *
    (k.descFactorial j : ℝ))]
  simpa only [mul_comm] using h

private theorem factorial_ratio_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 1) := by
  have hδ : Tendsto (fun n : ℕ => (j : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 - (j : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have e := (normalized_factorial_bound hn (le_refl n) j).2
    rw [div_self (by exact_mod_cast hn.ne'), one_pow] at e
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have e := (normalized_factorial_bound hn (le_refl n) j).1
    rwa [div_self (by exact_mod_cast hn.ne'), one_pow] at e

private def tracePowerTest (j : ℕ) : TraceEnergyCoordinate →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => (x : ℝ) ^ j, continuous_subtype_val.pow j⟩

private theorem bernsteinTraceMeasure_moments (a : ℕ → ℝ) (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (j : ℕ) :
    Tendsto (fun n => ∫ x, (x : ℝ) ^ j ∂(bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate))
      atTop (𝓝 (a j)) := by
  let b (n : ℕ) := (n.descFactorial j : ℝ) / (n : ℝ) ^ j * a j
  let e (n : ℕ) := (j : ℝ) ^ 2 / (n : ℝ) * a 0
  have hb : Tendsto b atTop (𝓝 (a j)) := by
    simpa only [b, one_mul] using (factorial_ratio_tendsto j).mul_const (a j)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, zero_mul] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (a 0)
  have hC (n : ℕ) (hn : 0 < n) (hj : j ≤ n) :
      b n ≤ (∫ x, (x : ℝ) ^ j ∂(bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate)) ∧
      (∫ x, (x : ℝ) ^ j ∂(bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate)) ≤ b n + e n := by
    let w (i : Fin (n + 1)) := traceMoment a (bernsteinPolynomial ℝ n i.val)
    have hw (i : Fin (n + 1)) : 0 ≤ w i :=
      traceMoment_bernstein_nonneg H M hM n i.val
    have hwSum : (∑ i, w i) = a 0 := by
      dsimp only [w]
      rw [Fin.sum_univ_eq_sum_range (fun k => traceMoment a (bernsteinPolynomial ℝ n k)),
        ← map_sum, bernsteinPolynomial.sum, ← pow_zero (X : ℝ[X]), traceMoment_X_pow]
    have eqb :
        (∑ i, w i * ((i.val.descFactorial j : ℝ) / (n : ℝ) ^ j)) = b n := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, factorialTraceSum a hj]
      dsimp only [b]
      ring
    have eqint :
        (∫ x, (x : ℝ) ^ j ∂(bernsteinTraceMeasure a n : Measure TraceEnergyCoordinate)) =
          ∑ i, w i * ((i.val : ℝ) / (n : ℝ)) ^ j :=
      bernsteinTraceMeasure_integral a H M hM n (tracePowerTest j)
    rw [← eqb, eqint]
    constructor
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (normalized_factorial_bound hn (Nat.le_of_lt_succ i.isLt) j).1 (hw i)
    · calc
        _ ≤ ∑ i, w i * ((i.val.descFactorial j : ℝ) / (n : ℝ) ^ j + (j : ℝ) ^ 2 / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (normalized_factorial_bound hn (Nat.le_of_lt_succ i.isLt) j).2 (hw i)
        _ = _ := by simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hwSum]; dsimp [e]; ring
  have eventual := ((eventually_gt_atTop (0 : ℕ)).and (eventually_ge_atTop j)).mono
    fun n hn => hC n hn.1 hn.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb (by simpa using hb.add he)
    (eventual.mono fun _ h => h.1) (eventual.mono fun _ h => h.2)

/-- Construct a measure on the compact energy coordinate directly from a
bounded reflection-positive time sequence. The measures of the finite
Bernstein grids have the same mass, and all their moments converge. -/
theorem measure_of_trace_hankel (a : ℕ → ℝ) (H : HankelPositive a)
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) :
    ∃ ρ : FiniteMeasure TraceEnergyCoordinate,
      ∀ j : ℕ, ∫ x, (x : ℝ) ^ j ∂(ρ : Measure TraceEnergyCoordinate) = a j := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let ν := bernsteinTraceMeasure a
  have mass : ∀ n, (ν n).mass ≤ (a 0).toNNReal := by
    intro n
    apply NNReal.coe_le_coe.mp
    rw [bernsteinTraceMeasure_mass a H M hM]
    exact Real.le_coe_toNNReal _
  obtain ⟨ρ, _, hρ⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (E := TraceEnergyCoordinate) (a 0).toNNReal).ultrafilter_le_nhds (u.map ν) (by
      change Filter.map ν (u : Filter ℕ) ≤ _
      rw [le_principal_iff]
      exact (Filter.eventually_map).mpr (Eventually.of_forall mass))
  refine ⟨ρ, fun j => ?_⟩
  have hweak : Tendsto ν (u : Filter ℕ) (𝓝 ρ) := hρ
  have htest := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (tracePowerTest j)
  exact tendsto_nhds_unique htest ((bernsteinTraceMeasure_moments a H M hM j).mono_left
    (Ultrafilter.of_le _))

private theorem traceCoordinate_moment_ext {μ ν : FiniteMeasure TraceEnergyCoordinate}
    (h : ∀ n : ℕ, (∫ x, (x : ℝ) ^ n ∂(μ : Measure TraceEnergyCoordinate)) =
      ∫ x, (x : ℝ) ^ n ∂(ν : Measure TraceEnergyCoordinate)) : μ = ν := by
  let f : TraceEnergyCoordinate → Sym1 := fun x => ⟨x, by
    constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans x.2.1
    · exact x.2.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    exact congrArg (fun z : Sym1 => (z : ℝ)) e
  have he : MeasurableEmbedding f := (hf.isClosedEmbedding hinj).measurableEmbedding
  let hμ : IsFiniteMeasure ((μ : Measure TraceEnergyCoordinate).map f) :=
    Measure.isFiniteMeasure_map _ _
  let hν : IsFiniteMeasure ((ν : Measure TraceEnergyCoordinate).map f) :=
    Measure.isFiniteMeasure_map _ _
  have hn (n : ℕ) :
      (∫ x, (x : ℝ) ^ n ∂((μ : Measure TraceEnergyCoordinate).map f)) =
        ∫ x, (x : ℝ) ^ n ∂((ν : Measure TraceEnergyCoordinate).map f) := by
    have hcont : Continuous (fun x : Sym1 => (x : ℝ) ^ n) := continuous_subtype_val.pow _
    rw [integral_map hf.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_map hf.measurable.aemeasurable hcont.aestronglyMeasurable]
    exact h n
  exact Subtype.ext (he.map_injective (@measure_eq_of_moments _ _ hμ hν hn))

private def traceCoordinatePow (m : ℕ) (x : TraceEnergyCoordinate) : TraceEnergyCoordinate :=
  ⟨(x : ℝ) ^ m, pow_nonneg x.2.1 _, pow_le_one₀ x.2.1 x.2.2⟩

private theorem traceCoordinatePow_continuous (m : ℕ) :
    Continuous (traceCoordinatePow m) := (continuous_subtype_val.pow m).subtype_mk _

private theorem trace_rpow_integrals_tendsto (μ : FiniteMeasure TraceEnergyCoordinate)
    {r : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hr : ∀ n, 0 ≤ r n)
    (lim : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ x, (x : ℝ) ^ r n ∂(μ : Measure TraceEnergyCoordinate)) atTop
      (𝓝 (∫ x, (x : ℝ) ^ t ∂(μ : Measure TraceEnergyCoordinate))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n =>
      ((Real.continuous_rpow_const (hr n)).comp continuous_subtype_val).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg x.2.1 _)]
      exact Real.rpow_le_one x.2.1 x.2.2 (hr n)
  · exact Eventually.of_forall fun x => by
      have hp : Tendsto (fun n : ℕ => ((x : ℝ), r n)) atTop (𝓝 ((x : ℝ), t)) :=
        tendsto_const_nhds.prodMk_nhds lim
      change Tendsto ((fun z : ℝ × ℝ => z.1 ^ z.2) ∘ (fun n : ℕ => ((x : ℝ), r n)))
        atTop (𝓝 ((x : ℝ) ^ t))
      exact (Real.continuousAt_rpow_of_pos ((x : ℝ), t) ht).tendsto.comp hp

private theorem trace_grid_floor_tendsto (t : ℝ) (ht : 0 ≤ t) :
    let m (n : ℕ) := ⌊t * ((n : ℝ) + 1)⌋₊
    (∀ n, (m n : ℝ) / (n + 1 : ℝ) ≤ t ∧ t ≤ (m n + 1 : ℝ) / (n + 1 : ℝ)) ∧
      Tendsto (fun n => (m n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun n => (m n + 1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 t) := by
  intro m
  have h (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hm (n : ℕ) : (m n : ℝ) ≤ t * (n + 1) ∧ t * (n + 1) ≤ (m n : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  have inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlo : Tendsto (fun n : ℕ => t - ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub inv
  have hhi : Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add inv
  have compare (n : ℕ) :
      (m n : ℝ) / (n + 1 : ℝ) ≤ t ∧ t ≤ (m n + 1 : ℝ) / (n + 1 : ℝ) :=
    ⟨(div_le_iff₀ (h n)).2 (hm n).1, (le_div_iff₀ (h n)).2 (hm n).2⟩
  refine ⟨compare, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ (fun n => (compare n).1)
    intro n
    rw [le_div_iff₀ (h n), sub_mul, inv_mul_cancel₀ (h n).ne']
    linarith [(hm n).2]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n => (compare n).2) ?_
    intro n
    rw [div_le_iff₀ (h n), add_mul, inv_mul_cancel₀ (h n).ne']
    linarith [(hm n).1]

/-- Every bounded positive-time Hankel kernel with all time shifts has a
Laplace measure. The exact rational-grid transports identify its measures
before any limit in a real time argument. -/
theorem trace_kernel_laplace_measure (G : ℝ → ℝ)
    (h0 : ∀ t, 0 < t → 0 ≤ G t) (hmono : AntitoneOn G (Ioi 0))
    (hH : ∀ s h : ℝ, 0 < s → 0 < h → HankelPositive (fun n => G (s + (n : ℝ) * h))) :
    ∃ ρ : Measure ℝ, IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      ∀ t, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) = ENNReal.ofReal (G t) := by
  classical
  have make (s h : ℝ) (hs : 0 < s) (hh : 0 < h) :
      ∃ ν : FiniteMeasure TraceEnergyCoordinate,
        ∀ n : ℕ, (∫ x, (x : ℝ) ^ n ∂(ν : Measure TraceEnergyCoordinate)) = G (s + (n : ℝ) * h) := by
    refine measure_of_trace_hankel _ (hH s h hs hh) (G s) (fun n => ?_)
    have hsn : s ≤ s + (n : ℝ) * h := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    rw [abs_of_nonneg (h0 _ (hs.trans_le hsn))]
    exact hmono hs (hs.trans_le hsn) hsn
  let ν (s : ℝ) := if hs : 0 < s then (make s 1 hs zero_lt_one).choose else 0
  have hn (s : ℝ) (hs : 0 < s) (n : ℕ) :
      (∫ x, (x : ℝ) ^ n ∂(ν s : Measure TraceEnergyCoordinate)) = G (s + n) := by
    simpa only [ν, dif_pos hs, mul_one] using (make s 1 hs zero_lt_one).choose_spec n
  have rational (s : ℝ) (hs : 0 < s) (m n : ℕ) (hn0 : 0 < n) :
      (∫ x, (x : ℝ) ^ ((m : ℝ) / (n : ℝ)) ∂(ν s : Measure TraceEnergyCoordinate)) =
        G (s + (m : ℝ) / (n : ℝ)) := by
    have hn0' : 0 < (n : ℝ) := by exact_mod_cast hn0
    obtain ⟨μ, hμ⟩ := make s (n : ℝ)⁻¹ hs (inv_pos.mpr hn0')
    let P := traceCoordinatePow n
    have hP : Continuous P := traceCoordinatePow_continuous n
    let μP : FiniteMeasure TraceEnergyCoordinate :=
      ⟨(μ : Measure TraceEnergyCoordinate).map P, Measure.isFiniteMeasure_map _ _⟩
    have hpush : ν s = μP := by
      apply traceCoordinate_moment_ext
      intro k
      rw [hn s hs]
      change G (s + (k : ℝ)) = ∫ x, (x : ℝ) ^ k ∂((μ : Measure TraceEnergyCoordinate).map P)
      have hc : Continuous (fun x : TraceEnergyCoordinate => (x : ℝ) ^ k) :=
        continuous_subtype_val.pow _
      rw [integral_map hP.measurable.aemeasurable hc.aestronglyMeasurable]
      change G (s + (k : ℝ)) = ∫ x, ((x : ℝ) ^ n) ^ k ∂(μ : Measure TraceEnergyCoordinate)
      simp_rw [← pow_mul]
      rw [hμ]
      push_cast
      congr 1
      field_simp
    rw [hpush]
    change (∫ x, (x : ℝ) ^ ((m : ℝ) / (n : ℝ)) ∂((μ : Measure TraceEnergyCoordinate).map P)) = _
    have hc : Continuous (fun x : TraceEnergyCoordinate => (x : ℝ) ^ ((m : ℝ) / (n : ℝ))) :=
      (Real.continuous_rpow_const (by positivity)).comp continuous_subtype_val
    rw [integral_map hP.measurable.aemeasurable hc.aestronglyMeasurable]
    change (∫ x, ((x : ℝ) ^ n) ^ ((m : ℝ) / (n : ℝ)) ∂(μ : Measure TraceEnergyCoordinate)) = _
    have eq (x : TraceEnergyCoordinate) : ((x : ℝ) ^ n) ^ ((m : ℝ) / (n : ℝ)) = (x : ℝ) ^ m := by
      rw [← Real.rpow_natCast_mul x.2.1 n, show (n : ℝ) * ((m : ℝ) / (n : ℝ)) = m by field_simp,
        Real.rpow_natCast]
    simp_rw [eq, hμ, div_eq_mul_inv]
  have real (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) :
      (∫ x, (x : ℝ) ^ t ∂(ν s : Measure TraceEnergyCoordinate)) = G (s + t) := by
    let m (n : ℕ) := ⌊t * ((n : ℝ) + 1)⌋₊
    let lo (n : ℕ) := (m n : ℝ) / ((n + 1 : ℕ) : ℝ)
    let hi (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    obtain ⟨cmp, hlo, hhi⟩ := trace_grid_floor_tendsto t ht.le
    have lm (n : ℕ) : lo n ≤ t := by simpa [lo, m] using (cmp n).1
    have hm (n : ℕ) : t ≤ hi n := by simpa [hi, m] using (cmp n).2
    have ll : Tendsto lo atTop (𝓝 t) := by simpa [lo, m] using hlo
    have hl : Tendsto hi atTop (𝓝 t) := by simpa [hi, m] using hhi
    have hrlo := trace_rpow_integrals_tendsto (ν s) ht (r := lo) (by intro n; dsimp [lo]; positivity) ll
    have hrhi := trace_rpow_integrals_tendsto (ν s) ht (r := hi) (by intro n; dsimp [hi]; positivity) hl
    apply le_antisymm
    · refine le_of_tendsto' hrhi fun n => ?_
      rw [rational s hs _ _ (Nat.succ_pos n)]
      change G (s + hi n) ≤ G (s + t)
      exact hmono (mem_Ioi.mpr (add_pos hs ht))
        (mem_Ioi.mpr (lt_of_lt_of_le (add_pos hs ht) (add_le_add le_rfl (hm n))))
        (add_le_add le_rfl (hm n))
    · refine ge_of_tendsto' hrlo fun n => ?_
      rw [rational s hs _ _ (Nat.succ_pos n)]
      have hnon : 0 ≤ lo n := by dsimp [lo]; positivity
      change G (s + t) ≤ G (s + lo n)
      exact hmono (mem_Ioi.mpr (add_pos_of_pos_of_nonneg hs hnon))
        (mem_Ioi.mpr (add_pos hs ht)) (add_le_add le_rfl (lm n))
  have glue (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      traceTilt (ν s) (sub_nonneg.mpr hst) = ν t := by
    rcases hst.eq_or_lt with rfl | hst
    · apply Subtype.ext
      change (ν s : Measure TraceEnergyCoordinate).withDensity (traceWeight (s - s)) =
        (ν s : Measure TraceEnergyCoordinate)
      rw [sub_self, show traceWeight 0 = 1 from funext fun x => ENNReal.rpow_zero, withDensity_one]
    · apply traceCoordinate_moment_ext
      intro n
      rw [hn t (hs.trans hst)]
      have ht := sub_pos.mpr hst
      change ∫ x, (x : ℝ) ^ n ∂((ν s : Measure TraceEnergyCoordinate).withDensity
        (traceWeight (t - s))) = _
      let w (x : TraceEnergyCoordinate) : ℝ≥0∞ := ENNReal.ofReal ((x : ℝ) ^ (t - s))
      have hw : traceWeight (t - s) = w := by
        funext x
        exact ENNReal.ofReal_rpow_of_nonneg x.2.1 ht.le
      have hm : Measurable w := ENNReal.measurable_ofReal.comp
        ((Real.continuous_rpow_const ht.le).comp continuous_subtype_val).measurable
      have hfin : ∀ᵐ x ∂(ν s : Measure TraceEnergyCoordinate), w x < ∞ :=
        Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [hw, integral_withDensity_eq_integral_toReal_smul hm hfin]
      have eq (x : TraceEnergyCoordinate) :
          (w x).toReal • (x : ℝ) ^ n = (x : ℝ) ^ (t - s + n) := by
        rw [show w x = ENNReal.ofReal ((x : ℝ) ^ (t - s)) from rfl,
          ENNReal.toReal_ofReal (Real.rpow_nonneg x.2.1 _), smul_eq_mul,
          Real.rpow_add_of_nonneg x.2.1 ht.le (by positivity), Real.rpow_natCast]
      simp_rw [eq]
      rw [real s hs _ (by positivity)]
      congr 1
      ring
  obtain ⟨hfinite, hsupport, hform⟩ := trace_measure_of_consistent_tilts ν glue
  refine ⟨traceUncooledMeasure (ν 1), hfinite, hsupport, fun t ht => ?_⟩
  have hm : ((ν t).mass : ℝ) = G t := by
    simpa only [pow_zero, integral_const, smul_eq_mul, mul_one, Measure.real,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Nat.cast_zero, add_zero] using hn t ht 0
  rw [hform t ht, ← FiniteMeasure.ennreal_mass, ← hm, ENNReal.ofReal_coe_nnreal]

open YangMills in
/-- The native Wilson trace limit has its Laplace measure from the actual
reflection Gram identities. No transfer-vector assumption is needed. -/
theorem ravel_trace_limit_has_laplace {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hM : MeshLimits (g := g) slope Z Gp) (hV : VolumeLimits Gp G) :
    ∃ ρ : Measure ℝ, IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      ∀ t, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) = ENNReal.ofReal (G t) := by
  have hlarge (t : ℝ) : ∀ᶠ p : ℕ in atTop, t < (p : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop t).mono fun p hp => by linarith
  refine trace_kernel_laplace_measure G ?_ ?_ ?_
  · intro t ht
    exact ge_of_tendsto (hV t ht) ((hlarge t).mono fun _ hp => meshLimit_nonneg hs hM ht hp)
  · intro t ht u hu htu
    exact le_of_tendsto_of_tendsto (hV u hu) (hV t ht)
      ((hlarge u).mono fun _ hp => meshLimit_antitone hs hM ht htu hp)
  · intro s h hs' hh n k v
    let t (i : Fin k) := (s + (n : ℝ) * h) / 2 + (i.val : ℝ) * h
    have hp (i : Fin k) : 0 < t i := by dsimp [t]; positivity
    have pos := ravel_volume_trace_hankel_nonneg hs hM hV t v hp
    have eq (i j : Fin k) : t i + t j = s + ((n + i.val + j.val : ℕ) : ℝ) * h := by
      dsimp [t]
      push_cast
      ring
    simpa only [eq] using pos


private theorem integrable_trace_exp (ρ : Measure ℝ) (t : ℝ)
    (h : (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) < ∞) :
    Integrable (fun E => Real.exp (-t * E)) ρ :=
  ⟨(show Continuous (fun E => Real.exp (-t * E)) from by fun_prop).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).mpr h⟩

/-- Positive-time Laplace cutoffs imply holomorphy on the open right
half-plane, including for an energy measure of infinite total mass. -/
theorem trace_laplace_holomorphic (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0)
    (hcut : ∀ t : ℝ, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) < ∞) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ E, Complex.exp (-z * (E : ℂ)) ∂ρ)
      {z : ℂ | 0 < z.re} := by
  have hae : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hρ
  intro z hz
  have hz0 : 0 < z.re := hz
  let δ := z.re / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let S : Set ℂ := {w | 2 * δ < w.re}
  have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show z ∈ S from by change 2 * δ < z.re; dsimp [δ]; linarith)
  have hexp := integrable_trace_exp ρ δ (hcut δ hδ)
  have hnrm (w : ℂ) (E : ℝ) : ‖Complex.exp (-w * (E : ℂ))‖ = Real.exp (-w.re * E) := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  have fint : Integrable (fun E : ℝ => Complex.exp (-z * (E : ℂ))) ρ :=
    hexp.mono'
      (show Continuous (fun E : ℝ => Complex.exp (-z * (E : ℂ))) from by fun_prop).aestronglyMeasurable
      (hae.mono fun E hE => by
        rw [hnrm]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by dsimp [δ]; linarith) hE))
  have target : HasDerivAt (fun w : ℂ => ∫ E, Complex.exp (-w * (E : ℂ)) ∂ρ)
      (∫ E, -(E : ℂ) * Complex.exp (-z * (E : ℂ)) ∂ρ) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w E => Complex.exp (-w * (E : ℂ)))
      (F' := fun w E => -(E : ℂ) * Complex.exp (-w * (E : ℂ)))
      (bound := fun E : ℝ => δ⁻¹ * Real.exp (-δ * E)) hS ?_ fint ?_ ?_ (hexp.const_mul _) ?_).2
    · exact Eventually.of_forall fun w =>
        (show Continuous (fun E : ℝ => Complex.exp (-w * (E : ℂ))) from by fun_prop).aestronglyMeasurable
    · exact (show Continuous (fun E : ℝ => -(E : ℂ) * Complex.exp (-z * (E : ℂ)))
        from by fun_prop).aestronglyMeasurable
    · filter_upwards [hae] with E hE w hw
      have hS' : 2 * δ < w.re := hw
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE, hnrm]
      calc
        _ ≤ E * Real.exp (-(2 * δ) * E) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hS'.le) hE)) hE
        _ = (δ * E * Real.exp (-(δ * E))) * (δ⁻¹ * Real.exp (-δ * E)) := by
          rw [show -(2 * δ) * E = -(δ * E) + -δ * E by ring, Real.exp_add]
          field_simp
        _ ≤ _ := by
          have h := (Real.mul_exp_neg_le_exp_neg_one (δ * E)).trans
            (Real.exp_le_one_iff.mpr (by norm_num))
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity)
    · exact Eventually.of_forall fun E w _ => by
        have he := ((hasDerivAt_id w).neg.mul_const (E : ℂ)).cexp
        simpa [mul_comm] using he
  exact target.differentiableAt.differentiableWithinAt

open YangMills in
/-- The native trace two-point limit admits a holomorphic extension to
positive real part in complex Euclidean time. This construction uses its
reflection forms and does not introduce a fixed Hilbert-space trace vector. -/
theorem ravel_trace_limit_holomorphic {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hM : MeshLimits (g := g) slope Z Gp) (hV : VolumeLimits Gp G) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {z : ℂ | 0 < z.re} ∧
      ∀ t : ℝ, 0 < t → W (t : ℂ) = (G t : ℂ) := by
  obtain ⟨ρ, _, hρ, hL⟩ := ravel_trace_limit_has_laplace hs hM hV
  have cut (t : ℝ) (ht : 0 < t) : (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) < ∞ := by
    rw [hL t ht]
    exact ENNReal.ofReal_lt_top
  refine ⟨_, trace_laplace_holomorphic ρ hρ cut, fun t ht => ?_⟩
  have hG : 0 ≤ G t := by
    have hlarge : ∀ᶠ p : ℕ in atTop, t < (p : ℝ) + 1 :=
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop t).mono fun p hp => by linarith
    exact ge_of_tendsto (hV t ht) (hlarge.mono fun _ hp => meshLimit_nonneg hs hM ht hp)
  have hint := integrable_trace_exp ρ t (cut t ht)
  have eq := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => Real.exp_nonneg _)
  rw [hL t ht] at eq
  have he : (∫ E, Real.exp (-t * E) ∂ρ) = G t :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => Real.exp_nonneg _) hG).mp eq
  have e (E : ℝ) : Complex.exp (-(t : ℂ) * (E : ℂ)) = Complex.ofReal (Real.exp (-t * E)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  change ∫ E, Complex.exp (-(t : ℂ) * (E : ℂ)) ∂ρ = (G t : ℂ)
  simp_rw [e]
  rw [integral_complex_ofReal (f := fun E => Real.exp (-t * E)), he]

end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.measure_of_trace_hankel
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_limit_has_laplace
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_limit_holomorphic
