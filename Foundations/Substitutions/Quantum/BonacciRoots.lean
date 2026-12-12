import Mathlib

/-! Root location for the generalized multinacci polynomials, copied unchanged from the Brauer
section of `GMCFCore_v2.lean`: every root other than the dominant one lies inside the unit circle. -/

namespace RavelGenerated
open scoped BigOperators

noncomputable def generalizedMultinacciBrauerQ
    (m k : ℕ) (β : ℝ) : ℝ :=
  β⁻¹ ^ (k + 1) + (m : ℝ) *
    (∑ j ∈ Finset.range k, β⁻¹ ^ (j + 1))

theorem generalized_multinacci_brauer_q_pos
    (m k : ℕ) (β : ℝ) (hm : 1 ≤ m) (hβ : 1 < β) :
    0 < generalizedMultinacciBrauerQ m k β := by
  unfold generalizedMultinacciBrauerQ
  have hbinv : 0 < β⁻¹ := inv_pos.mpr (by linarith)
  have hp : 0 < β⁻¹ ^ (k + 1) := pow_pos hbinv _
  have hs : 0 ≤ ∑ j ∈ Finset.range k, β⁻¹ ^ (j + 1) := by
    exact Finset.sum_nonneg (fun j hj => le_of_lt (pow_pos hbinv _))
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  positivity

/-- Normalize one inverse-power cancellation before using it inside the
    Brauer quotient algebra.  Keeping this separate prevents exponent-index
    normalization from being mixed with the larger recurrence calculation. -/
theorem generalized_multinacci_mul_inv_pow_succ
    (β : ℝ) (hβ0 : β ≠ 0) (n : ℕ) :
    β * β⁻¹ ^ (n + 1) = β⁻¹ ^ n := by
  rw [pow_succ]
  calc
    β * (β⁻¹ ^ n * β⁻¹) = β⁻¹ ^ n * (β * β⁻¹) := by ring
    _ = β⁻¹ ^ n := by simp [hβ0]

theorem generalized_multinacci_brauer_q_step
    (m k : ℕ) (β : ℝ) (hβ0 : β ≠ 0) :
    generalizedMultinacciBrauerQ m (k + 1) β -
      generalizedMultinacciBrauerQ m k β =
      β⁻¹ ^ (k + 2) * (1 + ((m : ℝ) - 1) * β) := by
  have hshift : β * β⁻¹ ^ (k + 2) = β⁻¹ ^ (k + 1) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      generalized_multinacci_mul_inv_pow_succ β hβ0 (k + 1)
  unfold generalizedMultinacciBrauerQ
  rw [Finset.sum_range_succ]
  have hshift' : β⁻¹ ^ (k + 1) = β * β⁻¹ ^ (k + 2) := hshift.symm
  rw [hshift']
  ring

theorem generalized_multinacci_brauer_q_strictMono
    (m k : ℕ) (β : ℝ) (hm : 1 ≤ m) (hβ : 1 < β) :
    generalizedMultinacciBrauerQ m k β <
      generalizedMultinacciBrauerQ m (k + 1) β := by
  have hβ0 : β ≠ 0 := by linarith
  have hstep := generalized_multinacci_brauer_q_step m k β hβ0
  have hbinv : 0 < β⁻¹ := inv_pos.mpr (by linarith)
  have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfac : 0 < 1 + ((m : ℝ) - 1) * β := by nlinarith
  have hpow : 0 < β⁻¹ ^ (k + 2) := pow_pos hbinv _
  have hdiff : 0 < generalizedMultinacciBrauerQ m (k + 1) β -
      generalizedMultinacciBrauerQ m k β := by
    rw [hstep]
    positivity
  linarith

/-- Synthetic-division recurrence for the Brauer quotient coefficients. -/
theorem generalized_multinacci_brauer_q_recurrence
    (m k : ℕ) (β : ℝ) (hβ0 : β ≠ 0) :
    β * generalizedMultinacciBrauerQ m (k + 1) β -
      generalizedMultinacciBrauerQ m k β = (m : ℝ) := by
  induction k with
  | zero =>
      simp [generalizedMultinacciBrauerQ]
      field_simp [hβ0]
      ring
  | succ k ih =>
      have hs0 := generalized_multinacci_brauer_q_step m k β hβ0
      have hs1 := generalized_multinacci_brauer_q_step m (k + 1) β hβ0
      have hpow : β * β⁻¹ ^ (k + 3) = β⁻¹ ^ (k + 2) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          generalized_multinacci_mul_inv_pow_succ β hβ0 (k + 2)
      have hscaled :
          β * (generalizedMultinacciBrauerQ m (k + 2) β -
            generalizedMultinacciBrauerQ m (k + 1) β) =
          generalizedMultinacciBrauerQ m (k + 1) β -
            generalizedMultinacciBrauerQ m k β := by
        rw [hs1, hs0]
        calc
          β * (β⁻¹ ^ (k + 3) * (1 + ((m : ℝ) - 1) * β)) =
              (β * β⁻¹ ^ (k + 3)) * (1 + ((m : ℝ) - 1) * β) := by ring
          _ = β⁻¹ ^ (k + 2) * (1 + ((m : ℝ) - 1) * β) := by rw [hpow]
      calc
        β * generalizedMultinacciBrauerQ m (k + 2) β -
            generalizedMultinacciBrauerQ m (k + 1) β =
            β * generalizedMultinacciBrauerQ m (k + 1) β -
              generalizedMultinacciBrauerQ m k β := by
                linear_combination hscaled
        _ = (m : ℝ) := ih

theorem generalized_multinacci_brauer_q_zero
    (m : ℕ) (β : ℝ) :
    generalizedMultinacciBrauerQ m 0 β = β⁻¹ := by
  simp [generalizedMultinacciBrauerQ]

/-- Reciprocal form of the generalized-multinacci root equation.  A later
    machine derives this from the ordinary polynomial root relation; keeping
    the form named makes the synthetic-division seam independently checkable. -/
def GeneralizedMultinacciReciprocalRootRelation
    (d m : ℕ) (β : ℝ) : Prop :=
  1 = β⁻¹ ^ d + (m : ℝ) *
    (∑ j ∈ Finset.range (d - 1), β⁻¹ ^ (j + 1))

/-- The selected scaled root equation is exactly the named reciprocal-root
    interface consumed by the Brauer quotient certificate. -/

theorem generalized_multinacci_brauer_q_last
    (d m : ℕ) (β : ℝ) (hd : 1 ≤ d)
    (hrecip : GeneralizedMultinacciReciprocalRootRelation d m β) :
    generalizedMultinacciBrauerQ m (d - 1) β = 1 := by
  unfold GeneralizedMultinacciReciprocalRootRelation at hrecip
  unfold generalizedMultinacciBrauerQ
  have hpow : d - 1 + 1 = d := by omega
  rw [hpow]
  linarith

/-! Enestrom--Kakeya radial engine, specialized to real increasing
    coefficients.  This is the ordered part of Brauer's root-location proof;
    the complex triangle-equality wrapper is kept as a separate machine. -/

theorem finiteDifference_telescopes (a : ℕ → ℝ) (n : ℕ) :
    a 0 + (∑ k ∈ Finset.range n, (a (k + 1) - a k)) = a n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith

theorem real_pow_mono_exponent_of_one_le
    (r : ℝ) (hr : 1 ≤ r) :
    ∀ {a b : ℕ}, a ≤ b → r ^ a ≤ r ^ b := by
  intro a b hab
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      rfl
  | succ b ih =>
      by_cases hle : a ≤ b
      · have hprev := ih hle
        have hr0 : 0 ≤ r := by linarith
        have hp0 : 0 ≤ r ^ b := pow_nonneg hr0 _
        have hstep : r ^ b ≤ r ^ (b + 1) := by
          rw [pow_succ]
          nlinarith
        exact le_trans hprev hstep
      · have ha : a = b + 1 := by omega
        subst a
        rfl

theorem strictIncreasingCoefficient_radialCompression
    (a : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (ha0 : 0 ≤ a 0)
    (hdelta : ∀ k, k < n → 0 ≤ a (k + 1) - a k)
    (hr : 1 ≤ r) :
    a 0 + (∑ k ∈ Finset.range n,
      (a (k + 1) - a k) * r ^ (k + 1)) ≤ a n * r ^ n := by
  have hpow0 : (1 : ℝ) ≤ r ^ n := by
    simpa using (real_pow_mono_exponent_of_one_le r hr (a := 0) (b := n) (by omega))
  have hfirst : a 0 ≤ a 0 * r ^ n := by nlinarith
  have hsum :
      (∑ k ∈ Finset.range n, (a (k + 1) - a k) * r ^ (k + 1)) ≤
      ∑ k ∈ Finset.range n, (a (k + 1) - a k) * r ^ n := by
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hcoeff := hdelta k hklt
    have hp := real_pow_mono_exponent_of_one_le r hr
      (a := k + 1) (b := n) (by omega)
    nlinarith
  have htel := finiteDifference_telescopes a n
  calc
    a 0 + (∑ k ∈ Finset.range n,
      (a (k + 1) - a k) * r ^ (k + 1))
        ≤ a 0 * r ^ n + ∑ k ∈ Finset.range n,
            (a (k + 1) - a k) * r ^ n := by
              exact add_le_add hfirst hsum
    _ = (a 0 + ∑ k ∈ Finset.range n, (a (k + 1) - a k)) * r ^ n := by
      rw [add_mul, Finset.sum_mul]
    _ = a n * r ^ n := by rw [htel]

theorem strictIncreasingCoefficient_excludes_radius_gt_one
    (a : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (han : 0 < a n) (hr : 1 < r)
    (hcompressed : a n * r ^ (n + 1) ≤ a n * r ^ n) : False := by
  have hr0 : 0 < r := by linarith
  have hp : 0 < r ^ n := pow_pos hr0 _
  have hpowlt : r ^ n < r ^ (n + 1) := by
    rw [pow_succ]
    nlinarith
  have hstrict : a n * r ^ n < a n * r ^ (n + 1) :=
    mul_lt_mul_of_pos_left hpowlt han
  exact (not_lt_of_ge hcompressed) hstrict

/-! Exact synthetic factorization engine.  Written recursively so the Lean
    proof follows the same coefficient recurrence that the Q(beta) C++
    machine independently replays. -/

def complexPowerTailSum (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => complexPowerTailSum z n + z ^ (n + 1)

def brauerQuotientEval (q : ℕ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => brauerQuotientEval q z n + q n * z ^ n

theorem brauer_synthetic_partial_factorization
    (q : ℕ → ℂ) (β μ z : ℂ)
    (hq0 : β * q 0 = 1)
    (hrec : ∀ k : ℕ, β * q (k + 1) - q k = μ) :
    ∀ n : ℕ,
      (z - β) * brauerQuotientEval q z (n + 1) =
        q n * z ^ (n + 1) - μ * complexPowerTailSum z n - 1 := by
  intro n
  induction n with
  | zero =>
      simp only [brauerQuotientEval, complexPowerTailSum, pow_zero, mul_one]
      linear_combination -hq0
  | succ n ih =>
      have hrec' : q n - β * q (n + 1) = -μ := by
        linear_combination -(hrec n)
      calc
        (z - β) * brauerQuotientEval q z (n + 2) =
            (z - β) * brauerQuotientEval q z (n + 1) +
              (z - β) * (q (n + 1) * z ^ (n + 1)) := by
                conv_lhs => rw [brauerQuotientEval]
                ring
        _ = (q n * z ^ (n + 1) - μ * complexPowerTailSum z n - 1) +
              (z - β) * (q (n + 1) * z ^ (n + 1)) := by rw [ih]
        _ = q (n + 1) * z ^ (n + 2) +
              (q n - β * q (n + 1)) * z ^ (n + 1) -
              μ * complexPowerTailSum z n - 1 := by
                rw [pow_succ]
                ring
        _ = q (n + 1) * z ^ (n + 2) -
              μ * complexPowerTailSum z (n + 1) - 1 := by
                rw [hrec']
                simp only [complexPowerTailSum]
                ring

theorem brauer_synthetic_factorization
    (q : ℕ → ℂ) (β μ z : ℂ) (n : ℕ)
    (hq0 : β * q 0 = 1)
    (hrec : ∀ k : ℕ, β * q (k + 1) - q k = μ)
    (hlast : q n = 1) :
    (z - β) * brauerQuotientEval q z (n + 1) =
      z ^ (n + 1) - μ * complexPowerTailSum z n - 1 := by
  rw [brauer_synthetic_partial_factorization q β μ z hq0 hrec n, hlast]
  ring

/-! Generic Enestrom--Kakeya wrapper for a positive nondecreasing real
    coefficient sequence.  This proves the closed-unit-disk conclusion; the
    strict unit-circle exclusion is a separate theorem below. -/

def complexCoefficientDeltaSum (a : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, ((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1)

def realCoefficientDeltaWeightedSum (a : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (a (k + 1) - a k) * r ^ (k + 1)

theorem enestrom_telescoping_identity
    (a : ℕ → ℝ) (z : ℂ) : ∀ n : ℕ,
    (1 - z) * brauerQuotientEval (fun k => (a k : ℂ)) z (n + 1) =
      (a 0 : ℂ) + complexCoefficientDeltaSum a z n -
        (a n : ℂ) * z ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
      simp [brauerQuotientEval, complexCoefficientDeltaSum]
      ring
  | succ n ih =>
      calc
        (1 - z) * brauerQuotientEval (fun k => (a k : ℂ)) z (n + 2) =
            (1 - z) * brauerQuotientEval (fun k => (a k : ℂ)) z (n + 1) +
              (1 - z) * ((a (n + 1) : ℂ) * z ^ (n + 1)) := by
                conv_lhs => rw [brauerQuotientEval]
                ring
        _ = ((a 0 : ℂ) + complexCoefficientDeltaSum a z n -
              (a n : ℂ) * z ^ (n + 1)) +
              (1 - z) * ((a (n + 1) : ℂ) * z ^ (n + 1)) := by rw [ih]
        _ = (a 0 : ℂ) + complexCoefficientDeltaSum a z (n + 1) -
              (a (n + 1) : ℂ) * z ^ (n + 2) := by
                simp only [complexCoefficientDeltaSum, Finset.sum_range_succ, pow_succ]
                push_cast
                simp_rw [mul_comm]
                ring

theorem complexCoefficientDelta_norm_le
    (a : ℕ → ℝ) (z : ℂ) (n : ℕ)
    (ha0 : 0 ≤ a 0)
    (hdelta : ∀ k, k < n → 0 ≤ a (k + 1) - a k) :
    ‖(a 0 : ℂ) + complexCoefficientDeltaSum a z n‖ ≤
      a 0 + realCoefficientDeltaWeightedSum a ‖z‖ n := by
  have hsum : ‖complexCoefficientDeltaSum a z n‖ ≤
      ∑ k ∈ Finset.range n,
        ‖((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1)‖ := by
    unfold complexCoefficientDeltaSum
    exact norm_sum_le (Finset.range n)
      (fun k => ((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1))
  have hterm :
      (∑ k ∈ Finset.range n,
        ‖((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1)‖) =
      realCoefficientDeltaWeightedSum a ‖z‖ n := by
    unfold realCoefficientDeltaWeightedSum
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hd := hdelta k hklt
    rw [norm_mul, Complex.norm_of_nonneg hd, norm_pow]
  calc
    ‖(a 0 : ℂ) + complexCoefficientDeltaSum a z n‖
        ≤ ‖(a 0 : ℂ)‖ + ‖complexCoefficientDeltaSum a z n‖ := norm_add_le _ _
    _ ≤ a 0 + ∑ k ∈ Finset.range n,
          ‖((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1)‖ := by
            rw [Complex.norm_of_nonneg ha0]
            gcongr
    _ = a 0 + realCoefficientDeltaWeightedSum a ‖z‖ n := by rw [hterm]

theorem enestrom_root_radial_inequality
    (a : ℕ → ℝ) (z : ℂ) (n : ℕ)
    (ha0 : 0 ≤ a 0) (han : 0 ≤ a n)
    (hdelta : ∀ k, k < n → 0 ≤ a (k + 1) - a k)
    (hroot : brauerQuotientEval (fun k => (a k : ℂ)) z (n + 1) = 0) :
    a n * ‖z‖ ^ (n + 1) ≤
      a 0 + realCoefficientDeltaWeightedSum a ‖z‖ n := by
  have htel := enestrom_telescoping_identity a z n
  rw [hroot, mul_zero] at htel
  have heq :
      (a n : ℂ) * z ^ (n + 1) =
        (a 0 : ℂ) + complexCoefficientDeltaSum a z n := by
    have hzero :
        (a 0 : ℂ) + complexCoefficientDeltaSum a z n -
          (a n : ℂ) * z ^ (n + 1) = 0 := htel.symm
    exact (sub_eq_zero.mp hzero).symm
  calc
    a n * ‖z‖ ^ (n + 1) = ‖(a n : ℂ) * z ^ (n + 1)‖ := by
      rw [norm_mul, Complex.norm_of_nonneg han, norm_pow]
    _ = ‖(a 0 : ℂ) + complexCoefficientDeltaSum a z n‖ := by rw [heq]
    _ ≤ a 0 + realCoefficientDeltaWeightedSum a ‖z‖ n :=
      complexCoefficientDelta_norm_le a z n ha0 hdelta

theorem enestrom_kakeya_closed_unit_disk
    (a : ℕ → ℝ) (z : ℂ) (n : ℕ)
    (ha0 : 0 ≤ a 0) (han : 0 < a n)
    (hdelta : ∀ k, k < n → 0 ≤ a (k + 1) - a k)
    (hroot : brauerQuotientEval (fun k => (a k : ℂ)) z (n + 1) = 0) :
    ‖z‖ ≤ 1 := by
  by_contra hle
  have hr : 1 < ‖z‖ := lt_of_not_ge hle
  have hrad := enestrom_root_radial_inequality a z n ha0 (le_of_lt han) hdelta hroot
  have hcompress := strictIncreasingCoefficient_radialCompression
    a n ‖z‖ ha0 hdelta (le_of_lt hr)
  have hbad : a n * ‖z‖ ^ (n + 1) ≤ a n * ‖z‖ ^ n :=
    le_trans hrad hcompress
  exact strictIncreasingCoefficient_excludes_radius_gt_one a n ‖z‖ han hr hbad


/-! Brauer strictness for the generalized-multinacci family.  The generic
    Enestrom--Kakeya machine above gives a closed unit disk.  The next lemmas
    exclude equality on the unit circle for the actual family polynomial. -/

def generalizedMultinacciComplexPolyEval (n m : ℕ) (z : ℂ) : ℂ :=
  z ^ (n + 1) - (m : ℂ) * complexPowerTailSum z n - 1

theorem complexPowerTailSum_geometric (z : ℂ) : ∀ n : ℕ,
    (z - 1) * complexPowerTailSum z n = z ^ (n + 1) - z := by
  intro n
  induction n with
  | zero =>
      simp [complexPowerTailSum]
  | succ n ih =>
      simp only [complexPowerTailSum]
      rw [mul_add, ih]
      rw [pow_succ]
      ring

theorem generalized_multinacci_sparse_relation_of_root
    (n m : ℕ) (z : ℂ)
    (hroot : generalizedMultinacciComplexPolyEval n m z = 0) :
    z ^ (n + 2) - ((m + 1 : ℕ) : ℂ) * z ^ (n + 1) +
        ((m : ℂ) - 1) * z + 1 = 0 := by
  have htail := complexPowerTailSum_geometric z n
  unfold generalizedMultinacciComplexPolyEval at hroot
  have hmul := congrArg (fun w : ℂ => (z - 1) * w) hroot
  simp only [mul_zero] at hmul
  rw [mul_sub, mul_sub] at hmul
  have hmtail :
      (z - 1) * ((m : ℂ) * complexPowerTailSum z n) =
        (m : ℂ) * (z ^ (n + 1) - z) := by
    calc
      (z - 1) * ((m : ℂ) * complexPowerTailSum z n) =
          (m : ℂ) * ((z - 1) * complexPowerTailSum z n) := by ring
      _ = (m : ℂ) * (z ^ (n + 1) - z) := by rw [htail]
  rw [hmtail] at hmul
  rw [pow_succ] at hmul ⊢
  push_cast at hmul ⊢
  ring_nf at hmul ⊢
  exact hmul

theorem generalized_multinacci_unit_circle_root_forces_one
    (n m : ℕ) (z : ℂ) (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (hroot : generalizedMultinacciComplexPolyEval n m z = 0)
    (hz : ‖z‖ = 1) : z = 1 := by
  have hsparse := generalized_multinacci_sparse_relation_of_root n m z hroot
  have haffine :
      z ^ (n + 1) * (z - ((m + 1 : ℕ) : ℂ)) =
        -(((m : ℂ) - 1) * z + 1) := by
    rw [pow_succ] at hsparse
    push_cast at hsparse ⊢
    linear_combination hsparse
  have hnorm := congrArg norm haffine
  simp only [norm_mul, norm_neg, norm_pow, hz, one_pow, one_mul] at hnorm
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hsq := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at hsq
    norm_num at hsq
    nlinarith
  have hnormsq := congrArg (fun r : ℝ => r ^ 2) hnorm
  have hleft :
      ‖z - ((m + 1 : ℕ) : ℂ)‖ ^ 2 =
        (z.re - (m + 1 : ℕ)) ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, pow_two] using
      (Complex.sq_norm (z - ((m + 1 : ℕ) : ℂ)))
  have hright :
      ‖((m : ℂ) - 1) * z + 1‖ ^ 2 =
        (((m : ℝ) - 1) * z.re + 1) ^ 2 +
          (((m : ℝ) - 1) * z.im) ^ 2 := by
    simpa [Complex.normSq_apply, pow_two] using
      (Complex.sq_norm (((m : ℂ) - 1) * z + 1))
  rw [hleft, hright] at hnormsq
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  push_cast at hnormsq
  have hnormzero :
      (z.re - ((m : ℝ) + 1)) ^ 2 + z.im ^ 2 -
        ((((m : ℝ) - 1) * z.re + 1) ^ 2 + (((m : ℝ) - 1) * z.im) ^ 2) = 0 := by
    linarith [hnormsq]
  have hsphere : z.re ^ 2 + z.im ^ 2 - 1 = 0 := by linarith [hzsq]
  have hfactor : (-4 : ℝ) * (m : ℝ) * (z.re - 1) = 0 := by
    calc
      (-4 : ℝ) * (m : ℝ) * (z.re - 1) =
          (z.re - ((m : ℝ) + 1)) ^ 2 + z.im ^ 2 -
            ((((m : ℝ) - 1) * z.re + 1) ^ 2 + (((m : ℝ) - 1) * z.im) ^ 2) +
            (m : ℝ) * ((m : ℝ) - 2) * (z.re ^ 2 + z.im ^ 2 - 1) := by ring
      _ = 0 := by rw [hnormzero, hsphere]; ring
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmreal
  have hre : z.re = 1 := by
    rcases mul_eq_zero.mp hfactor with hcoef | hre0
    · have hcoef_ne : (-4 : ℝ) * (m : ℝ) ≠ 0 :=
        mul_ne_zero (by norm_num) hmne
      exact (hcoef_ne hcoef).elim
    · linarith
  apply Complex.ext
  · simpa using hre
  · have him : z.im = 0 := by nlinarith [hzsq, hre]
    simpa using him

theorem generalized_multinacci_one_not_root
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    generalizedMultinacciComplexPolyEval n m 1 ≠ 0 := by
  have htail_all : ∀ k : ℕ, complexPowerTailSum (1 : ℂ) k = (k : ℂ) := by
    intro k
    induction k with
    | zero => simp [complexPowerTailSum]
    | succ k ih =>
        rw [complexPowerTailSum, ih]
        simp [Nat.cast_succ]
  have htail : complexPowerTailSum (1 : ℂ) n = (n : ℂ) := htail_all n
  have heval :
      generalizedMultinacciComplexPolyEval n m 1 = -((m * n : ℕ) : ℂ) := by
    unfold generalizedMultinacciComplexPolyEval
    rw [htail]
    push_cast
    ring
  rw [heval]
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))

theorem generalized_multinacci_no_unit_circle_root
    (n m : ℕ) (z : ℂ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hroot : generalizedMultinacciComplexPolyEval n m z = 0) :
    ‖z‖ ≠ 1 := by
  intro hz
  have hz1 := generalized_multinacci_unit_circle_root_forces_one n m z hn hm hroot hz
  subst z
  exact generalized_multinacci_one_not_root n m hn hm hroot


theorem generalized_multinacci_brauer_quotient_root_lt_one
    (d m : ℕ) (β : ℝ) (z : ℂ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hβ : 1 < β)
    (hrecip : GeneralizedMultinacciReciprocalRootRelation d m β)
    (hrootq : brauerQuotientEval
      (fun k => ((generalizedMultinacciBrauerQ m k β : ℝ) : ℂ)) z d = 0) :
    ‖z‖ < 1 := by
  have hβ0 : β ≠ 0 := by linarith
  have hq0 :
      (β : ℂ) * ((generalizedMultinacciBrauerQ m 0 β : ℝ) : ℂ) = 1 := by
    rw [generalized_multinacci_brauer_q_zero]
    simp [hβ0]
  have hqrec : ∀ k : ℕ,
      (β : ℂ) * ((generalizedMultinacciBrauerQ m (k + 1) β : ℝ) : ℂ) -
        ((generalizedMultinacciBrauerQ m k β : ℝ) : ℂ) = (m : ℂ) := by
    intro k
    exact_mod_cast generalized_multinacci_brauer_q_recurrence m k β hβ0
  have hlastR := generalized_multinacci_brauer_q_last d m β (by omega) hrecip
  have hlast : ((generalizedMultinacciBrauerQ m (d - 1) β : ℝ) : ℂ) = 1 := by
    exact_mod_cast hlastR
  have hfac := brauer_synthetic_factorization
    (fun k => ((generalizedMultinacciBrauerQ m k β : ℝ) : ℂ))
    (β : ℂ) (m : ℂ) z (d - 1) hq0 hqrec hlast
  have hdsub : d - 1 + 1 = d := by omega
  rw [hdsub, hrootq, mul_zero] at hfac
  have hpoly : generalizedMultinacciComplexPolyEval (d - 1) m z = 0 := by
    unfold generalizedMultinacciComplexPolyEval
    rw [hdsub]
    exact hfac.symm
  let a : ℕ → ℝ := fun k => generalizedMultinacciBrauerQ m k β
  have ha0 : 0 ≤ a 0 := by
    exact le_of_lt (generalized_multinacci_brauer_q_pos m 0 β hm hβ)
  have han : 0 < a (d - 1) := by
    rw [show a (d - 1) = 1 by simpa [a] using hlastR]
    norm_num
  have hdelta : ∀ k, k < d - 1 → 0 ≤ a (k + 1) - a k := by
    intro k hk
    exact sub_nonneg.mpr (le_of_lt
      (generalized_multinacci_brauer_q_strictMono m k β hm hβ))
  have hclosed : ‖z‖ ≤ 1 := by
    exact enestrom_kakeya_closed_unit_disk a z (d - 1) ha0 han hdelta (by
      simpa [a, hdsub] using hrootq)
  have hne : ‖z‖ ≠ 1 :=
    generalized_multinacci_no_unit_circle_root (d - 1) m z (by omega) hm hpoly
  exact lt_of_le_of_ne hclosed hne

theorem generalized_multinacci_nonperron_root_lt_one
    (d m : ℕ) (β : ℝ) (z : ℂ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hβ : 1 < β)
    (hrecip : GeneralizedMultinacciReciprocalRootRelation d m β)
    (hpoly : generalizedMultinacciComplexPolyEval (d - 1) m z = 0)
    (hne : z ≠ (β : ℂ)) :
    ‖z‖ < 1 := by
  have hβ0 : β ≠ 0 := by linarith
  have hq0 :
      (β : ℂ) * ((generalizedMultinacciBrauerQ m 0 β : ℝ) : ℂ) = 1 := by
    rw [generalized_multinacci_brauer_q_zero]
    simp [hβ0]
  have hqrec : ∀ k : ℕ,
      (β : ℂ) * ((generalizedMultinacciBrauerQ m (k + 1) β : ℝ) : ℂ) -
        ((generalizedMultinacciBrauerQ m k β : ℝ) : ℂ) = (m : ℂ) := by
    intro k
    exact_mod_cast generalized_multinacci_brauer_q_recurrence m k β hβ0
  have hlastR := generalized_multinacci_brauer_q_last d m β (by omega) hrecip
  have hlast : ((generalizedMultinacciBrauerQ m (d - 1) β : ℝ) : ℂ) = 1 := by
    exact_mod_cast hlastR
  have hfac := brauer_synthetic_factorization
    (fun k => ((generalizedMultinacciBrauerQ m k β : ℝ) : ℂ))
    (β : ℂ) (m : ℂ) z (d - 1) hq0 hqrec hlast
  have hdsub : d - 1 + 1 = d := by omega
  have hpoly' := hpoly
  unfold generalizedMultinacciComplexPolyEval at hpoly'
  rw [hdsub] at hpoly'
  rw [hdsub, hpoly'] at hfac
  have hqzero : brauerQuotientEval
      (fun k => ((generalizedMultinacciBrauerQ m k β : ℝ) : ℂ))
      z d = 0 := by
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  exact generalized_multinacci_brauer_quotient_root_lt_one
    d m β z hd hm hβ hrecip hqzero

end RavelGenerated
