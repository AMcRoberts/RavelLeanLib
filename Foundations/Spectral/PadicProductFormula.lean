import Foundations.Spectral.PadicCharacter

/-! # The product formula for the fractional-part characters

For a rational `r`, the characters `ψ_p(r)` over the primes dividing its denominator multiply to
`exp(2πi r)`: `r` is its integer part plus the sum of its `p`-adic fractional parts
`{r}_p ∈ ℤ[1/p]` (partial fractions).  This is what makes the characters of the adelic space
`ℝ^n × ∏ ℚ_p^n` that are built from `e(·)` at the real place and `ψ_p(·)` at the places in `P`
trivial on the diagonal lattice of rationals whose denominators lie in `P`. -/
namespace Foundations.Spectral.PadicCharacter

open Complex Real

/-- `ψ_p` of a rational, for any natural `p` (it is `1` unless `p` is prime). -/
noncomputable def psi (p : ℕ) (r : ℚ) : ℂ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    padicChar p (r : ℚ_[p])
  else 1

theorem psi_add (p : ℕ) (r s : ℚ) : psi p (r + s) = psi p r * psi p s := by
  unfold psi
  by_cases h : p.Prime
  · haveI : Fact p.Prime := ⟨h⟩
    simp only [h, dif_pos, Rat.cast_add]
    exact padicChar_add p _ _
  · simp [h]

theorem psi_of_not_dvd (p : ℕ) (hp : p.Prime) {r : ℚ} (h : ¬ p ∣ r.den) : psi p r = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold psi
  simp only [hp, dif_pos]
  exact padicChar_of_norm_le_one p (Padic.norm_rat_le_one h)

theorem psi_div_pow (p : ℕ) (hp : p.Prime) (a : ℤ) (k : ℕ) :
    psi p ((a : ℚ) / (p : ℚ) ^ k) = Complex.exp (2 * π * I * (a : ℂ) / ((p : ℂ) ^ k)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold psi
  simp only [hp, dif_pos]
  have : (((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p]) = (a : ℚ_[p]) / (p : ℚ_[p]) ^ k := by
    push_cast; rfl
  rw [this]
  exact padicChar_div_pow p a k

theorem den_dvd_of_div (a : ℤ) (n : ℕ) (hn : n ≠ 0) : ((a : ℚ) / (n : ℚ)).den ∣ n := by
  have h := Rat.den_dvd a (n : ℤ)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  exact_mod_cast h

/-- **Product formula.**  If `r.den ∣ d` then `∏_{p ∣ d} ψ_p(r) = exp(2πi r)`. -/
theorem prod_psi : ∀ (d : ℕ), d ≠ 0 → ∀ r : ℚ, r.den ∣ d →
    ∏ p ∈ d.primeFactors, psi p r = Complex.exp (2 * π * I * (r : ℂ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd r hr
    by_cases hd1 : d = 1
    · subst hd1
      have hden : r.den = 1 := Nat.dvd_one.1 hr
      have hr' : r = (r.num : ℚ) :=
        ((Rat.den_eq_one_iff r).1 hden).symm
      simp only [Nat.primeFactors_one, Finset.prod_empty]
      rw [hr']
      push_cast
      rw [show (2 * π * I * (r.num : ℂ)) = (r.num : ℂ) * (2 * π * I) by ring]
      exact (Complex.exp_int_mul_two_pi_mul_I r.num).symm
    · set p := d.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime hd1
      obtain ⟨k, d', hnd', hdk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exfalso
          have : p ∣ d := Nat.minFac_dvd d
          rw [hdk, h0, pow_zero, one_mul] at this
          exact hnd' this
        · exact h0
      have hd'0 : d' ≠ 0 := by rintro rfl; simp at hdk; exact hd hdk
      have hlt : d' < d := by
        rw [hdk]
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have hpos : 0 < d' := Nat.pos_of_ne_zero hd'0
        nlinarith
      have hcop : Nat.Coprime (p ^ k) d' :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd')
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
      -- r = a / d with a an integer
      obtain ⟨m, hm⟩ := hr
      have hden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      set a : ℤ := r.num * (m : ℤ) with ha
      have hdpos : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hra : r = (a : ℚ) / (d : ℚ) := by
        have : (d : ℚ) = (r.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
        have hm0 : (m : ℚ) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at this
          exact hdpos this
        rw [this, ha]
        push_cast
        have hrn : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        field_simp
        nth_rewrite 1 [hrn]
        field_simp
      -- partial fractions: a/d = (a u)/d' + (a v)/p^k
      set rq : ℚ := ((a * u : ℤ) : ℚ) / (d' : ℚ) with hrq
      set rp : ℚ := ((a * v : ℤ) : ℚ) / ((p : ℚ) ^ k) with hrp
      have hrsum : r = rp + rq := by
        have huv' : (u : ℚ) * (p : ℚ) ^ k + (v : ℚ) * (d' : ℚ) = 1 := by exact_mod_cast huv
        have hd'q : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'0
        have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
        rw [hra, hrp, hrq, hdk]
        push_cast
        have huv'' : (d' : ℚ) * (v : ℚ) + (p : ℚ) ^ k * (u : ℚ) = 1 := by
          calc
            (d' : ℚ) * (v : ℚ) + (p : ℚ) ^ k * (u : ℚ)
                = (u : ℚ) * (p : ℚ) ^ k + (v : ℚ) * (d' : ℚ) := by ring
            _ = 1 := huv'
        field_simp
        rw [huv'']
        ring
      have hrqden : rq.den ∣ d' := den_dvd_of_div (a * u) d' hd'0
      have hrpden : rp.den ∣ p ^ k := by
        have := den_dvd_of_div (a * v) (p ^ k) (pow_ne_zero _ hp.ne_zero)
        simpa [hrp] using this
      have hfac : d.primeFactors = insert p d'.primeFactors := by
        rw [hdk, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hd'0,
          Nat.primeFactors_prime_pow (by omega) hp, Finset.singleton_union]
      have hnotmem : p ∉ d'.primeFactors := by
        intro h
        exact hnd' (Nat.dvd_of_mem_primeFactors h)
      rw [hfac, Finset.prod_insert hnotmem]
      -- the factor at p
      have hpfac : psi p r = Complex.exp (2 * π * I * (rp : ℂ)) := by
        rw [hrsum, psi_add]
        have h1 : psi p rq = 1 := by
          apply psi_of_not_dvd p hp
          intro hdvd
          exact hnd' (dvd_trans hdvd hrqden)
        rw [h1, mul_one, hrp]
        rw [psi_div_pow p hp (a * v) k]
        congr 1
        push_cast
        ring
      -- the factors at the other primes
      have hqfac : ∀ q ∈ d'.primeFactors, psi q r = psi q rq := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqne : q ≠ p := by
          intro h; rw [h] at hq; exact hnotmem hq
        rw [hrsum, psi_add]
        have : psi q rp = 1 := by
          apply psi_of_not_dvd q hqp
          intro hdvd
          have := dvd_trans hdvd hrpden
          have hqpk : q ∣ p := hqp.dvd_of_dvd_pow this
          exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).1 hqpk)
        rw [this, one_mul]
      rw [Finset.prod_congr rfl hqfac, hpfac, ih d' hlt hd'0 rq hrqden, ← Complex.exp_add, hrsum]
      push_cast
      congr 1
      ring

end Foundations.Spectral.PadicCharacter
