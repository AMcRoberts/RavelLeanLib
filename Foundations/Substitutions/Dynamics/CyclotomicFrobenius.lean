import Mathlib

/-! # Native Frobenius congruence for twisted transfer entries

Alpöge's archive amplifies multiplicity (`step1`, `key_minor_dvd`) from a Frobenius congruence `M^{∘p^e} ≡ N′ (mod p)`
between two frames; there it comes from Witt Frobenius. For the twisted transfer matrices of a substitution, an entry is
an integer combination of character values `Σ c_k ζ^k`, and raising it to the `ℓ^e` reduces mod `ℓ` to the same entry
twisted by `χ^{ℓ^e}`: `(Σ c_k ζ^k)^{ℓ^e} ≡ Σ c_k ζ^{ℓ^e k} (mod ℓ)`. This holds in every commutative ring, for every prime
`ℓ`, with no selected place. -/

namespace Foundations.Substitutions.Dynamics.CyclotomicFrobenius

variable {A : Type*} [CommRing A]

/-- `(Σ aᵢ)^{ℓ^e} ≡ Σ aᵢ^{ℓ^e} (mod ℓ)` in any commutative ring. -/
theorem sum_pow_prime_pow_dvd (ℓ : ℕ) (hℓ : ℓ.Prime) (e : ℕ) {ι : Type*} (s : Finset ι) (a : ι → A) :
    (ℓ : A) ∣ (∑ i ∈ s, a i) ^ (ℓ ^ e) - ∑ i ∈ s, a i ^ (ℓ ^ e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_pos hℓ.pos e).ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨t, ht⟩ := exists_add_pow_prime_pow_eq hℓ (a i) (∑ j ∈ s, a j) e
    obtain ⟨u, hu⟩ := ih
    refine ⟨a i * (∑ j ∈ s, a j) * t + u, ?_⟩
    have h2 : (∑ j ∈ s, a j) ^ (ℓ ^ e) = ∑ j ∈ s, a j ^ (ℓ ^ e) + ℓ * u := by rw [← hu]; ring
    rw [ht, h2]; ring

/-- Fermat for integers, iterated: `ℓ ∣ c^{ℓ^e} − c`. -/
theorem int_pow_prime_pow_sub_dvd (ℓ : ℕ) (hℓ : ℓ.Prime) (e : ℕ) (c : ℤ) : (ℓ : ℤ) ∣ c ^ (ℓ ^ e) - c := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow, sub_self]

/-- **Native Frobenius congruence.** For integers `c_i`, exponents `k_i` and any `ζ ∈ A`,
`(Σ c_i ζ^{k_i})^{ℓ^e} ≡ Σ c_i ζ^{ℓ^e k_i} (mod ℓ)`. Applied to twisted transfer entries (ζ a root of unity, `ζ^{k}` the
character value of an offset), the `ℓ^e`-th power of the `χ`-twisted entry is the `χ^{ℓ^e}`-twisted entry mod `ℓ`. -/
theorem cyc_frob (ℓ : ℕ) (hℓ : ℓ.Prime) (e : ℕ) (ζ : A) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (k : ι → ℕ) :
    (ℓ : A) ∣ (∑ i ∈ s, (c i : A) * ζ ^ k i) ^ (ℓ ^ e) - ∑ i ∈ s, (c i : A) * ζ ^ (ℓ ^ e * k i) := by
  have h1 := sum_pow_prime_pow_dvd ℓ hℓ e s (fun i => (c i : A) * ζ ^ k i)
  have h2 : (ℓ : A) ∣ ∑ i ∈ s, ((c i : A) * ζ ^ k i) ^ (ℓ ^ e) - ∑ i ∈ s, (c i : A) * ζ ^ (ℓ ^ e * k i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨t, ht⟩ := int_pow_prime_pow_sub_dvd ℓ hℓ e (c i)
    refine ⟨(t : A) * ζ ^ (ℓ ^ e * k i), ?_⟩
    have hc : ((c i : A)) ^ (ℓ ^ e) = (c i : A) + (ℓ : A) * (t : A) := by
      have := congrArg (fun z : ℤ => (z : A)) ht
      push_cast at this
      linear_combination this
    rw [mul_pow, hc, ← pow_mul, mul_comm (k i) (ℓ ^ e)]
    ring
  have := dvd_add h1 h2
  rwa [show (∑ i ∈ s, (c i : A) * ζ ^ k i) ^ ℓ ^ e - ∑ i ∈ s, ((c i : A) * ζ ^ k i) ^ ℓ ^ e +
      (∑ i ∈ s, ((c i : A) * ζ ^ k i) ^ ℓ ^ e - ∑ i ∈ s, (c i : A) * ζ ^ (ℓ ^ e * k i)) =
      (∑ i ∈ s, (c i : A) * ζ ^ k i) ^ ℓ ^ e - ∑ i ∈ s, (c i : A) * ζ ^ (ℓ ^ e * k i) by ring] at this

end Foundations.Substitutions.Dynamics.CyclotomicFrobenius
