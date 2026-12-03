import Mathlib

/-! # Inflation is Frobenius on twisted transfers at aligned torsion

Alpöge's coarse-multiplicity keys (`CoarseMultiplicity/KeyMinorDvd.lean`, hypothesis `hMN`, supplied there by
`frobCong`) need an entrywise Frobenius congruence `M_{ba}^{p^e} ≡ N′_{ba} (mod p)` between two matrices. For a
substitution this congruence is native. Choose a prime `p` and a character `χ` of the length module `Λ` that is trivial
on `(β − p)Λ` (e.g. `χ` factors through `Λ/𝔮Λ` for a prime `𝔮 ∣ (β − p)`; for unimodular `β`, `𝔮 ∤ p` since
`f(p) ≡ f(0) = ±1 (mod p)`). Then inflation acts on the values of `χ` as Frobenius:

* `char_frobenius_of_ker`: `χ(φ λ) = χ(λ)^p` (`φ` = multiplication by `β` on `Λ`);
* `char_frobenius_iterate`: `χ(φ^[n] λ) = χ(λ)^{p^n}`;
* `exists_sum_pow_prime_pow_eq`: `(Σ x_i)^{p^n} = Σ x_i^{p^n} + p·r`;
* `twisted_entry_frobenius`: a twisted transfer entry `Σ_{occurrences} χ(prefix)` raised to `p^n` is congruent mod `p`
  to the same entry for the inflated character `χ ∘ φ^[n]`.

So the twisted cocycle runs along the Frobenius orbit `χ, χ∘β, χ∘β², …`, which is the cyclic position structure
(`sigPow`) of Alpöge's keys, with `M = A_χ`, `N′ = A_{χ∘β^e}`.
-/

namespace Foundations.Substitutions.Dynamics.NativeFrobenius

open Finset

/-- **Sums and `p^n`-th powers.** `(Σ x_i)^{p^n} ≡ Σ x_i^{p^n} (mod p)`. -/
theorem exists_sum_pow_prime_pow_eq {R ι : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (n : ℕ)
    (s : Finset ι) (x : ι → R) : ∃ r, (∑ i ∈ s, x i) ^ p ^ n = ∑ i ∈ s, x i ^ p ^ n + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp [zero_pow (pow_ne_zero n hp.ne_zero)]
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := exists_add_pow_prime_pow_eq hp (x a) (∑ i ∈ s, x i) n
    refine ⟨x a * (∑ i ∈ s, x i) * r' + r, ?_⟩
    rw [sum_insert ha, sum_insert ha, hr', hr]
    ring

variable {Λ R : Type*} [AddCommGroup Λ]

/-- **Inflation acts as Frobenius on the character values.** -/
theorem char_frobenius_of_ker [CommMonoid R] (χ : Multiplicative Λ →* R) (φ : Λ →+ Λ) (p : ℕ)
    (hker : ∀ l, χ (Multiplicative.ofAdd (φ l - p • l)) = 1) (l : Λ) :
    χ (Multiplicative.ofAdd (φ l)) = χ (Multiplicative.ofAdd l) ^ p := by
  have h : φ l = (φ l - p • l) + p • l := by abel
  rw [h, ofAdd_add, map_mul, hker, one_mul, ofAdd_nsmul, map_pow]

/-- Iterated inflation acts as the iterated Frobenius. -/
theorem char_frobenius_iterate [CommMonoid R] (χ : Multiplicative Λ →* R) (φ : Λ →+ Λ) (p : ℕ)
    (hker : ∀ l, χ (Multiplicative.ofAdd (φ l - p • l)) = 1) (n : ℕ) (l : Λ) :
    χ (Multiplicative.ofAdd (φ^[n] l)) = χ (Multiplicative.ofAdd l) ^ p ^ n := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', char_frobenius_of_ker χ φ p hker, ih, ← pow_mul, pow_succ]

/-- **Native `frobCong`.** A twisted transfer entry (sum over occurrences of the character of their prefixes), raised
to `p^n`, is congruent mod `p` to the entry for the inflated character. -/
theorem twisted_entry_frobenius [CommRing R] {ι : Type*} {p : ℕ} (hp : p.Prime) (χ : Multiplicative Λ →* R)
    (φ : Λ →+ Λ) (hker : ∀ l, χ (Multiplicative.ofAdd (φ l - p • l)) = 1) (s : Finset ι) (pre : ι → Λ) (n : ℕ) :
    ∃ r, (∑ i ∈ s, χ (Multiplicative.ofAdd (pre i))) ^ p ^ n =
      ∑ i ∈ s, χ (Multiplicative.ofAdd (φ^[n] (pre i))) + p * r := by
  obtain ⟨r, hr⟩ := exists_sum_pow_prime_pow_eq hp n s fun i => χ (Multiplicative.ofAdd (pre i))
  refine ⟨r, ?_⟩
  rw [hr]
  congr 1
  exact sum_congr rfl fun i _ => (char_frobenius_iterate χ φ p hker n (pre i)).symm

/-- Alpöge's 2×2 Frobenius minor (`key_minor_dvd`, re-proved): in a half frame (`w² = p`, transverse coordinates of
`u, u′` divisible by `w`), an entrywise Frobenius congruence `M^{p^e} ≡ N′ (mod p)` makes the minor divisible by `w`. -/
theorem key_minor_dvd {A : Type*} [CommRing A] (p : ℕ) (w : A) (hw : w ^ 2 = (p : A)) (k e : ℕ)
    (u u' : Fin (k + 1) → A) (M N' : Fin (k + 1) → Fin (k + 1) → A)
    (hMN : ∀ b a, ∃ T, M b a ^ (p ^ e) = N' b a + p * T)
    (hu : ∀ b, b ≠ 0 → w ∣ u b) (hu' : ∀ b, b ≠ 0 → w ∣ u' b) (c : Fin (k + 1)) :
    w ∣ (∑ b, u' b * N' b c) * (∑ b, u b * M b 0) ^ (p ^ e) -
      (∑ b, u' b * N' b 0) * (∑ b, u b * M b c) ^ (p ^ e) := by
  apply (Ideal.Quotient.eq_zero_iff_dvd w _).mp
  set φ := Ideal.Quotient.mk (Ideal.span {w}) with hφ
  have hw0 : φ w = 0 := (Ideal.Quotient.eq_zero_iff_dvd w w).mpr dvd_rfl
  have hp0 : φ (p : A) = 0 := by rw [← hw, map_pow, hw0, zero_pow two_ne_zero]
  have hrow : ∀ (x : Fin (k + 1) → A) (Q : Fin (k + 1) → Fin (k + 1) → A), (∀ b, b ≠ 0 → w ∣ x b) →
      ∀ a, φ (∑ b, x b * Q b a) = φ (x 0) * φ (Q 0 a) := by
    intro x Q hx a
    have hz : ∀ i : Fin k, φ (x i.succ) = 0 := fun i =>
      (Ideal.Quotient.eq_zero_iff_dvd w _).mpr (hx _ (Fin.succ_ne_zero _))
    rw [map_sum, Fin.sum_univ_succ, map_mul]
    simp [hz]
  have hpow : ∀ a, φ (M 0 a) ^ (p ^ e) = φ (N' 0 a) := by
    intro a
    obtain ⟨T, hT⟩ := hMN 0 a
    rw [← map_pow, hT, map_add, map_mul, hp0, zero_mul, add_zero]
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hrow u' N' hu' c, hrow u M hu 0, hrow u' N' hu' 0,
    hrow u M hu c, mul_pow, mul_pow, hpow 0, hpow c]
  ring

/-- **Native coarse multiplicity.** For the twisted transfers `M = A_χ`, `N′ = A_{χ∘φ^e}` of an occurrence structure
(entries `Σ_{i ∈ occ b a} χ(prefix i)`), with `χ` trivial on `(φ − p)Λ`, Alpöge's Frobenius minor vanishes mod `w` for
all half-frame vectors: the hypothesis `hMN` is supplied by inflation acting as Frobenius. -/
theorem native_key_minor_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (w : A) (hw : w ^ 2 = (p : A))
    (k e : ℕ) {ι : Type*} (occ : Fin (k + 1) → Fin (k + 1) → Finset ι) (pre : ι → Λ)
    (χ : Multiplicative Λ →* A) (φ : Λ →+ Λ) (hker : ∀ l, χ (Multiplicative.ofAdd (φ l - p • l)) = 1)
    (u u' : Fin (k + 1) → A) (hu : ∀ b, b ≠ 0 → w ∣ u b) (hu' : ∀ b, b ≠ 0 → w ∣ u' b) (c : Fin (k + 1)) :
    let M : Fin (k + 1) → Fin (k + 1) → A := fun b a => ∑ i ∈ occ b a, χ (Multiplicative.ofAdd (pre i))
    let N' : Fin (k + 1) → Fin (k + 1) → A :=
      fun b a => ∑ i ∈ occ b a, χ (Multiplicative.ofAdd (φ^[e] (pre i)))
    w ∣ (∑ b, u' b * N' b c) * (∑ b, u b * M b 0) ^ (p ^ e) -
      (∑ b, u' b * N' b 0) * (∑ b, u b * M b c) ^ (p ^ e) := by
  intro M N'
  refine key_minor_dvd p w hw k e u u' M N' (fun b a => ?_) hu hu' c
  obtain ⟨r, hr⟩ := twisted_entry_frobenius hp χ φ hker (occ b a) pre e
  exact ⟨r, hr⟩

end Foundations.Substitutions.Dynamics.NativeFrobenius
