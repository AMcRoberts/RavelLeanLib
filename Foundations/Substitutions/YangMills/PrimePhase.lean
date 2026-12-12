import Foundations.Substitutions.YangMills.AdelicPhase

/-! Rational phases and all the primes of the denominator. -/

namespace Foundations.Substitutions.YangMills

theorem phase_eq_iff (x y : ℝ) : phase x = phase y ↔ ∃ n : ℤ, x - y = n := by
  have h : phase x = phase (x-y) * phase y := by rw [← phase_add,sub_add_cancel]
  have nz : phase y ≠ 0 := Complex.exp_ne_zero _
  rw [← phase_eq_one_iff,h]
  exact ⟨fun q => mul_right_cancel₀ nz (by rw [q,one_mul]),fun q => by rw [q,one_mul]⟩

theorem phase_frac {q : ℕ} (hq : q ≠ 0) (a b : ℤ) : phase ((a:ℝ)/q) = phase ((b:ℝ)/q) ↔ (q:ℤ) ∣ a-b := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  rw [phase_eq_iff]
  constructor
  · rintro ⟨n,h⟩
    rw [← sub_div,div_eq_iff hq'] at h
    exact ⟨n,by rw [mul_comm]; exact_mod_cast h⟩
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [← sub_div,div_eq_iff hq',mul_comm]
    exact_mod_cast h

theorem primePow_coprime (N : ℕ) : (N.primeFactors : Set ℕ).Pairwise
    (Function.onFun IsCoprime fun p => ((p ^ N.factorization p : ℕ) : ℤ)) := by
  intro p hp q hq pq
  exact Nat.isCoprime_iff_coprime.mpr (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr pq).pow _ _)

theorem primePow_prod {N : ℕ} (hN : N ≠ 0) : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
  Nat.prod_factorization_pow_eq_self hN

/-- Two phases of denominator `N` agree exactly when they agree at the power of every prime in `N`. -/
theorem phase_primes {N : ℕ} (hN : N ≠ 0) (a b : ℤ) : phase ((a:ℝ)/N) = phase ((b:ℝ)/N) ↔
    ∀ p ∈ N.primeFactors, phase ((a:ℝ)/(p ^ N.factorization p : ℕ)) = phase ((b:ℝ)/(p ^ N.factorization p : ℕ)) := by
  have pos : ∀ p ∈ N.primeFactors, p ^ N.factorization p ≠ 0 := fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [phase_frac hN]
  constructor
  · intro h p hp
    rw [phase_frac (pos p hp)]
    exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd N p)).trans h
  · intro h
    have e : (N:ℤ) = ∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℤ) := by
      rw [← Nat.cast_prod,primePow_prod hN]
    rw [e]
    exact Finset.prod_dvd_of_coprime (primePow_coprime N) fun p hp => (phase_frac (pos p hp) a b).mp (h p hp)

theorem sum_parts {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ) (pos : ∀ i ∈ s, q i ≠ 0)
    (cop : (s : Set ι).Pairwise (Function.onFun IsCoprime fun i => (q i : ℤ))) :
    ∃ (c : ι → ℤ) (m : ℤ), (1:ℝ)/(∏ i ∈ s, q i : ℕ) = (∑ i ∈ s, (c i : ℝ)/q i) + m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,1,by simp⟩
  | insert i s hi ih =>
    obtain ⟨c,m,h⟩ := ih (fun j hj => pos j (Finset.mem_insert_of_mem hj)) (cop.mono (by simp))
    have co : IsCoprime (q i : ℤ) ((∏ j ∈ s, q j : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      exact IsCoprime.prod_right fun j hj => cop (Finset.mem_coe.mpr (Finset.mem_insert_self i s)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj))
        (fun e : i = j => hi (by rw [e]; exact hj))
    obtain ⟨u,v,b⟩ := co
    have b' : (u:ℝ)*q i + v*(∏ j ∈ s, q j : ℕ) = 1 := by exact_mod_cast b
    have n₁ : (q i : ℝ) ≠ 0 := by exact_mod_cast pos i (Finset.mem_insert_self i s)
    have n₂ : ((∏ j ∈ s, q j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun j hj => pos j (Finset.mem_insert_of_mem hj)
    refine ⟨fun j => if j = i then v else u * c j,u*m,?_⟩
    have rest : ∑ j ∈ s, (((if j = i then v else u * c j : ℤ)) : ℝ)/q j = u * ∑ j ∈ s, (c j : ℝ)/q j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (fun e : j = i => hi (by rw [← e]; exact hj))]
      push_cast
      ring
    have first : (1:ℝ)/(∏ j ∈ insert i s, q j : ℕ) = u * (1/(∏ j ∈ s, q j : ℕ)) + v/q i := by
      rw [Finset.prod_insert hi,Nat.cast_mul]
      field_simp
      linarith
    rw [first,Finset.sum_insert hi,rest,h]
    simp only [if_true]
    push_cast
    ring

theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,phase_add,ih]

/-- A phase of denominator `N` is the product over the primes of `N` of phases of prime power denominator. -/
theorem phase_product {N : ℕ} (hN : N ≠ 0) : ∃ c : ℕ → ℤ, ∀ a : ℤ,
    phase ((a:ℝ)/N) = ∏ p ∈ N.primeFactors, phase (((a * c p : ℤ) : ℝ)/(p ^ N.factorization p : ℕ)) := by
  obtain ⟨c,m,h⟩ := sum_parts N.primeFactors (fun p => p ^ N.factorization p)
    (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) (primePow_coprime N)
  rw [primePow_prod hN] at h
  refine ⟨c,fun a => ?_⟩
  rw [← phase_sum]
  have e : (a:ℝ)/N = (∑ p ∈ N.primeFactors, ((a * c p : ℤ) : ℝ)/(p ^ N.factorization p : ℕ)) + ((a*m:ℤ):ℝ) := by
    have : (a:ℝ)/N = a * (1/N) := by ring
    rw [this,h,mul_add,Finset.mul_sum]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e,phase_add,phase_int,mul_one]

end Foundations.Substitutions.YangMills
