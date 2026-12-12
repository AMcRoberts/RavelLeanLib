import Mathlib

/-! Phases of superpositions and the primes.

A rational phase is the product of phases whose denominators are the coprime parts of its
denominator. Two terms of a superposition interfere as equals exactly when their phases agree in
every part. A superposition over a ring of residues is the product of superpositions over the parts. -/

namespace Foundations.Substitutions.YangMills

/-- The phase of a number. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*x)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_int (n : ℤ) : phase n = 1 := by
  rw [phase]
  have := Complex.exp_int_mul_two_pi_mul_I n
  rw [← this]
  congr 1
  push_cast
  ring

/-- A phase of denominator `m n` is a phase of denominator `n` times one of denominator `m`. -/
theorem phase_split {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (u v a : ℤ) (bezout : u*m + v*n = 1) :
    phase ((a:ℝ)/(m*n)) = phase ((a*u:ℤ)/(n:ℝ)) * phase ((a*v:ℤ)/(m:ℝ)) := by
  rw [← phase_add]
  congr 1
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have b : (u:ℝ)*m + v*n = 1 := by exact_mod_cast bezout
  push_cast
  field_simp
  linear_combination (-(a:ℝ)) * b

theorem phase_eq_one_iff (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    have t : (2*Real.pi*Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have : (x : ℂ) = n := mul_left_cancel₀ t (by rw [h]; ring)
    exact_mod_cast this
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast; ring⟩

/-- Two phases of denominator `m n` agree exactly when they agree in both parts. -/
theorem phase_parts {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (u v a b : ℤ) (bezout : u*m + v*n = 1) :
    (∃ k : ℤ, ((a-b:ℤ):ℝ)/(m*n) = k) ↔
      (∃ k : ℤ, (((a-b)*u:ℤ):ℝ)/n = k) ∧ ∃ k : ℤ, (((a-b)*v:ℤ):ℝ)/m = k := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  constructor
  · rintro ⟨k,h⟩
    have e : ((a-b:ℤ):ℝ) = k*(m*n) := by rw [div_eq_iff (mul_ne_zero hm' hn')] at h; exact h
    refine ⟨⟨k*m*u,?_⟩,k*n*v,?_⟩
    · rw [div_eq_iff hn',Int.cast_mul,e]; push_cast; ring
    · rw [div_eq_iff hm',Int.cast_mul,e]; push_cast; ring
  · rintro ⟨⟨k,h⟩,l,h'⟩
    rw [div_eq_iff hn'] at h
    rw [div_eq_iff hm'] at h'
    have b' : (u:ℝ)*m + v*n = 1 := by exact_mod_cast bezout
    refine ⟨k+l,?_⟩
    rw [div_eq_iff (mul_ne_zero hm' hn')]
    push_cast at h h' ⊢
    linear_combination m*h + n*h' - ((a:ℝ)-b)*b'

end Foundations.Substitutions.YangMills
