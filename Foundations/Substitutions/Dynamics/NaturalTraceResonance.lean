import Mathlib

/-!
# Exact trace evolution and an adic resonance channel

The observables are traces of natural linear transport iterates. The cubic
renormalization identity is derived from 2x2 matrix multiplication. The
congruence channel is elementary integer algebra, not a fitted exponent or
an assumption of a physical field equation. It does not assert LCP.
-/
namespace Foundations.Substitutions.Dynamics.NaturalTraceResonance

def traceStep (x : ℤ) : ℤ := x^3-3*x

def traceFlow (initial : ℤ) : ℕ → ℤ
  | 0 => initial
  | k+1 => traceStep (traceFlow initial k)

theorem trace_cube (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (A^3).trace = A.trace^3-3*A.det*A.trace := by
  simp [pow_succ,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

theorem traceStep_difference (u v : ℤ) :
    traceStep u-traceStep v=(u-v)*(u^2+u*v+v^2-3) := by
  unfold traceStep
  ring

theorem traceStep_ge (x : ℤ) (hx : 2 ≤ x) : x ≤ traceStep x := by
  have h : 0 ≤ x*(x-2)*(x+2) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  unfold traceStep
  nlinarith

theorem traceFlow_ge (initial : ℤ) (hi : 2 ≤ initial) (k : ℕ) : initial ≤ traceFlow initial k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact ih.trans (traceStep_ge _ (hi.trans ih))

theorem traceFlow_mod_nine (initial : ℤ) (initialResidue : initial%9=2) (k : ℕ) :
    traceFlow initial k%9=2 := by
  induction k with
  | zero => exact initialResidue
  | succ k ih =>
    let a : ℤ := traceFlow initial k/9
    have hx : traceFlow initial k=2+9*a := by dsimp [a]; omega
    have he : traceStep (traceFlow initial k)=2+9*(9*a+54*a^2+81*a^3) := by
      unfold traceStep
      rw [hx]
      ring
    change traceStep (traceFlow initial k)%9=2
    rw [he]
    omega

def resonanceUnit (u v : ℤ) : ℤ :=
  1+6*(u/9)+6*(v/9)+9*((u/9)^2+(u/9)*(v/9)+(v/9)^2)

theorem resonanceUnit_residue (u v : ℤ) : resonanceUnit u v%3=1 := by
  unfold resonanceUnit
  omega

theorem resonanceUnit_ge_one (u v : ℤ) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    1 ≤ resonanceUnit u v := by
  have ha : 0 ≤ u/9 := Int.ediv_nonneg (by omega) (by norm_num)
  have hb : 0 ≤ v/9 := Int.ediv_nonneg (by omega) (by norm_num)
  unfold resonanceUnit
  nlinarith [sq_nonneg (u/9),sq_nonneg (v/9),mul_nonneg ha hb]

theorem resonance_factor (u v : ℤ) (hu : u%9=2) (hv : v%9=2) :
    u^2+u*v+v^2-3=9*resonanceUnit u v := by
  have eu : u=2+9*(u/9) := by omega
  have ev : v=2+9*(v/9) := by omega
  unfold resonanceUnit
  conv_lhs => rw [eu,ev]
  ring

def unitFlow (u v z : ℤ) : ℕ → ℤ
  | 0 => z
  | k+1 => unitFlow u v z k * resonanceUnit (traceFlow u k) (traceFlow v k)

theorem unitFlow_ge (u v z : ℤ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hz : 0 ≤ z) (k : ℕ) :
    z ≤ unitFlow u v z k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have hf := resonanceUnit_ge_one _ _ (hu.trans (traceFlow_ge u hu k))
      (hv.trans (traceFlow_ge v hv k))
    change z ≤ unitFlow u v z k*resonanceUnit (traceFlow u k) (traceFlow v k)
    nlinarith

theorem trace_difference_exact (u v z : ℤ) (exponent : ℕ)
    (hu : u%9=2) (hv : v%9=2) (initial : u-v=3^exponent*z) (k : ℕ) :
    traceFlow u k-traceFlow v k = 3^(exponent+2*k)*unitFlow u v z k := by
  induction k with
  | zero => simpa [traceFlow,unitFlow] using initial
  | succ k ih =>
    change traceStep (traceFlow u k)-traceStep (traceFlow v k)=_
    rw [traceStep_difference,resonance_factor _ _ (traceFlow_mod_nine u hu k)
      (traceFlow_mod_nine v hv k),ih]
    rw [show exponent+2*(k+1)=exponent+2*k+2 by omega,pow_add]
    simp only [unitFlow]
    ring

theorem unitFlow_residue (u v z : ℤ) (hz : z%3=2) (k : ℕ) :
    unitFlow u v z k%3=2 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    change (unitFlow u v z k*resonanceUnit (traceFlow u k) (traceFlow v k))%3=2
    rw [Int.mul_emod,ih,resonanceUnit_residue]
    norm_num

theorem trace_power_triples (A : Matrix (Fin 2) (Fin 2) ℤ) (det_one : A.det=1) (k : ℕ) :
    (A^(3^k)).trace=traceFlow A.trace k := by
  induction k with
  | zero => simp [traceFlow]
  | succ k ih =>
    have hd : (A^(3^k)).det=1 := by rw [Matrix.det_pow,det_one,one_pow]
    change (A^(3^(k+1))).trace=traceStep (traceFlow A.trace k)
    rw [show (3:ℕ)^(k+1)=3^k*3 from pow_succ _ _,pow_mul,trace_cube,hd,ih]
    simp [traceStep]

/-- An elementary exact valuation certificate: the stated power divides
the difference, and the next power does not. -/
theorem next_power_not_dvd (exponent : ℕ) (z : ℤ) (unit : z%3=2) :
    ¬ (3:ℤ)^(exponent+1) ∣ 3^exponent*z := by
  rintro ⟨w,hw⟩
  have he : (3:ℤ)^exponent*z=3^exponent*(3*w) := by
    rw [hw,pow_succ]
    ring
  have hz : z=3*w := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (3:ℤ) ≠ 0)) he
  rw [hz] at unit
  omega

end Foundations.Substitutions.Dynamics.NaturalTraceResonance
