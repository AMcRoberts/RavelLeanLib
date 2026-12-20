/- Ravel Project, various models
The scalar old-germ eigenvalue calculation in dgs:arithmetic.
References in docs/AbelianSurfaces.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Open

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
noncomputable section
variable {K : Type} [Field K]

/-- Both toric ranks can use the same excluded divisor. The parameters
below are scaled by t to clear the denominators of the root readings. -/
def regular (q t : K) : Prop :=
  t ≠ 0 ∧ t^2 ≠ 1 ∧ t^2 ≠ q^2 ∧ t^4 ≠ q^2 ∧ t^4 ≠ 1 ∧ t^4 ≠ (q^2)⁻¹

omit [Field K] in
theorem distinct4 {a b c d : K} (h : a ≠ b) (i : a ≠ c) (j : a ≠ d)
    (k : b ≠ c) (l : b ≠ d) (m : c ≠ d) :
    Function.Injective (![a,b,c,d] : Fin 4 → K) := by
  intro u v e
  fin_cases u <;> fin_cases v <;> first | rfl | (simp at e; grind)

theorem toric_one {t q : K} (nq : q ≠ 0) (diff : q^2 ≠ 1) (good : regular q t) :
    Function.Injective (roots t (t*q) (t^2) q) := by
  obtain ⟨nt,one,two,four,_,_⟩ := good
  have tt := pow_ne_zero 2 nt
  have qq := pow_ne_zero 2 nq
  refine roots_injective nt (mul_ne_zero nt nq) tt nq (by ring)
    (distinct4 ?_ ?_ two ?_ ?_ ?_)
  · intro e
    rw [mul_pow] at e
    exact diff (mul_left_cancel₀ tt (e.symm.trans (mul_one _).symm))
  · intro e
    rw [pow_two (t^2)] at e
    exact one (mul_left_cancel₀ tt (e.symm.trans (mul_one _).symm))
  · intro e
    rw [mul_pow,pow_two (t^2)] at e
    exact two (mul_left_cancel₀ tt e.symm)
  · intro e
    rw [mul_pow] at e
    exact one (mul_right_cancel₀ qq (e.trans (one_mul _).symm))
  · exact fun e => four (by rw [show t^4=(t^2)^2 by ring,e])

theorem toric_two {t q : K} (nq : q ≠ 0) (diff : q^2 ≠ 1) (good : regular q t) :
    Function.Injective (roots (t^2) q 1 (q*t^2)) := by
  obtain ⟨nt,_,_,four,one,inv⟩ := good
  have tt := pow_ne_zero 2 nt
  have qq := pow_ne_zero 2 nq
  refine roots_injective tt nq one_ne_zero (mul_ne_zero nq tt) (by ring) ?_
  rw [one_pow,mul_pow,← pow_mul,show 2*2 = (4:ℕ) by decide]
  refine distinct4 four one ?_ diff ?_ ?_
  · intro e
    exact diff (mul_right_cancel₀ (pow_ne_zero 4 nt) (e.symm.trans (one_mul _).symm))
  · intro e
    exact one (mul_left_cancel₀ qq (e.symm.trans (mul_one _).symm))
  · intro e
    apply inv
    exact mul_left_cancel₀ qq (e.symm.trans (mul_inv_cancel₀ qq).symm)

open MvPolynomial
variable {L : Type} [CharZero K]

def avoid (q : K) (t : MvPolynomial (L × Fin 4) K) :=
  t * (t^2 - 1) * (t^2 - C (q^2)) * (t^4 - C (q^2)) *
    (t^4 - 1) * (t^4 - C ((q^2)⁻¹))

theorem avoid_nonzero (q : K) (nq : q ≠ 0) (l : L) :
    avoid q (X (l,0) : MvPolynomial (L × Fin 4) K) ≠ 0 := by
  have ne {n : ℕ} (hn : 0 < n) {b : K} (hb : b ≠ 0) :
      (X (l,0) : MvPolynomial (L × Fin 4) K)^n - C b ≠ 0 := by
    intro eq
    have e := congrArg (eval (fun _ => (0:K))) eq
    simp [hn.ne',hb] at e
  have t := ne (by decide : 0 < 2) (pow_ne_zero 2 nq)
  have u := ne (by decide : 0 < 4) (pow_ne_zero 2 nq)
  have v := ne (by decide : 0 < 4) (inv_ne_zero (pow_ne_zero 2 nq))
  have s := ne (by decide : 0 < 2) (one_ne_zero : (1:K) ≠ 0)
  have r := ne (by decide : 0 < 4) (one_ne_zero : (1:K) ≠ 0)
  simp only [map_one] at s r
  simp only [avoid,mul_ne_zero_iff]
  exact ⟨⟨⟨⟨⟨X_ne_zero _,s⟩,t⟩,u⟩,r⟩,v⟩

def planeFactor (l : L) : MvPolynomial (L × Fin 4) K :=
  X (l,1) * X (l,2) * X (l,3) * (X (l,1)*X (l,3) - X (l,2)^2)

theorem planeFactor_nonzero (l : L) : (planeFactor l : MvPolynomial (L × Fin 4) K) ≠ 0 := by
  intro h
  have e := congrArg (eval (fun i : L × Fin 4 => if i.2 = 3 then (2:K) else 1)) h
  norm_num [planeFactor,show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide] at e

/-- The two toric tests and the high planes work simultaneously away
from any nonzero extra polynomial constraint. This is the polynomial
coordinate calculation, not an assertion that such coordinates are free
on a given deformation space. -/
theorem toric_grid [Fintype L] (q : L → K) (nq : ∀ l, q l ≠ 0)
    (allowed : L × Fin 4 → Set K) (rich : ∀ i, (allowed i).Infinite)
    (d : MvPolynomial (L × Fin 4) K) (nz : d ≠ 0) :
    ∃ x ∈ Set.pi Set.univ allowed, eval x d ≠ 0 ∧ ∀ l : L,
      regular (q l) (x (l,0)) ∧
      x (l,1) * x (l,2) * x (l,3) * (x (l,1) * x (l,3) - x (l,2)^2) ≠ 0 := by
  classical
  let P : MvPolynomial (L × Fin 4) K :=
    d * ∏ l, avoid (q l) (X (l,0)) * planeFactor l
  have good : P ≠ 0 := mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr
    fun l _ => mul_ne_zero (avoid_nonzero _ (nq l) l) (planeFactor_nonzero l))
  have ex : ∃ x ∈ Set.pi Set.univ allowed, eval x P ≠ 0 := by
    by_contra! bad
    exact good (MvPolynomial.funext_set allowed rich (fun x hx => by rw [bad x hx,map_zero]))
  obtain ⟨x,hx,h⟩ := ex
  simp only [P,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at h
  refine ⟨x,hx,h.1,fun l => ?_⟩
  obtain ⟨a,b⟩ := h.2 l (Finset.mem_univ _)
  simp only [avoid,map_mul,map_pow,map_sub,eval_X,eval_C,map_one,mul_ne_zero_iff,
    sub_ne_zero] at a
  refine ⟨⟨a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2,a.1.1.2,a.1.2,a.2⟩,?_⟩
  simpa only [planeFactor,map_mul,map_sub,map_pow,eval_X] using b

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
