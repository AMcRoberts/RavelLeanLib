/- Ravel Project, various models
Independent filtration directions in the scalar-endomorphism argument.
See docs/AbelianSurfaces.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiveDirections

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open MvPolynomial
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [Fintype L]

def openFactor (l : L) : MvPolynomial (L × Fin 3) K :=
  X (l,0) * X (l,1) * X (l,2) * (X (l,0)*X (l,2) - X (l,1)^2)

omit [Fintype L] in
theorem openFactor_nonzero (l : L) : (openFactor l : MvPolynomial (L × Fin 3) K) ≠ 0 := by
  intro h
  have e := congrArg (eval (fun i : L × Fin 3 => (![1,1,2] : Fin 3 → K) i.2)) h
  have ev : (![1,1,2] : Fin 3 → K) 2 = 2 := rfl
  norm_num [openFactor,ev] at e

/-- Arbitrary nonzero polynomial restrictions can be avoided at the
same time as all bad filtration directions, even on a grid with a
different infinite set for each coordinate. -/
theorem simultaneous_open (allowed : L × Fin 3 → Set K) (rich : ∀ i, (allowed i).Infinite)
    (d : MvPolynomial (L × Fin 3) K) (nz : d ≠ 0) :
    ∃ x ∈ Set.pi Set.univ allowed, eval x d ≠ 0 ∧
      ∀ l : L, x (l,0) * x (l,1) * x (l,2) * (x (l,0)*x (l,2)-x (l,1)^2) ≠ 0 := by
  classical
  let p : MvPolynomial (L × Fin 3) K := d * ∏ l, openFactor l
  have good : p ≠ 0 := mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr
    fun l _ => openFactor_nonzero l)
  have ex : ∃ x ∈ Set.pi Set.univ allowed, eval x p ≠ 0 := by
    by_contra! bad
    apply good
    exact MvPolynomial.funext_set allowed rich (fun x hx => by rw [bad x hx,map_zero])
  obtain ⟨x,hx,h⟩ := ex
  simp only [p,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at h
  refine ⟨x,hx,h.1,fun l => ?_⟩
  simpa only [openFactor,map_mul,map_sub,map_pow,eval_X] using h.2 l (Finset.mem_univ _)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
