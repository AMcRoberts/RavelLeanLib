import Mathlib

/-!
# Equitable quotients lift eigenvectors

If a map `π : V → W` is *equitable* for a matrix `A` (the total weight from a vertex `v` into the
fibre over `w` depends only on `π v`, and equals `Q (π v) w`), then every eigenvector `y` of the
quotient matrix `Q` lifts to the eigenvector `y ∘ π` of `A` with the same eigenvalue.  This is the
structural reason the coarsest equitable quotient printed by the stream carries the Perron root
of the graph.
-/

namespace Foundations.Substitutions

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]

theorem equitable_lift (A : Matrix V V ℚ) (Q : Matrix W W ℚ) (π : V → W)
    (h : ∀ v w, ∑ v', (if π v' = w then A v v' else 0) = Q (π v) w)
    (y : W → ℚ) (l : ℚ) (hy : Q.mulVec y = l • y) :
    A.mulVec (y ∘ π) = l • (y ∘ π) := by
  funext v
  have step : ∀ v', A v v' * y (π v') = ∑ w, (if π v' = w then A v v' else 0) * y w := by
    intro v'
    simp [Finset.sum_ite_eq]
  have e1 : (A.mulVec (y ∘ π)) v = ∑ w, Q (π v) w * y w := by
    simp only [Matrix.mulVec, dotProduct, Function.comp]
    calc ∑ v', A v v' * y (π v')
        = ∑ v', ∑ w, (if π v' = w then A v v' else 0) * y w := Finset.sum_congr rfl fun v' _ => step v'
      _ = ∑ w, ∑ v', (if π v' = w then A v v' else 0) * y w := Finset.sum_comm
      _ = ∑ w, (∑ v', (if π v' = w then A v v' else 0)) * y w := by
          simp only [Finset.sum_mul]
      _ = ∑ w, Q (π v) w * y w := Finset.sum_congr rfl fun w _ => by rw [h v w]
  rw [e1]
  have := congrFun hy (π v)
  simpa [Matrix.mulVec, dotProduct] using this

end Foundations.Substitutions

#print axioms Foundations.Substitutions.equitable_lift
