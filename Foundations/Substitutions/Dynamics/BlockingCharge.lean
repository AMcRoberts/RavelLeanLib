import Mathlib

/-!
# A conserved charge of the dual (E₁*) blocking

The dual substitution map sends a plaquette `[x, i*]` to the plaquettes `[y, j*]` with `M y = x − Parikh(p)`
for each occurrence `σ(j) = p i s`. If `w M = w` (an eigenvalue-`1` mode of the incidence matrix) and a letter
potential `h` satisfies `h j = h i + w · Parikh(p)` at every occurrence, the charge `Q [x, i*] = w · x + h i` is
exactly conserved: the blocking never coarse-grains the `w`-direction.
-/

namespace PisotSpec.BlockingCharge

variable {n : ℕ}

/-- **Exact conservation of the blocking charge.** -/
theorem charge_conserved (M : Matrix (Fin n) (Fin n) ℤ) (w h : Fin n → ℤ)
    (hw : Matrix.vecMul w M = w) {x y l : Fin n → ℤ} {i j : Fin n}
    (hy : M.mulVec y = x - l) (hh : h j = h i + dotProduct w l) :
    dotProduct w y + h j = dotProduct w x + h i := by
  have key : dotProduct w y = dotProduct w x - dotProduct w l := by
    have := congrArg (dotProduct w) hy
    rw [Matrix.dotProduct_mulVec, hw, dotProduct_sub] at this
    exact this
  rw [key, hh]
  ring

/-- Without an eigenvalue-`1` mode there is no such charge: if `w M = w` forces `w = 0`, the only conserved
linear charge is trivial. -/
theorem no_charge_of_no_unit_eigen (M : Matrix (Fin n) (Fin n) ℤ)
    (hno : ∀ w : Fin n → ℤ, Matrix.vecMul w M = w → w = 0) (w : Fin n → ℤ)
    (hw : Matrix.vecMul w M = w) : w = 0 := hno w hw

end PisotSpec.BlockingCharge
