import Foundations.Substitutions.Dynamics.RareJointZero

/-! Localizing the slow zero at supertile boundaries of one placed row.

Boundaries of opposite arms are a fixed fraction of a supertile apart unless
they are a common cut. Hence every interval between boundary events is longer
than any fixed return time, and the zero of the slow count can be moved to the
start of its interval without changing the ancestor pair. -/

namespace PisotSpec.BoundaryLocalization

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero

variable {n : ℕ}

/-- No cut of the first range equals a placed cut of the second range. -/
def Apart (sigma : Subst n) (d : ℕ) (root : Fin n) (N : Fin n → ℤ) (m i₀ j₀ Λ : ℕ) : Prop :=
  ∀ s s', s ≤ Λ → s' ≤ Λ → cut (sigma.iter (d+m) root) (i₀+s) ≠
    cut (sigma.iter (d+m) root) (j₀+s') + (sigma.mat^m) *ᵥ N

set_option maxHeartbeats 2000000 in
/-- Exact resets: a boundary of the first arm removes its finished letter from
the ancestor difference, a boundary of the second arm adds its letter. -/
theorem resets (V : List (Fin n)) (u : Fin n → ℤ) (p r : ℕ) (hp : p < V.length) (hr : r < V.length) :
    cut V r + u - cut V (p+1) = cut V r + u - cut V p - Pi.single V[p] 1 ∧
      cut V (r+1) + u - cut V p = cut V r + u - cut V p + Pi.single V[r] 1 := by
  rw [cut_succ V p hp, cut_succ V r hr]
  constructor <;> abel

end PisotSpec.BoundaryLocalization
