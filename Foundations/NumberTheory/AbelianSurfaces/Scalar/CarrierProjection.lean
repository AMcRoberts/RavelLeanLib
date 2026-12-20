/- Ravel Project, various models
The original Pisot carrier conclusion on the two coordinates of a
refinement history. Compute the entire kernel of its projection. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FramePhase
import Foundations.Substitutions.Dynamics.LinearCarrier
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.ResetBranching PisotSpec.ExposedPairExclusion Matrix
noncomputable section
variable {n : ℕ} {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
local notation "V" => Fin n → ℤ

theorem original_exclusion (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell) : ¬ HasCarrier ell := by
  rintro ⟨z,hz,h⟩
  have c : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro e
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff,e,mul_zero]
  have irr := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    pisot.1.isPrimitive).mp (irreducible_of_pisot pisot c)
  apply no_carrier_of_irreducible sigma.mat irr beta ell len.1 len.2 (fun i => (z i : ℚ))
  · intro e
    exact hz (funext fun i => by simpa using congrFun e i)
  · simpa [Lam] using h

def historyLength (ell : Fin n → ℝ) (beta : ℝ) (k : ℕ) : Fin (n+n) → ℝ :=
  Fin.append (fun i => beta^k * ell i) ell

def combineHistory (sigma : Subst n) (k : ℕ) (u v : V) : V :=
  sigma.mat^k *ᵥ u + v

theorem history_projection (len : sigma.LengthVec beta ell) (k : ℕ) (u v : V) :
    observedLength (historyLength ell beta k) (Fin.append u v) =
      observedLength ell (combineHistory sigma k u v) := by
  rw [combineHistory,length_add,length_pow len]
  unfold historyLength observedLength
  rw [Fin.sum_univ_add,Finset.mul_sum]
  simp only [Fin.append_left,Fin.append_right,mul_assoc]

theorem history_kernel (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell) (k : ℕ) (u v : V) :
    observedLength (historyLength ell beta k) (Fin.append u v) = 0 ↔
      v = -(sigma.mat^k *ᵥ u) := by
  rw [history_projection len]
  constructor
  · intro h
    have z : combineHistory sigma k u v = 0 := by
      by_contra ne
      exact original_exclusion pisot det len ⟨_,ne,h⟩
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact z)
  · intro h
    rw [combineHistory,h,add_neg_cancel]
    simp [observedLength]

theorem witnessed_history_carrier (len : sigma.LengthVec beta ell)
    (k : ℕ) (u v : V) (ne : u ≠ 0) (z : combineHistory sigma k u v = 0) :
    HasCarrier (historyLength ell beta k) := by
  refine ⟨Fin.append u v,?_,?_⟩
  · intro e
    apply ne
    funext i
    simpa using congrFun e (Fin.castAdd n i)
  · change observedLength _ _ = 0
    rw [history_projection len,z]
    simp [observedLength]

/-- Every length-compatible map to the original lattice is forced on
every history, even if it was not assumed additive. -/
theorem unique_projection (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell)
    (k : ℕ) (u v w : V)
    (e : observedLength ell w = observedLength (historyLength ell beta k) (Fin.append u v)) :
    w = combineHistory sigma k u v := by
  rw [history_projection len] at e
  by_contra ne
  exact original_exclusion pisot det len ⟨_,sub_ne_zero.mpr ne,
    show observedLength ell (w-combineHistory sigma k u v) = 0 by rw [length_sub,e,sub_self]⟩

theorem original_trap_exclusion (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell)
    (T : Finset (Overlap n)) (real : ∃ o ∈ T, sigma.RealOverlap beta ell o)
    (bad : ∀ o ∈ T, IsOverlap ell o ∧ ¬ coincident o) :
    ¬ ∀ o ∈ T, ∀ c, sigma.IsChild beta ell o c → c ∈ T := by
  intro closed
  exact original_exclusion pisot det len
    (LinearCarrier.linearCarrierPrinciple n sigma beta ell pisot len ⟨T,real,bad,closed⟩)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
