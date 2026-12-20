/- Ravel Project, various models
The coefficient embedding in scalar-two-solvable-descent is an abstract
field map. There is no topological identification of the fields. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Cardinal
open scoped Cardinal
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cardinal_padic : #(ℚ_[p]) = 𝔠 := by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  calc
    #(ℚ_[p]) ≤ #(PadicSeq p) :=
      mk_le_of_surjective (show Function.Surjective (@Padic.mk p _) from Quotient.exists_rep)
    _ ≤ #(ℕ → ℚ) := mk_le_of_injective (show Function.Injective
      (fun x : PadicSeq p => (x : ℕ → ℚ)) from fun _ _ h => Subtype.ext h)
    _ = 𝔠 := by rw [mk_arrow,lift_id,lift_id,Cardinal.mkRat,mk_nat,aleph0_power_aleph0]

theorem coefficient_equiv_exists : Nonempty (AlgebraicClosure ℚ_[p] ≃+* ℂ) := by
  have card : #(AlgebraicClosure ℚ_[p]) = 𝔠 := by
    have le := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (AlgebraicClosure ℚ_[p])
    rw [cardinal_padic,max_eq_left aleph0_lt_continuum.le] at le
    exact le_antisymm le ((cardinal_padic p).symm.le.trans
      (mk_le_of_injective (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective))
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [card]; exact aleph0_lt_continuum
  · exact Cardinal.eq.mp (card.trans mk_complex.symm)

def coefficientEquiv : AlgebraicClosure ℚ_[p] ≃+* ℂ :=
  (coefficient_equiv_exists p).some

def coefficientEmbedding : ℚ_[p] →+* ℂ :=
  (coefficientEquiv p).toRingHom.comp (algebraMap _ _)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
