import Foundations.Substitutions.Model.PacketSwapCounts
import Foundations.Substitutions.Model.ParityAlgebra
import Foundations.Substitutions.Dynamics.SwapSheetRank

/-! Parity sectors of the ORIGINAL packet. Representatives are coordinates
on its actual free swap orbits. All matrix entries retain indexed counts. -/
namespace Foundations.Substitutions.Model.PacketSwap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Label Node K : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {C : CompletePacket Label Node K} (S : PacketSwap C)

theorem nc_involutive (i : C.NC) : S.ncEquiv (S.ncEquiv i)=i :=
  Subtype.ext (S.involutive i.val)

theorem nc_free (i : C.NC) : S.ncEquiv i≠i :=
  fun equal => S.free_on_nc i (congrArg Subtype.val equal)

abbrev Orbit := SwapSheetRank.Orb (fun i => S.ncEquiv i) S.nc_involutive

noncomputable def representative (q : S.Orbit) : C.NC :=
  SwapSheetRank.rep _ S.nc_involutive q

def orbitOf (i : C.NC) : S.Orbit := Quotient.mk _ i

theorem orbit_representative (q : S.Orbit) : S.orbitOf (S.representative q)=q :=
  SwapSheetRank.mk_rep _ S.nc_involutive q

theorem orbit_flip (i : C.NC) : S.orbitOf (S.ncEquiv i)=S.orbitOf i :=
  SwapSheetRank.mk_iota _ S.nc_involutive i

theorem representative_cases (i : C.NC) :
    S.representative (S.orbitOf i)=i ∨ S.representative (S.orbitOf i)=S.ncEquiv i :=
  SwapSheetRank.rep_mk_cases (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive) i

/-- Merely reindex the original carrier by its two actual sheets. -/
noncomputable def sheetCoordinates {Scalar : Type*} [Field Scalar] :
    (C.NC → Scalar) ≃ₗ[Scalar] ((S.Orbit → Scalar) × (S.Orbit → Scalar)) where
  toFun f := (fun q => f (S.representative q),fun q => f (S.ncEquiv (S.representative q)))
  invFun pair := fun i => if S.representative (S.orbitOf i)=i then pair.1 (S.orbitOf i)
    else pair.2 (S.orbitOf i)
  left_inv f := by
    funext i
    change (if S.representative (S.orbitOf i)=i then f (S.representative (S.orbitOf i))
      else f (S.ncEquiv (S.representative (S.orbitOf i))))=f i
    rcases S.representative_cases i with direct | flipped
    · simp [direct]
    · by_cases direct : S.representative (S.orbitOf i)=i
      · simp [direct]
      · rw [if_neg direct,flipped,S.nc_involutive]
  right_inv pair := by
    apply Prod.ext <;> funext q
    · simp only [S.orbit_representative,ite_true]
    · change (if S.representative (S.orbitOf (S.ncEquiv (S.representative q)))=
        S.ncEquiv (S.representative q) then pair.1 (S.orbitOf (S.ncEquiv (S.representative q)))
        else pair.2 (S.orbitOf (S.ncEquiv (S.representative q))))=pair.2 q
      rw [S.orbit_flip,S.orbit_representative]
      have different : S.representative q≠S.ncEquiv (S.representative q) := (S.nc_free _).symm
      simp only [if_neg different]
  map_add' f g := rfl
  map_smul' c f := rfl

noncomputable def sameSheet : Matrix S.Orbit S.Orbit K :=
  fun q r => C.neutralSurvival (S.representative q) (S.representative r)

noncomputable def oppositeSheet : Matrix S.Orbit S.Orbit K :=
  fun q r => C.neutralSurvival (S.representative q) (S.ncEquiv (S.representative r))

noncomputable def sameSheetCounts : Matrix S.Orbit S.Orbit K :=
  fun q r => C.ncCountMatrix (S.representative q) (S.representative r)

noncomputable def oppositeSheetCounts : Matrix S.Orbit S.Orbit K :=
  fun q r => C.ncCountMatrix (S.representative q) (S.ncEquiv (S.representative r))

theorem even_sector_normalization : S.sameSheet+S.oppositeSheet=
    survivalMatrix C.system.beta (fun q => C.mass (S.representative q).val)
      (S.sameSheetCounts+S.oppositeSheetCounts) := by
  ext q r
  have mass : C.mass (S.ncEquiv (S.representative r)).val=C.mass (S.representative r).val :=
    S.mass_preserved _
  change C.ncCountMatrix (S.representative q) (S.representative r)*
      C.mass (S.representative r).val/(C.system.beta*C.mass (S.representative q).val)+
    C.ncCountMatrix (S.representative q) (S.ncEquiv (S.representative r))*
      C.mass (S.ncEquiv (S.representative r)).val/(C.system.beta*C.mass (S.representative q).val)=_
  rw [mass]
  change _=(C.ncCountMatrix (S.representative q) (S.representative r)+
    C.ncCountMatrix (S.representative q) (S.ncEquiv (S.representative r)))*
      C.mass (S.representative r).val/(C.system.beta*C.mass (S.representative q).val)
  ring

theorem odd_sector_normalization : S.sameSheet-S.oppositeSheet=
    survivalMatrix C.system.beta (fun q => C.mass (S.representative q).val)
      (S.sameSheetCounts-S.oppositeSheetCounts) := by
  ext q r
  have mass : C.mass (S.ncEquiv (S.representative r)).val=C.mass (S.representative r).val :=
    S.mass_preserved _
  change C.ncCountMatrix (S.representative q) (S.representative r)*
      C.mass (S.representative r).val/(C.system.beta*C.mass (S.representative q).val)-
    C.ncCountMatrix (S.representative q) (S.ncEquiv (S.representative r))*
      C.mass (S.ncEquiv (S.representative r)).val/(C.system.beta*C.mass (S.representative q).val)=_
  rw [mass]
  change _=(C.ncCountMatrix (S.representative q) (S.representative r)-
    C.ncCountMatrix (S.representative q) (S.ncEquiv (S.representative r)))*
      C.mass (S.representative r).val/(C.system.beta*C.mass (S.representative q).val)
  ring

noncomputable def matrixSameSheet {Scalar : Type*} (A : Matrix C.NC C.NC Scalar) :
    Matrix S.Orbit S.Orbit Scalar := fun q r => A (S.representative q) (S.representative r)

noncomputable def matrixOppositeSheet {Scalar : Type*} (A : Matrix C.NC C.NC Scalar) :
    Matrix S.Orbit S.Orbit Scalar := fun q r => A (S.representative q) (S.ncEquiv (S.representative r))

/-- Also applies after the distinguished coefficient embedding into ℂ. -/
theorem matrix_sheetCoordinates_intertwines {Scalar : Type*} [Field Scalar]
    (A : Matrix C.NC C.NC Scalar)
    (invariant : ∀ i j, A (S.ncEquiv i) (S.ncEquiv j)=A i j) (f : C.NC → Scalar) :
    S.sheetCoordinates (A.mulVec f)=pairedAction
      (S.matrixSameSheet A).mulVecLin (S.matrixOppositeSheet A).mulVecLin (S.sheetCoordinates f) := by
  apply Prod.ext <;> funext q
  · change (∑ i, A (S.representative q) i*f i)=
        (∑ r, S.matrixSameSheet A q r*f (S.representative r))+
        (∑ r, S.matrixOppositeSheet A q r*f (S.ncEquiv (S.representative r)))
    rw [SwapSheetRank.sum_by_orbits (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive)
      (hfree := S.nc_free),← Finset.sum_add_distrib]
    rfl
  · change (∑ i, A (S.ncEquiv (S.representative q)) i*f i)=
        (∑ r, S.matrixOppositeSheet A q r*f (S.representative r))+
        (∑ r, S.matrixSameSheet A q r*f (S.ncEquiv (S.representative r)))
    rw [SwapSheetRank.sum_by_orbits (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive)
      (hfree := S.nc_free),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    change A (S.ncEquiv (S.representative q)) (S.representative r)*f (S.representative r)+
      A (S.ncEquiv (S.representative q)) (S.ncEquiv (S.representative r))*
        f (S.ncEquiv (S.representative r))=_
    have cross := invariant (S.representative q) (S.ncEquiv (S.representative r))
    rw [S.nc_involutive] at cross
    rw [cross,invariant]
    rfl

/-- The full original operator has exactly the paired block form. -/
theorem sheetCoordinates_intertwines (f : C.NC → K) :
    S.sheetCoordinates (C.neutralSurvival.mulVec f)=
      pairedAction S.sameSheet.mulVecLin S.oppositeSheet.mulVecLin (S.sheetCoordinates f) := by
  apply Prod.ext <;> funext q
  · change (∑ i, C.neutralSurvival (S.representative q) i*f i)=
        (∑ r, S.sameSheet q r*f (S.representative r))+
        (∑ r, S.oppositeSheet q r*f (S.ncEquiv (S.representative r)))
    rw [SwapSheetRank.sum_by_orbits (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive)
      (hfree := S.nc_free),← Finset.sum_add_distrib]
    rfl
  · change (∑ i, C.neutralSurvival (S.ncEquiv (S.representative q)) i*f i)=
        (∑ r, S.oppositeSheet q r*f (S.representative r))+
        (∑ r, S.sameSheet q r*f (S.ncEquiv (S.representative r)))
    rw [SwapSheetRank.sum_by_orbits (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive)
      (hfree := S.nc_free),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    change C.neutralSurvival (S.ncEquiv (S.representative q)) (S.representative r)*
        f (S.representative r)+
      C.neutralSurvival (S.ncEquiv (S.representative q)) (S.ncEquiv (S.representative r))*
        f (S.ncEquiv (S.representative r))=_
    have cross := S.survival_preserved (S.representative q) (S.ncEquiv (S.representative r))
    rw [S.nc_involutive] at cross
    rw [cross,S.survival_preserved]
    rfl

/-- Exact determinant factorization for this actual packet, rather than
for an unrelated abstract doubled operator. -/
theorem original_boundary_parity_determinant :
    ((1 : Module.End K (C.NC → K))-C.neutralSurvival.mulVecLin).det=
      ((1 : Module.End K (S.Orbit → K))-(S.sameSheet.mulVecLin+S.oppositeSheet.mulVecLin)).det *
      ((1 : Module.End K (S.Orbit → K))-(S.sameSheet.mulVecLin-S.oppositeSheet.mulVecLin)).det := by
  let boundary : Module.End K (C.NC → K) := 1-C.neutralSurvival.mulVecLin
  have conjugacy : S.sheetCoordinates.toLinearMap.comp
      (boundary.comp S.sheetCoordinates.symm.toLinearMap)=
      (1 : Module.End K ((S.Orbit → K) × (S.Orbit → K)))-
        pairedAction S.sameSheet.mulVecLin S.oppositeSheet.mulVecLin := by
    apply LinearMap.ext
    intro pair
    change S.sheetCoordinates (S.sheetCoordinates.symm pair-
      C.neutralSurvival.mulVec (S.sheetCoordinates.symm pair))=_
    rw [map_sub,S.sheetCoordinates_intertwines,LinearEquiv.apply_symm_apply]
    rfl
  have determinant := LinearMap.det_conj boundary S.sheetCoordinates
  rw [conjugacy,parity_boundary_determinant] at determinant
  exact determinant.symm

end Foundations.Substitutions.Model.PacketSwap
