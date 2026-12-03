import Foundations.Substitutions.Model.PacketParity
import Foundations.Substitutions.Model.UnitaryParity

namespace Foundations.Substitutions.Model.PacketSwap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Label Node K : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {C : CompletePacket Label Node K} (S : PacketSwap C)

abbrev SheetHilbert := WithLp 2 (EuclideanSpace ℂ S.Orbit × EuclideanSpace ℂ S.Orbit)

noncomputable def sheetHilbertLinear : EuclideanSpace ℂ C.NC ≃ₗ[ℂ] S.SheetHilbert :=
  (WithLp.linearEquiv 2 ℂ (C.NC → ℂ)).trans
    ((S.sheetCoordinates (Scalar := ℂ)).trans
      (((WithLp.linearEquiv 2 ℂ (S.Orbit → ℂ)).symm.prodCongr
        (WithLp.linearEquiv 2 ℂ (S.Orbit → ℂ)).symm).trans
        (WithLp.linearEquiv 2 ℂ (EuclideanSpace ℂ S.Orbit × EuclideanSpace ℂ S.Orbit)).symm))

/-- The sheet reindexing is isometric because each original NC node occurs
in exactly one of the two columns, not because a new sheet was adjoined. -/
noncomputable def sheetHilbertCoordinates : EuclideanSpace ℂ C.NC ≃ₗᵢ[ℂ] S.SheetHilbert where
  __ := S.sheetHilbertLinear
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun q => f (S.representative q)),
      WithLp.toLp 2 (fun q => f (S.ncEquiv (S.representative q))))‖^2=‖f‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst,WithLp.toLp_snd,EuclideanSpace.norm_sq_eq]
    change (∑ q, ‖f (S.representative q)‖^2)+
      (∑ q, ‖f (S.ncEquiv (S.representative q))‖^2)=(∑ i, ‖f i‖^2)
    rw [SwapSheetRank.sum_by_orbits (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive)
      (hfree := S.nc_free),Finset.sum_add_distrib]
    rfl

noncomputable def parityCoordinates : EuclideanSpace ℂ C.NC ≃ₗᵢ[ℂ] S.SheetHilbert :=
  S.sheetHilbertCoordinates.trans parityUnitary

theorem parityCoordinates_even (f : EuclideanSpace ℂ C.NC) (q : S.Orbit) :
    (S.parityCoordinates f).fst q=
      (parityScale:ℂ)*(f (S.representative q)+f (S.ncEquiv (S.representative q))) := rfl

theorem parityCoordinates_odd (f : EuclideanSpace ℂ C.NC) (q : S.Orbit) :
    (S.parityCoordinates f).snd q=
      (parityScale:ℂ)*(f (S.representative q)-f (S.ncEquiv (S.representative q))) := rfl

theorem sheetHilbert_intertwines (A : Matrix C.NC C.NC ℂ)
    (invariant : ∀ i j, A (S.ncEquiv i) (S.ncEquiv j)=A i j)
    (f : EuclideanSpace ℂ C.NC) :
    S.sheetHilbertCoordinates (A.toEuclideanLin f)=WithLp.toLp 2
      (pairedAction (S.matrixSameSheet A).toEuclideanLin
        (S.matrixOppositeSheet A).toEuclideanLin (S.sheetHilbertCoordinates f).ofLp) := by
  have equation := S.matrix_sheetCoordinates_intertwines A invariant f.ofLp
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro q
    exact congrFun (congrArg Prod.fst equation) q
  · apply PiLp.ext
    intro q
    exact congrFun (congrArg Prod.snd equation) q

/-- Genuine unitary block decomposition, with the parity normalization
included. Consequently adjoints and Gram energies transform correctly. -/
theorem parityCoordinates_intertwines (A : Matrix C.NC C.NC ℂ)
    (invariant : ∀ i j, A (S.ncEquiv i) (S.ncEquiv j)=A i j)
    (f : EuclideanSpace ℂ C.NC) :
    S.parityCoordinates (A.toEuclideanLin f)=WithLp.toLp 2
      (parityDiagonal (S.matrixSameSheet A).toEuclideanLin
        (S.matrixOppositeSheet A).toEuclideanLin (S.parityCoordinates f).ofLp) := by
  change parityUnitary (S.sheetHilbertCoordinates (A.toEuclideanLin f))=_
  rw [S.sheetHilbert_intertwines A invariant,parityUnitary_intertwines]
  rfl

/-- The actual neutral Gram energy is the sum of its two sector energies.
This identity needs the normalized Hilbert isometry, not just similarity. -/
theorem parity_boundary_energy_split (A : Matrix C.NC C.NC ℂ)
    (invariant : ∀ i j, A (S.ncEquiv i) (S.ncEquiv j)=A i j)
    (f : EuclideanSpace ℂ C.NC) :
    ‖f-A.toEuclideanLin f‖^2=
      ‖(S.parityCoordinates f).fst-
        ((S.matrixSameSheet A).toEuclideanLin+(S.matrixOppositeSheet A).toEuclideanLin)
          (S.parityCoordinates f).fst‖^2+
      ‖(S.parityCoordinates f).snd-
        ((S.matrixSameSheet A).toEuclideanLin-(S.matrixOppositeSheet A).toEuclideanLin)
          (S.parityCoordinates f).snd‖^2 := by
  rw [← S.parityCoordinates.norm_map (f-A.toEuclideanLin f),map_sub,
    S.parityCoordinates_intertwines A invariant,WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Uniform coefficient embedding of the original exact survival matrix. -/
theorem embedded_survival_parity (embedding : K →+* ℂ) (f : EuclideanSpace ℂ C.NC) :
    S.parityCoordinates ((C.neutralSurvival.map embedding).toEuclideanLin f)=WithLp.toLp 2
      (parityDiagonal (S.matrixSameSheet (C.neutralSurvival.map embedding)).toEuclideanLin
        (S.matrixOppositeSheet (C.neutralSurvival.map embedding)).toEuclideanLin
        (S.parityCoordinates f).ofLp) := by
  apply S.parityCoordinates_intertwines
  intro i j
  exact congrArg embedding (S.survival_preserved i j)

end Foundations.Substitutions.Model.PacketSwap
