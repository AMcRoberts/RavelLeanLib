/- Ravel Project, various models
Taylor diagrams for successive finite Galois permutation modules.
The target here is the augmentation along the geometric projection.
Comparison to automorphic cohomology is a separate construction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitSpin
import Foundations.NumberTheory.AbelianSurfaces.Scalar.KernelDiagram
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry ArithmeticDiagram
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} {I : Type} [Finite I] (x : I → Integral A p) (n : ℕ)

def pairMove := (stageAction A x (n+1)).prod (stageAction A x n)
abbrev PairGroup := ↥(pairMove A x n).range
noncomputable instance pairFintype : Fintype (PairGroup A x n) := Fintype.ofFinite _

def fine := (MonoidHom.fst _ _).comp (pairMove A x n).range.subtype
def coarse := (MonoidHom.snd _ _).comp (pairMove A x n).range.subtype
def invisible := (coarse A x n).ker
instance invisibleNormal : (invisible A x n).Normal := by unfold invisible; infer_instance

variable (R : Type) [CommRing R]

def fineOp : PairGroup A x n →* Matrix (Stage A x (n+1)) (Stage A x (n+1)) R :=
  Matrix.permMatrixHom.comp (fine A x n)
def coarseOp : PairGroup A x n →* Matrix (Stage A x n) (Stage A x n) R :=
  Matrix.permMatrixHom.comp (coarse A x n)
def projOp := (projectionMatrix A x n).map (Int.castRingHom R)

theorem invisible_coarse (k : invisible A x n) : coarseOp A x n R k = 1 := by
  change Matrix.permMatrixHom (coarse A x n k) = _
  rw [show coarse A x n k = 1 from k.property,map_one]

theorem perm_change {V L : Type} [Fintype V] [DecidableEq V] [CommRing L]
    (φ : R →+* L) (g : Equiv.Perm V) :
    (Matrix.permMatrixHom (R := R) g).map φ = Matrix.permMatrixHom g := by
  ext i j
  change φ (if j ∈ g⁻¹.toPEquiv i then 1 else 0) = if j ∈ g⁻¹.toPEquiv i then 1 else 0
  split <;> simp

theorem pair_inter (i : PairGroup A x n) :
    projOp A x n R * fineOp A x n R i = coarseOp A x n R i * projOp A x n R := by
  obtain ⟨g,hg⟩ := i.property
  have e := congrArg (fun M => Matrix.map M (Int.castRingHom R)) (push_square A x n g)
  simp only [Matrix.map_mul,orbitMatrices,MonoidHom.comp_apply,perm_change] at e
  have f : stageAction A x (n+1) g = fine A x n i := congrArg Prod.fst hg
  have c : stageAction A x n g = coarse A x n i := congrArg Prod.snd hg
  rw [f,c] at e
  exact e

variable [Algebra ℚ R]
def reciprocal := algebraMap ℚ R (Fintype.card (invisible A x n) : ℚ)⁻¹

theorem reciprocal_law : reciprocal A x n R * Fintype.card (invisible A x n) = 1 := by
  unfold reciprocal
  rw [← map_natCast (algebraMap ℚ R),← map_mul,inv_mul_cancel₀ (by positivity),map_one]

def oldPart (_ : Unit) := average (invisible A x n) (fineOp A x n R) (reciprocal A x n R)

variable {E : Type} [Field E]

def orbitArrows (π : R →+* E) (m : ℕ) :
    Arrows π m (fineOp A x n R) (coarseOp A x n R) (oldPart A x n R) 1
      (fun _ => (projOp A x n R).map π) :=
  kernelArrows (invisible A x n) _ _ (reciprocal A x n R)
    _ (pair_inter A x n R) π m (invisible_coarse A x n R) (reciprocal_law A x n R)

def NewAction := ∃ g : Galois, stageAction A x n g = 1 ∧ stageAction A x (n+1) g ≠ 1

set_option maxHeartbeats 480000 in
theorem orbitReading_exists (new : NewAction A x n) (φ : R →+* E) :
    Nonempty (Reading φ (fineOp A x n R) (coarseOp A x n R) (oldPart A x n R)
      (1 : Matrix (Stage A x (n+1)) (Stage A x (n+1)) R)) := by
  obtain ⟨g,c,h⟩ := new
  let k : invisible A x n := ⟨(pairMove A x n).rangeRestrict g,c⟩
  let P := fine A x n k
  have ne : P ≠ 1 := h
  obtain ⟨j,hj⟩ : ∃ j, P j ≠ j := by
    by_contra! all
    exact ne (Equiv.ext all)
  refine kernel_reading (invisible A x n) _ _ (invisible_coarse A x n R)
    (reciprocal A x n R) (reciprocal_law A x n R) φ (P j) j hj k ?_
  intro y
  change ((Matrix.permMatrixHom (R := R) P).map φ *ᵥ y) (P j) = _
  rw [perm_change]
  change (P⁻¹.permMatrix E *ᵥ y) (P j) = _
  rw [Matrix.permMatrix_mulVec]
  exact congrArg y (P.symm_apply_apply j)

theorem orbit_return [IsDomain R] [IsNoetherianRing R]
    (π : R →+* E) (onto : Function.Surjective π) (new : NewAction A x n) :
    ∃ y : Stage A x (n+1) → E, y ≠ 0 ∧ (projOp A x n R).map π *ᵥ y = 0 := by
  let fieldMap := algebraMap R (FractionRing R)
  obtain ⟨y,hy,eq⟩ := finite_return (K := FractionRing R) π onto
    (fineOp A x n R) (coarseOp A x n R) (oldPart A x n R)
    (1 : Matrix (Stage A x (n+1)) (Stage A x (n+1)) R)
    (fun _ => (projOp A x n R).map π)
    (fun d hd => ⟨fieldMap,fun h => hd ((IsFractionRing.injective R (FractionRing R))
      (h.trans (map_zero fieldMap).symm)),orbitReading_exists A x n R new fieldMap⟩)
    (fun m => ⟨orbitArrows A x n R π m⟩)
  exact ⟨y,hy,congrFun eq ()⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
