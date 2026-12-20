/- Ravel Project, various models
Represent ordered geometric tuples on the source and compute the deck
action on them before taking the quotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitBase
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def fourLift {T : ClosedVariety} {Y : Index → ClosedVariety} (f : ∀ i, T ⟶ Y i) :
    T ⟶ fourProduct Y :=
  lift (lift (f (.inl 0)) (f (.inl 1))) (lift (f (.inr 0)) (f (.inr 1)))

theorem four_lift_proj {T : ClosedVariety} {Y : Index → ClosedVariety} (f : ∀ i, T ⟶ Y i)
    (i : Index) : fourLift f ≫ fourProj Y i = f i := by
  cases i <;> rename_i i <;> fin_cases i <;>
    simp only [fourProj,fourLift,CartesianMonoidalCategory.lift_fst_assoc,CartesianMonoidalCategory.lift_snd_assoc]
  · exact CartesianMonoidalCategory.lift_fst _ _
  · exact CartesianMonoidalCategory.lift_snd _ _
  · exact CartesianMonoidalCategory.lift_fst _ _
  · exact CartesianMonoidalCategory.lift_snd _ _

theorem four_ext {T : ClosedVariety} {Y : Index → ClosedVariety} (f g : T ⟶ fourProduct Y)
    (e : ∀ i, f ≫ fourProj Y i = g ≫ fourProj Y i) : f = g := by
  apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;>
    rw [Category.assoc,Category.assoc]
  · exact e (.inl 0)
  · exact e (.inl 1)
  · exact e (.inr 0)
  · exact e (.inr 1)

variable (A : Variety)
def intoTop {T : ClosedVariety} (f : T.left ⟶ baseExt A) (e : f ≫ projection A = T.hom) :
    T ⟶ patch A ⊤ := Over.homMk (f ≫ (baseExt A).topIso.inv) (by
      change (f ≫ _) ≫ (⊤ : (baseExt A).Opens).ι ≫ projection A = _
      rw [Category.assoc,← Category.assoc (baseExt A).topIso.inv,
        Scheme.toIso_inv_ι,Category.id_comp,e])

def orderedPoint (x : Quad A) : closedOrigin ⟶ totalObject A :=
  fourLift (Y := fun _ => patch A ⊤) (fun i => intoTop A (liftPoint A (x i)) (lift_snd A _))

theorem ordered_eval (x : Quad A) (i : Index) :
    (orderedPoint A x).left ≫ totalCoord A i = liftPoint A (x i) := by
  rw [totalCoord,← Category.assoc,← Over.comp_left,orderedPoint]
  have e := four_lift_proj (T := closedOrigin) (Y := fun _ => patch A ⊤)
    (fun j => intoTop A (liftPoint A (x j)) (lift_snd A _)) i
  exact (congrArg (fun z => z.left ≫ (⊤ : (baseExt A).Opens).ι) e).trans
    ((Category.assoc _ _ _).trans (by rw [Scheme.toIso_inv_ι,Category.comp_id]))

theorem ordered_ext {T : ClosedVariety} (f g : T ⟶ totalObject A)
    (e : ∀ i, f.left ≫ totalCoord A i = g.left ≫ totalCoord A i) : f = g := by
  apply four_ext
  intro i
  apply Over.OverMorphism.ext
  apply (cancel_mono (baseExt A).topIso.hom).mp
  rw [Over.comp_left,Over.comp_left,Category.assoc,Category.assoc]
  exact e i

theorem ordered_surj (y : closedOrigin ⟶ totalObject A) :
    ∃ x : Quad A, orderedPoint A x = y := by
  have h (i) : (y.left ≫ totalCoord A i) ≫ projection A = 𝟙 _ := by
    rw [Category.assoc,coord_over]; exact y.w
  refine ⟨fun i => descendPoint A _ (h i),ordered_ext A _ _ (fun i => ?_)⟩
  rw [ordered_eval,lift_descend]

theorem ordered_inj : Function.Injective (orderedPoint A) := by
  intro x y e
  funext i
  apply lift_inj A
  rw [← ordered_eval A x,← ordered_eval A y,e]

variable {p : ℕ} [Fact p.Prime] [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (b : Module.Basis Index ℤ_[p] (Integral A p)) (H : Subgroup Galois) (n : ℕ)

theorem move_coordinate (g : orbitKernel A b H n) (i : Index) :
    totalMove A b H n g ≫ totalCoord A i = totalCoord A i ≫ translateG A (g.val i) := by
  let Y := fun j => patch A ((⊤ : Index → (baseExt A).Opens) j)
  let f := onPatch A b H n (stable_top (p := p) A n) g
  have eq : (fourMove f).left ≫ (fourProj Y i).left =
      (fourProj Y i).left ≫ (f i).left := congrArg (fun z => z.left) (move_proj Y f i)
  change (fourMove f).left ≫ (fourProj Y i).left ≫ _ = _
  rw [← Category.assoc,eq,Category.assoc]
  exact (congrArg (fun z => (fourProj Y i).left ≫ z)
    (show (f i).left ≫ (⊤ : (baseExt A).Opens).ι =
      (⊤ : (baseExt A).Opens).ι ≫ translateG A (g.val i) from Scheme.Hom.resLE_comp_ι _ _)).trans
      (Category.assoc _ _ _).symm

theorem ordered_translate (x : Quad A) (g : orbitKernel A b H n) :
    (orderedPoint A x).left ≫ totalMove A b H n g = (orderedPoint A (x + g.val)).left := by
  let t : totalObject A ⟶ totalObject A := onFour A b H n (stable_top (p := p) A n) g
  suffices h : orderedPoint A x ≫ t = orderedPoint A (x + g.val) from
    congrArg (fun u => u.left) h
  apply ordered_ext
  intro i
  change ((orderedPoint A x).left ≫ totalMove A b H n g) ≫ _ = _
  rw [Category.assoc,move_coordinate,← Category.assoc,ordered_eval,ordered_eval,
    translateG,affine_eval,one_smul]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
