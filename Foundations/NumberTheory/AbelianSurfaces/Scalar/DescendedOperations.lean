/- Ravel Project, various models
Construct the group operations as morphisms over the algebraic closure.
Use faithfully flat descent on the binary product, not a rule on points. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitCongruence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
  {T : ClosedVariety}
local notation "P" => totalObject A
local notation "Y" => closedOrbit A d H n
local notation "q" => forwardOver A d H n

instance forward_effective : EffectiveEpi (q).left := quotient_effective A d H n
instance forward_epi : Epi (q) := Over.epi_of_epi_left _

theorem double_cover : Flat ((q) ⊗ₘ (q)).left ∧ IsFinite ((q) ⊗ₘ (q)).left ∧
    Surjective ((q) ⊗ₘ (q)).left :=
  tensor_cover _ _ (global_flat A d H n) (global_flat A d H n)
    (global_finite A d H n) (global_finite A d H n)
    ⟨global_onto A d H n⟩ ⟨global_onto A d H n⟩

instance double_effective : EffectiveEpi ((q) ⊗ₘ (q)).left := by
  obtain ⟨a,b,c⟩ := double_cover A d H n
  infer_instance

instance double_epi : Epi ((q) ⊗ₘ (q)) := Over.epi_of_epi_left _

instance triple_epi : Epi (((q) ⊗ₘ (q)) ⊗ₘ (q)) := by
  obtain ⟨a,b,c⟩ := double_cover A d H n
  obtain ⟨f,g,h⟩ := tensor_cover ((q) ⊗ₘ (q)) (q) a (global_flat A d H n) b
    (global_finite A d H n) c ⟨global_onto A d H n⟩
  have : EffectiveEpi (((q) ⊗ₘ (q)) ⊗ₘ (q)).left := by infer_instance
  exact Over.epi_of_epi_left _

theorem binary_ext {W : ClosedVariety} (u v : (Y) ⊗ (Y) ⟶ W)
    (e : ∀ {S : ClosedVariety} (x y : S ⟶ P),
      lift (x ≫ q) (y ≫ q) ≫ u = lift (x ≫ q) (y ≫ q) ≫ v) : u = v := by
  apply (cancel_epi ((q) ⊗ₘ (q))).mp
  have h := e (fst (P) (P)) (snd (P) (P))
  rwa [← lift_map,lift_fst_snd,Category.id_comp] at h

theorem triple_ext {W : ClosedVariety} (u v : ((Y) ⊗ (Y)) ⊗ (Y) ⟶ W)
    (e : ∀ {S : ClosedVariety} (x y z : S ⟶ P),
      lift (lift (x ≫ q) (y ≫ q)) (z ≫ q) ≫ u =
      lift (lift (x ≫ q) (y ≫ q)) (z ≫ q) ≫ v) : u = v := by
  apply (cancel_epi (((q) ⊗ₘ (q)) ⊗ₘ (q))).mp
  let t := fst ((P) ⊗ (P)) (P)
  have h := e (t ≫ fst _ _) (t ≫ snd _ _) (snd _ _)
  rw [← lift_map,← comp_lift,lift_fst_snd,Category.comp_id,← lift_map] at h
  unfold t at h
  rwa [lift_fst_snd,Category.id_comp] at h

def sourceSum := plusFour A (fst (P) (P)) (snd (P) (P))

theorem descend_sum : ∃ m : (Y) ⊗ (Y) ⟶ Y,
    ((q) ⊗ₘ (q)) ≫ m = sourceSum A ≫ q := by
  apply descend_over
  intro S x y e
  have l := congrArg (· ≫ fst (Y) (Y)) e
  have r := congrArg (· ≫ snd (Y) (Y)) e
  rw [Category.assoc,Category.assoc,tensorHom_fst,← Category.assoc,← Category.assoc] at l
  rw [Category.assoc,Category.assoc,tensorHom_snd,← Category.assoc,← Category.assoc] at r
  rw [← Category.assoc,← Category.assoc,sourceSum,plus_pull,plus_pull]
  exact plus_congr_both A d H n _ _ _ _ l r

def targetSum := (descend_sum A d H n).choose

theorem sum_lifts (x y : T ⟶ P) :
    lift (x ≫ q) (y ≫ q) ≫ targetSum A d H n = plusFour A x y ≫ q := by
  rw [← lift_map,Category.assoc,show ((q) ⊗ₘ (q)) ≫ targetSum A d H n = _ from
    (descend_sum A d H n).choose_spec,← Category.assoc,sourceSum,plus_pull,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]

theorem descend_minus : ∃ u : (Y) ⟶ Y, (q) ≫ u = minusFour A (𝟙 (P)) ≫ q := by
  apply descend_over
  intro S x y e
  rw [← Category.assoc,← Category.assoc,minus_pull,minus_pull,Category.comp_id,Category.comp_id]
  exact minus_congr A d H n x y e

def targetMinus := (descend_minus A d H n).choose
def targetZero := nilFour A (𝟙_ ClosedVariety) ≫ q

theorem minus_lifts (x : T ⟶ P) :
    (x ≫ q) ≫ targetMinus A d H n = minusFour A x ≫ q := by
  rw [Category.assoc,show (q) ≫ targetMinus A d H n = _ from (descend_minus A d H n).choose_spec,
    ← Category.assoc,minus_pull,Category.comp_id]

theorem zero_lifts (u : T ⟶ 𝟙_ ClosedVariety) :
    u ≫ targetZero A d H n = nilFour A T ≫ q := by
  have e : u ≫ nilFour A _ = nilFour A T := by
    apply (sourceCoords A T).injective
    rw [read_pull,nilFour,nilFour,Equiv.apply_symm_apply,Equiv.apply_symm_apply,map_zero]
  rw [targetZero,← Category.assoc,e]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
