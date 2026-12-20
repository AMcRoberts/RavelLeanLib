/- Ravel Project, various models
The canonical backward homomorphism is defined over the p² frame field.
Descend via the simultaneous deck and Galois actions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MaximalReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "H" => L.fixingSubgroup
local notation "Y" => closedOrbit A d (H)
local notation "D" => arithObject A d L
local notation "q" => forwardOver A d (H)
local notation "F" => Over.pullback (fieldExtension L)
variable {r m : ℕ}

def compareMap (f : (D) r ⟶ (D) m) : (Y) r ⟶ (Y) m :=
  (geometricComparison A d L r).inv ≫ (F).map f ≫ (geometricComparison A d L m).hom

instance compareMap_hom (f : (D) r ⟶ (D) m) [IsMonHom f] :
    IsMonHom (compareMap A d L f) := by unfold compareMap; infer_instance

theorem return_motion (v : (Y) r ⟶ (Y) m) (a : ℕ)
    (h : (q) r ≫ v = ((q) m)^a) (g : H) :
    orbitMotion A d (H) r g ≫ v.left = v.left ≫ orbitMotion A d (H) m g := by
  have := quotient_effective A d (H) r
  have e := congrArg (turnHom A d L m g (T := totalObject A)) h
  rw [map_pow] at e
  have z : turn A d L m g ((q) m) =
      sourceTurn A L g (𝟙 (totalObject A)) ≫ (q) m := by
    simpa only [Category.id_comp] using turn_forward A d L m g (𝟙 (totalObject A))
  change turn A d L m g ((q) r ≫ v) = (turn A d L m g ((q) m))^a at e
  rw [z,← MonObj.comp_pow,← h] at e
  have t : (globalForward A d (H) r ≫ v.left) ≫ orbitMotion A d (H) m g =
      sourceMotion A g.val ≫ globalForward A d (H) r ≫ v.left := by
    have w := congrArg (fun b => b.left) e
    change _ = (𝟙 _ ≫ sourceMotion A g.val) ≫ _ at w
    rw [Category.id_comp] at w
    exact w
  apply (cancel_epi (globalForward A d (H) r)).mp
  rw [motion_square_assoc,← t,Category.assoc]

theorem descend_back (v : (Y) r ⟶ (Y) m) [IsMonHom v] (a : ℕ)
    (h : (q) r ≫ v = ((q) m)^a) :
    ∃ f : (D) r ⟶ (D) m, IsMonHom f ∧ compareMap A d L f = v := by
  let c := baseLift A d L r ((D) r) (𝟙 _)
  have fixed : c ≫ v ∈ fixedSections A d L m ((D) r) := by
    intro g
    have eq : testTurn ((D) r) g ≫ c = turn A d L r g c :=
      lift_fixed A d L r _ (𝟙 _) g
    rw [← Category.assoc,eq]
    apply Over.OverMorphism.ext
    change (c.left ≫ orbitMotion A d (H) r g) ≫ v.left =
      (c.left ≫ v.left) ≫ orbitMotion A d (H) m g
    rw [Category.assoc,return_motion A d L v a h,Category.assoc]
  obtain ⟨f,hf⟩ := (testEquiv A d L m ((D) r)).surjective ⟨_,fixed⟩
  have ef : baseLift A d L m ((D) r) f = c ≫ v := congrArg Subtype.val hf
  have pull {T : FieldVariety L} (x : T ⟶ (D) r) :
      baseLift A d L m T (x ≫ f) = baseLift A d L r T x ≫ v := by
    rw [lift_natural,ef,← Category.assoc]
    unfold c
    rw [← lift_natural,Category.comp_id]
  have mul {T : FieldVariety L} (x y : T ⟶ (D) r) :
      (x*y) ≫ f = (x ≫ f)*(y ≫ f) := by
    apply (testEquiv A d L m T).injective
    apply Subtype.ext
    change baseLift A d L m T _ = baseLift A d L m T _
    rw [pull,lift_mul,lift_mul,pull,pull,MonObj.mul_comp]
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · have t := mul η[(D) r] η[(D) r]
    rw [MonObj.one_eq_one,one_mul] at t
    rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact (mul_left_cancel ((mul_one _).trans t)).symm
  · have t := mul (fst ((D) r) ((D) r)) (snd ((D) r) ((D) r))
    simp only [CategoryTheory.Hom.mul_def,lift_fst_snd,Category.id_comp,← lift_map] at t
    exact t
  · have ec : c = (geometricComparison A d L r).hom := (groupBaseIso_eval A d L r).symm
    unfold compareMap
    rw [comparison_natural,ef,ec,Iso.inv_hom_id_assoc]

theorem arithmetic_back (m k : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ (f : (D) (m+k) ⟶ (D) m), IsMonHom f ∧
      (q) (m+k) ≫ compareMap A d L f = ((q) m)^(p^k) := by
  have ex : ∃ (v : (Y) (m+k) ⟶ (Y) m), IsMonHom v ∧ (q) (m+k) ≫ v = ((q) m)^(p^k) := by
    rw [eq]
    exact ⟨backward A d m k,inferInstance,backward_eval A d m k⟩
  obtain ⟨v,iv,hv⟩ := ex
  obtain ⟨f,if',ef⟩ := descend_back A d L v _ hv
  exact ⟨f,if',by rw [ef,hv]⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
