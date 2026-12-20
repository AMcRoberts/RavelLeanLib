/- Ravel Project, various models
Glue the finite invariant charts by their actual intersection maps.
The indexing poset retains the affine opens in the target of [p^n]. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartIntersection
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] projection_proper

theorem directed_of_meets {J : Type} [PartialOrder J] [Min J]
    (D : J ⥤ Scheme.{0}) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (D.map f)]
    (l : ∀ i j : J, i ⊓ j ≤ i) (r : ∀ i j : J, i ⊓ j ≤ j)
    (meet : ∀ {i j k} (a : i ⟶ k) (b : j ⟶ k),
      Set.range (D.map (homOfLE (l i j) ≫ a)) = Set.range (D.map a) ∩ Set.range (D.map b)) :
    (D ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k a b x y e
    change D.map a x = D.map b y at e
    have mem : D.map a x ∈ Set.range (D.map (homOfLE (l i j) ≫ a)) := by
      rw [meet a b]
      exact ⟨⟨x,rfl⟩,⟨y,e.symm⟩⟩
    obtain ⟨z,hz⟩ := mem
    refine ⟨i ⊓ j,homOfLE (l i j),homOfLE (r i j),z,?_,?_⟩
    · rw [Functor.map_comp,Scheme.Hom.comp_apply] at hz
      exact (D.map a).isOpenEmbedding.injective hz
    · rw [Subsingleton.elim (homOfLE (l i j) ≫ a) (homOfLE (r i j) ≫ b),
        Functor.map_comp,Scheme.Hom.comp_apply] at hz
      exact (D.map b).isOpenEmbedding.injective (hz.trans e)

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
def Box := {W : Index → (baseExt A).Opens // ∀ i, IsAffineOpen (W i)}
instance : PartialOrder (Box A) := inferInstanceAs (PartialOrder (Subtype _))
instance : CoeOut (Box A) (Index → (baseExt A).Opens) := ⟨Subtype.val⟩
def boxOpen (U : Box A) : Index → (baseExt A).Opens := U.val

instance : Min (Box A) where
  min U V := by
    have : (baseExt A).IsSeparated := by
      rw [Scheme.isSeparated_iff,← terminal.comp_from (projection A)]
      infer_instance
    exact ⟨U.val ⊓ V.val,fun i => (U.property i).inf (V.property i)⟩

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem box_left (U V : Box A) : U ⊓ V ≤ U := show U.val ⊓ V.val ≤ U.val from inf_le_left
omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem box_right (U V : Box A) : U ⊓ V ≤ V := show U.val ⊓ V.val ≤ V.val from inf_le_right

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
abbrev upstairs (U : Box A) := chartSpace A (prePatches A U.val (p^n))
abbrev downstairs (U : Box A) :=
  localQuotient A d.basis H n (pre_stable (p := p) A n U.val)

include d in
theorem upstairs_affine (U : Box A) : IsAffine (upstairs (p := p) A n U) := by
  have : IsFinite (affineMap A (p^n) 0) := multiplication_finite A d n
  exact four_affine (fun i => patch A (prePatches A U.val (p^n) i))
    (fun i => (U.property i).preimage (affineMap A (p^n) 0))

def downMap {U V : Box A} (f : U ⟶ V) :
    downstairs A d H n U ⟶ downstairs A d H n V :=
  letI := upstairs_affine A d n U
  descendInclusion A d.basis H n (pre_stable (p := p) A n U.val)
    (pre_stable (p := p) A n V.val) (pre_le A (p^n) (show U.val ≤ V.val from leOfHom f))

instance down_open {U V : Box A} (f : U ⟶ V) : IsOpenImmersion (downMap A d H n f) := by
  have := upstairs_affine A d n U
  have := upstairs_affine A d n V
  exact quotient_open _ _ _ _ _ _ _

theorem down_comp {U V W : Box A} (f : U ⟶ V) (g : V ⟶ W) :
    downMap A d H n f ≫ downMap A d H n g = downMap A d H n (f ≫ g) := by
  have := upstairs_affine A d n U
  have := upstairs_affine A d n V
  unfold downMap
  exact quotient_cocycle _ _ _ _ _ _ _ _ _

def quotientDiagram : Box A ⥤ Scheme.{0} where
  obj := downstairs A d H n
  map := downMap A d H n
  map_comp f g := (down_comp A d H n f g).symm
  map_id U := by
    rw [← cancel_mono (downMap A d H n (𝟙 U)),down_comp,Category.id_comp,Category.id_comp]

instance diagram_open {i j : Box A} (f : i ⟶ j) :
    IsOpenImmersion ((quotientDiagram A d H n).map f) := down_open A d H n f

instance diagram_directed : (quotientDiagram A d H n ⋙ Scheme.forget).IsLocallyDirected := by
  apply directed_of_meets _ (box_left A) (box_right A)
  intro i j k a b
  have := upstairs_affine A d n i
  have := upstairs_affine A d n j
  have := upstairs_affine A d n k
  have : IsAffine (chartSpace A (prePatches A i.val (p^n) ⊓ prePatches A j.val (p^n))) := upstairs_affine A d n (i ⊓ j)
  exact quotient_range_inf A d.basis H n (pre_stable (p := p) A n i.val)
    (pre_stable (p := p) A n j.val) (pre_stable (p := p) A n k.val)
    (pre_le A (p^n) (show i.val ≤ k.val from leOfHom a))
    (pre_le A (p^n) (show j.val ≤ k.val from leOfHom b))

def orbitScheme : Scheme.{0} := colimit (quotientDiagram A d H n)
def quotientCover : (orbitScheme A d H n).OpenCover :=
  Scheme.IsLocallyDirected.openCover (quotientDiagram A d H n)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
