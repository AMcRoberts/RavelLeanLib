/- Ravel Project, various models
Identify the gluing of the upstairs charts with the fourth power.
A point in a pullback need not be determined by its coordinate points.
The proof uses the exact range of a pullback map instead. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GlobalReverse
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable (m : ℕ)

def preBox (U : Box A) := prePatches A U.val m
def sourceArrow {U V : Box A} (f : U ⟶ V) :
    chartSpace A (preBox A m U) ⟶ chartSpace A (preBox A m V) :=
  chartInclusion A (pre_le A m (show U.val ≤ V.val from leOfHom f))

instance source_open {U V : Box A} (f : U ⟶ V) :
    IsOpenImmersion (sourceArrow A m f) := chart_open _ _

theorem source_comp {U V W : Box A} (f : U ⟶ V) (g : V ⟶ W) :
    sourceArrow A m f ≫ sourceArrow A m g = sourceArrow A m (f ≫ g) :=
  chart_comp _ _ _

def sourceDiagram : Box A ⥤ Scheme.{0} where
  obj U := chartSpace A (preBox A m U)
  map := sourceArrow A m
  map_comp f g := (source_comp A m f g).symm
  map_id U := by
    rw [← cancel_mono (sourceArrow A m (𝟙 U)),source_comp,Category.id_comp,Category.id_comp]

instance source_diagram_open {i j : Box A} (f : i ⟶ j) :
    IsOpenImmersion ((sourceDiagram A m).map f) := source_open A m f

instance source_directed : (sourceDiagram A m ⋙ Scheme.forget).IsLocallyDirected := by
  apply directed_of_meets _ (box_left A) (box_right A)
  intro i j k a b
  exact chart_range_inf A (pre_le A m (show i.val ≤ k.val from leOfHom a))
    (pre_le A m (show j.val ≤ k.val from leOfHom b))

abbrev totalSpace := chartSpace A ⊤
abbrev enter (U : Box A) := chartInclusion A (le_top : preBox A m U ≤ ⊤)

theorem enter_comp {U V : Box A} (f : U ⟶ V) :
    sourceArrow A m f ≫ enter A m V = enter A m U := chart_comp _ _ _

def sourceCocone : Cocone (sourceDiagram A m) :=
  ⟨totalSpace A,⟨enter A m,fun _ _ f => (enter_comp A m f).trans (Category.comp_id _).symm⟩⟩

def sourceAssembly := colimit.desc _ (sourceCocone A m)

theorem assembly_chart (U : Box A) :
    colimit.ι (sourceDiagram A m) U ≫ sourceAssembly A m = enter A m U :=
  colimit.ι_desc (sourceCocone A m) U

theorem assembly_inj : Function.Injective (sourceAssembly A m) := by
  intro x y eq
  obtain ⟨U,a,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (sourceDiagram A m) x
  obtain ⟨V,b,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (sourceDiagram A m) y
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,assembly_chart,assembly_chart] at eq
  have hit : enter A m U a ∈ Set.range (enter A m (U ⊓ V)) := by
    have e : Set.range (enter A m (U ⊓ V)) =
        Set.range (enter A m U) ∩ Set.range (enter A m V) :=
      chart_range_inf A (le_top : preBox A m U ≤ ⊤) (le_top : preBox A m V ≤ ⊤)
    rw [e]; exact ⟨⟨a,rfl⟩,⟨b,eq.symm⟩⟩
  obtain ⟨z,hz⟩ := hit
  let l := homOfLE (box_left A U V)
  let r := homOfLE (box_right A U V)
  apply (Scheme.IsLocallyDirected.ι_eq_ι_iff (sourceDiagram A m)).mpr
  refine ⟨U ⊓ V,l,r,z,?_,?_⟩
  · apply (enter A m U).isOpenEmbedding.injective
    exact (congrArg (fun h => h z) (enter_comp A m l)).trans hz
  · apply (enter A m V).isOpenEmbedding.injective
    exact (congrArg (fun h => h z) (enter_comp A m r)).trans (hz.trans eq)

instance assembly_open : IsOpenImmersion (sourceAssembly A m) := by
  apply IsOpenImmersion.of_forall_source_exists _ (assembly_inj A m)
  intro x
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (sourceDiagram A m) x
  exact ⟨_,colimit.ι (sourceDiagram A m) i,inferInstance,⟨y,hy⟩,by rw [assembly_chart]; infer_instance⟩

open CartesianMonoidalCategory MonoidalCategory in
theorem tensor_hit {X Y Z W : ClosedVariety} (f : X ⟶ Y) (g : Z ⟶ W)
    (x : (Y ⊗ W).left) (l : (fst Y W).left x ∈ Set.range f.left)
    (r : (snd Y W).left x ∈ Set.range g.left) : x ∈ Set.range (f ⊗ₘ g).left :=
  (tensor_range f g).ge ⟨l,r⟩

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem chart_membership {V W : Index → (baseExt A).Opens} (e : V ≤ W)
    (z : chartSpace A W)
    (mem : ∀ i, (W i).ι ((fourProj (fun i => patch A (W i)) i).left z) ∈ V i) :
    z ∈ Set.range (chartInclusion A e) := by
  let f := patchInclusion A e
  exact tensor_hit (MonoidalCategoryStruct.tensorHom (f (.inl 0)) (f (.inl 1)))
    (MonoidalCategoryStruct.tensorHom (f (.inr 0)) (f (.inr 1))) z
    (tensor_hit (f (.inl 0)) (f (.inl 1)) _
      ((patch_range A e (.inl 0)).ge (mem (.inl 0))) ((patch_range A e (.inl 1)).ge (mem (.inl 1))))
    (tensor_hit (f (.inr 0)) (f (.inr 1)) _
      ((patch_range A e (.inr 0)).ge (mem (.inr 0))) ((patch_range A e (.inr 1)).ge (mem (.inr 1))))

theorem source_covers (z : totalSpace A) : ∃ U : Box A, z ∈ Set.range (enter A m U) := by
  let W : Index → (baseExt A).Opens := ⊤
  let x (i : Index) := (W i).ι ((fourProj (fun j => patch A (W j)) i).left z)
  choose V affine mem _ using fun i => exists_isAffineOpen_mem_and_subset
    (show affineMap A m 0 (x i) ∈ (⊤ : (baseExt A).Opens) from Set.mem_univ _)
  exact ⟨⟨V,affine⟩,chart_membership A (le_top : prePatches A V m ≤ W) z mem⟩

instance assembly_iso : IsIso (sourceAssembly A m) := by
  apply AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply top_unique
  intro z _
  obtain ⟨U,y,hy⟩ := source_covers A m z
  exact ⟨colimit.ι (sourceDiagram A m) U y,
    (congrArg (fun f => f y) (assembly_chart A m U)).trans hy⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
