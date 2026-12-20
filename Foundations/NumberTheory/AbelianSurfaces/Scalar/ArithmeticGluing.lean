/- Ravel Project, various models
Effectivity on the underlying scheme. Two open covers by the same
geometric charts give the canonical scalar-extension isomorphism. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticAtlas
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem recognize_atlas {J : Type} [PartialOrder J] (F : J ⥤ Scheme.{0})
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] (c : Cocone F)
    (op : ∀ i, IsOpenImmersion (c.ι.app i))
    (cover : ∀ x : c.pt, ∃ i, x ∈ Set.range (c.ι.app i))
    (common : ∀ i j (x : F.obj i) (y : F.obj j), c.ι.app i x = c.ι.app j y →
      ∃ k, k ≤ i ∧ k ≤ j ∧ c.ι.app i x ∈ Set.range (c.ι.app k)) :
    IsIso (colimit.desc F c) := by
  let f := colimit.desc F c
  have r (i : J) : colimit.ι F i ≫ f = c.ι.app i := colimit.ι_desc _ _
  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨i,u,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    obtain ⟨j,v,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,r,r] at e
    obtain ⟨k,l,h,z,hz⟩ := common i j u v e
    apply (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mpr
    refine ⟨k,homOfLE l,homOfLE h,z,?_,?_⟩
    · exact (c.ι.app i).isOpenEmbedding.injective ((congrArg (fun m => m z) (c.w (homOfLE l))).trans hz)
    · exact (c.ι.app j).isOpenEmbedding.injective ((congrArg (fun m => m z) (c.w (homOfLE h))).trans (hz.trans e))
  have : IsOpenImmersion f := by
    apply IsOpenImmersion.of_forall_source_exists _ inj
    intro x
    obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    exact ⟨_,colimit.ι F i,inferInstance,⟨y,hy⟩,by rw [r]; exact op i⟩
  apply AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top f
  apply top_unique
  intro x _
  obtain ⟨i,y,hy⟩ := cover x
  exact ⟨colimit.ι F i y,(congrArg (fun h => h y) (r i)).trans hy⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "H" => L.fixingSubgroup
abbrev oldChart (U : QBox A) := boxMap A d (H) n (extendBox A U)
def oldCone : Cocone (geoDiagram A d L n) :=
  ⟨orbitScheme A d (H) n,⟨oldChart A d L n,
    fun _ _ f => (geo_comp L A d n (leOfHom f)).trans (Category.comp_id _).symm⟩⟩

theorem rational_cover (x : orbitScheme A d (H) n) :
    ∃ U : QBox A, x ∈ Set.range (oldChart A d L n U) := by
  obtain ⟨a,rfl⟩ := global_onto A d (H) n x
  choose W aff mem _ using fun i => exists_isAffineOpen_mem_and_subset
    (show rationalPower A (p^n) (rationalCoord A i a) ∈ (⊤ : A.left.Opens) from Set.mem_univ _)
  let U : QBox A := ⟨W,aff⟩
  obtain ⟨z,rfl⟩ := (rational_member A U (p^n) a).mpr mem
  exact ⟨U,_,(congrArg (fun h => h z) (forward_restrict A d (H) n (extendBox A U))).symm⟩

instance oldAssembly : IsIso (colimit.desc _ (oldCone A d L n)) := by
  apply recognize_atlas _ _ (fun i => inferInstanceAs (IsOpenImmersion (oldChart A d L n i)))
    (rational_cover A d L n)
  intro i j x y eq
  obtain ⟨W,a,b,z,h,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
    (quotientDiagram A d (H) n)).mp eq
  have le : W ≤ extendBox A (i ⊓ j) := by
    change W.val ≤ (extendBox A i).val ⊓ (extendBox A j).val
    exact le_inf (leOfHom a) (leOfHom b)
  let F := quotientDiagram A d (H) n
  refine ⟨i ⊓ j,qleft A i j,qright A i j,F.map (homOfLE le) z,?_⟩
  exact (congrArg (fun u => u z) (colimit.w F (homOfLE le))).trans
    ((congrArg (fun u => u z) (colimit.w F a)).symm.trans
      (congrArg (fun w => oldChart A d L n i w) h))

abbrev changed := pullback (fieldModelBase A d L n) (fieldExtension L)
abbrev toField := pullback.fst (fieldModelBase A d L n) (fieldExtension L)
abbrev toClosure := pullback.snd (fieldModelBase A d L n) (fieldExtension L)
def changedChart (U : QBox A) : (geoDiagram A d L n).obj U ⟶ changed A d L n :=
  pullback.lift (arithProjection A d L n U ≫ fieldIn A d L n U)
    (oldChart A d L n U ≫ orbitBase A d (H) n) (by
      rw [Category.assoc,fieldIn_base]; exact (effective_chart A d L n U).w)

theorem changed_square (U : QBox A) : IsPullback (arithProjection A d L n U)
    (changedChart A d L n U) (fieldIn A d L n U) (toField A d L n) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_snd,fieldIn_base]
  exact effective_chart A d L n U

instance changed_open (U : QBox A) : IsOpenImmersion (changedChart A d L n U) :=
  MorphismProperty.of_isPullback (changed_square A d L n U) inferInstance

def changedCone : Cocone (geoDiagram A d L n) where
  pt := changed A d L n
  «ι» := {
    app := changedChart A d L n
    naturality := by
      intro U V f
      have e : arithArrow L A d n (leOfHom f) ≫ fieldIn A d L n V =
          fieldIn A d L n U := colimit.w (fieldDiagram A d L n) f
      have h : geoArrow L A d n (leOfHom f) ≫ changedChart A d L n V = changedChart A d L n U := by
        apply pullback.hom_ext
        · rw [Category.assoc,changedChart,changedChart,pullback.lift_fst,pullback.lift_fst,
            ← Category.assoc,restriction_square,Category.assoc,e]
        · rw [Category.assoc,changedChart,changedChart,pullback.lift_snd,pullback.lift_snd,
            ← Category.assoc,oldChart,geo_comp]
      exact h.trans (Category.comp_id _).symm }

instance changedAssembly : IsIso (colimit.desc _ (changedCone A d L n)) := by
  apply recognize_atlas _ _ (fun i => changed_open A d L n i)
  · intro x
    obtain ⟨i,y,h⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (fieldDiagram A d L n)
      (toField A d L n x)
    exact ⟨i,(pull_range (changed_square A d L n i).flip).ge ⟨y,h⟩⟩
  intro i j x y e
  have q : fieldIn A d L n i (arithProjection A d L n i x) =
      fieldIn A d L n j (arithProjection A d L n j y) :=
    (congrArg (fun u => u x) (changed_square A d L n i).w).trans
      ((congrArg (toField A d L n) e).trans (congrArg (fun u => u y) (changed_square A d L n j).w).symm)
  obtain ⟨k,f,g,z,h,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (fieldDiagram A d L n)).mp q
  refine ⟨k,leOfHom f,leOfHom g,(pull_range (changed_square A d L n k).flip).ge ⟨z,?_⟩⟩
  exact (congrArg (fun t => t z) (colimit.w (fieldDiagram A d L n) f)).symm.trans
    ((congrArg (fieldIn A d L n i) h).trans (congrArg (fun t => t x) (changed_square A d L n i).w))

def modelIso : orbitScheme A d (H) n ≅ changed A d L n :=
  (asIso (colimit.desc _ (oldCone A d L n))).symm ≪≫ asIso (colimit.desc _ (changedCone A d L n))

theorem model_over : (modelIso A d L n).hom ≫ toClosure A d L n = orbitBase A d (H) n := by
  apply (cancel_epi (colimit.desc _ (oldCone A d L n))).mp
  change colimit.desc _ (oldCone A d L n) ≫ (inv (colimit.desc _ (oldCone A d L n)) ≫ colimit.desc _ (changedCone A d L n)) ≫ _ = _
  rw [Category.assoc,IsIso.hom_inv_id_assoc]
  apply colimit.hom_ext
  intro U
  rw [← Category.assoc,← Category.assoc,colimit.ι_desc,colimit.ι_desc]
  exact pullback.lift_snd _ _ _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
