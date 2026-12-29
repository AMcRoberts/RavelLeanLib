import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceIntegralCover

/-! Glue the full finite chart diagram over one common open base. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.Atlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Classical
noncomputable section

variable {A : Over (base ℚ)} (a : Atlas A)
instance order : Preorder a.I where
  le i j := a.U i ≤ a.U j
  le_refl _ := le_rfl
  le_trans _ _ _ h k := h.trans k

abbrev Cut := {d : ℤ // a.Compatible d}
variable (d : a.Cut)

def step {i j : a.I} (h : a.U j ≤ a.U i) :
    (a.patch d.val j).toScheme ⟶ (a.patch d.val i).toScheme :=
  (a.arrow h).resLE _ _ (by
    intro x hx
    change d.val ∉ (a.π i (a.arrow h x) : PrimeSpectrum ℤ).asIdeal
    rw [a.triangle_apply h]
    exact hx)

@[reassoc] theorem step_incl {i j : a.I} (h : a.U j ≤ a.U i) :
    a.step d h ≫ (a.patch d.val i).ι = (a.patch d.val j).ι ≫ a.arrow h :=
  Scheme.Hom.resLE_comp_ι _ _

theorem step_apply {i j : a.I} (h : a.U j ≤ a.U i) (x : (a.patch d.val j).toScheme) :
    (a.step d h x).val = a.arrow h x.val := Scheme.Hom.coe_resLE_apply _ _ _

instance step_open {i j : a.I} (h : a.U j ≤ a.U i) : IsOpenImmersion (a.step d h) := by
  have : IsOpenImmersion (a.step d h ≫ (a.patch d.val i).ι) := by
    rw [step_incl]; exact d.property.openMaps h
  exact IsOpenImmersion.of_comp _ (a.patch d.val i).ι

def system : a.I ⥤ Scheme where
  obj i := (a.patch d.val i).toScheme
  map f := a.step d (leOfHom f)
  map_id i := by
    apply (cancel_mono (a.patch d.val i).ι).mp
    rw [step_incl,Category.id_comp]
    change (a.patch d.val i).ι ≫ a.arrow (le_refl (a.U i)) = _
    rw [a.arrow_id,Category.comp_id]
  map_comp {i j k} f g := by
    apply (cancel_mono (a.patch d.val k).ι).mp
    rw [step_incl,Category.assoc,step_incl,step_incl_assoc,a.arrow_comp]

instance system_open {i j : a.I} (f : i ⟶ j) : IsOpenImmersion ((a.system d).map f) :=
  a.step_open d (leOfHom f)

instance directed : (a.system d ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k f g x y e
    let h : a.U i ≤ a.U k := leOfHom f
    let r : a.U j ≤ a.U k := leOfHom g
    change (a.patch d.val i).toScheme.carrier at x
    change (a.patch d.val j).toScheme.carrier at y
    change a.step d h x = a.step d r y at e
    have eq : a.arrow h x.val = a.arrow r y.val := by
      rw [← a.step_apply d h x,← a.step_apply d r y,e]
    obtain ⟨l,hl⟩ := a.meet i j
    let p : a.U l ≤ a.U i := hl.le.trans inf_le_left
    let q : a.U l ≤ a.U j := hl.le.trans inf_le_right
    have inK : a.arrow h x.val ∈ a.patch d.val k := by
      rw [← a.step_apply d h x]
      exact (a.step d h x).property
    obtain ⟨z,hz⟩ := d.property.intersections h r hl _ inK ⟨_,rfl⟩ ⟨_,eq.symm⟩
    have inL : z ∈ a.patch d.val l := by
      change d.val ∉ (a.π l z : PrimeSpectrum ℤ).asIdeal
      rw [← a.triangle_apply (p.trans h),hz]
      exact inK
    let z' : (a.patch d.val l).toScheme := ⟨z,inL⟩
    refine ⟨l,homOfLE p,homOfLE q,z',?_,?_⟩
    · change a.step d p z' = x
      apply (a.step d h).isOpenEmbedding.injective
      apply Subtype.ext
      rw [a.step_apply,a.step_apply,a.step_apply,← Scheme.Hom.comp_apply,a.arrow_comp]
      exact hz
    change a.step d q z' = y
    apply (a.step d r).isOpenEmbedding.injective
    apply Subtype.ext
    rw [a.step_apply,a.step_apply,a.step_apply,← Scheme.Hom.comp_apply,a.arrow_comp,← eq]
    exact hz

abbrev glued := colimit (a.system d)

theorem step_base {i j : a.I} (h : a.U i ≤ a.U j) :
    a.step d h ≫ (a.patch d.val j).ι ≫ a.π j = (a.patch d.val i).ι ≫ a.π i := by
  rw [step_incl_assoc,triangle]

def gluing : Cocone (a.system d) where
  pt := Z
  ι := { app := fun i => (a.patch d.val i).ι ≫ a.π i
         naturality := by
            intro i j f
            exact (a.step_base d (leOfHom f)).trans (Category.comp_id _).symm }

def structureMap : a.glued d ⟶ Z := colimit.desc _ (a.gluing d)

@[reassoc] theorem structure_apply (i : a.I) :
    colimit.ι (a.system d) i ≫ a.structureMap d = (a.patch d.val i).ι ≫ a.π i :=
  colimit.ι_desc (a.gluing d) i

set_option backward.isDefEq.respectTransparency false in
instance smooth_glued : Smooth (a.structureMap d) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0})
    (Scheme.IsLocallyDirected.openCover (a.system d))]
  intro i
  change Smooth (colimit.ι (a.system d) i ≫ a.structureMap d)
  rw [structure_apply]
  infer_instance

#print axioms directed
#print axioms smooth_glued
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.Atlas
