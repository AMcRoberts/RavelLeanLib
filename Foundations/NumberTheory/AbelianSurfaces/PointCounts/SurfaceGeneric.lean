import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceSpread

/-! Recover the specified rational variety from the glued charts. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.Atlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open scoped Classical
noncomputable section
variable {A : Over (base ℚ)} (a : Atlas A) (d : a.Cut)

def rationalCover : Scheme.OpenCover.{0} A.left :=
  A.left.openCoverOfIsOpenCover a.U (IsOpenCover.mk
    (top_unique fun x _ => Opens.mem_iSup.mpr (a.cover x)))

abbrev incl (i : a.I) : (a.patch d.val i).toScheme ⟶ a.glued d := colimit.ι (a.system d) i
instance incl_open (i : a.I) : IsOpenImmersion (a.incl d i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (a.system d) i))

def fromChart (i : a.I) : (a.U i).toScheme ⟶ a.X i := (a.chart i).inv ≫ a.lift i

theorem fromChart_base (i : a.I) :
    a.fromChart i ≫ a.π i = (a.U i).ι ≫ A.hom ≫ genericMap := by
  rw [fromChart,Category.assoc,(a.chart_square i).w,← a.compat]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem lands (i : a.I) : Set.range (a.fromChart i) ⊆ (a.patch d.val i).ι.opensRange := by
  rintro _ ⟨x,rfl⟩
  rw [Scheme.Opens.opensRange_ι]
  change d.val ∉ (a.π i (a.fromChart i x) : PrimeSpectrum ℤ).asIdeal
  rw [← Scheme.Hom.comp_apply,a.fromChart_base]
  let q : PrimeSpectrum ℚ := A.hom ((a.U i).ι x)
  change algebraMap ℤ ℚ d.val ∉ q.asIdeal
  rw [Ideal.eq_bot_of_prime q.asIdeal]
  exact Int.cast_ne_zero.mpr d.property.nz

def toPatch (i : a.I) : (a.U i).toScheme ⟶ (a.patch d.val i).toScheme :=
  IsOpenImmersion.lift _ _ (a.lands d i)

@[reassoc] lemma patch_eq (i : a.I) :
    a.toPatch d i ≫ (a.patch d.val i).ι = a.fromChart i :=
  IsOpenImmersion.lift_fac _ _ _

theorem patch_step {i j : a.I} (h : a.U i ≤ a.U j) :
    A.left.homOfLE h ≫ a.toPatch d j = a.toPatch d i ≫ a.step d h := by
  apply (cancel_mono (a.patch d.val j).ι).mp
  rw [Category.assoc,patch_eq,Category.assoc,step_incl,← Category.assoc,patch_eq]
  simp only [fromChart,Category.assoc,a.square,Iso.inv_hom_id_assoc]

def localMap (i : a.I) : (a.U i).toScheme ⟶ a.glued d := a.toPatch d i ≫ a.incl d i

lemma local_restrict {i j : a.I} (h : a.U i ≤ a.U j) :
    A.left.homOfLE h ≫ a.localMap d j = a.localMap d i := by
  have w : a.step d h ≫ a.incl d j = a.incl d i :=
    colimit.w (a.system d) (homOfLE (show i ≤ j from h))
  rw [localMap,← Category.assoc,a.patch_step,Category.assoc,w]
  rfl

theorem local_overlap (i j : a.I) :
    pullback.fst (a.U i).ι (a.U j).ι ≫ a.localMap d i =
    pullback.snd (a.U i).ι (a.U j).ι ≫ a.localMap d j := by
  obtain ⟨k,hk⟩ := a.meet i j
  have hi : a.U k ≤ a.U i := hk.le.trans inf_le_left
  have hj : a.U k ≤ a.U j := hk.le.trans inf_le_right
  have pb : IsPullback (A.left.homOfLE hi) (A.left.homOfLE hj) (a.U i).ι (a.U j).ι := by
    apply IsOpenImmersion.isPullback
    · simp
    ext x
    simp [hk]
    exact fun _ => x.property
  apply (cancel_epi pb.isoPullback.hom).mp
  rw [← Category.assoc,pb.isoPullback_hom_fst,← Category.assoc,pb.isoPullback_hom_snd,
    a.local_restrict,a.local_restrict]

def rationalMap : A.left ⟶ a.glued d :=
  (a.rationalCover).glueMorphisms (a.localMap d) (a.local_overlap d)

@[reassoc] theorem rationalMap_chart (i : a.I) :
    (a.U i).ι ≫ a.rationalMap d = a.localMap d i :=
  (a.rationalCover).ι_glueMorphisms (a.localMap d) (a.local_overlap d) i

set_option backward.isDefEq.respectTransparency false in
theorem rationalMap_base :
    a.rationalMap d ≫ a.structureMap d = A.hom ≫ genericMap := by
  apply (a.rationalCover).hom_ext
  intro i
  change (a.U i).ι ≫ a.rationalMap d ≫ a.structureMap d = (a.U i).ι ≫ A.hom ≫ genericMap
  rw [a.rationalMap_chart_assoc,localMap,incl,Category.assoc,structure_apply,
    patch_eq_assoc,fromChart_base]

theorem generic_chart (i : a.I) :
    IsPullback (a.toPatch d i) ((a.U i).ι ≫ A.hom)
      (a.incl d i ≫ a.structureMap d) genericMap := by
  have b : IsPullback (a.fromChart i) ((a.U i).ι ≫ A.hom) (a.π i) genericMap := by
    refine (a.chart_square i).of_iso (a.chart i) (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · simp [fromChart]
    · exact (Category.comp_id _).trans (a.compat i).symm
    · simp
    · simp
  have c : IsPullback (a.toPatch d i) (𝟙 _) (a.patch d.val i).ι (a.fromChart i) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [patch_eq,Category.id_comp]⟩
  have q := c.paste_vert b
  rw [Category.id_comp] at q
  have ai : a.incl d i ≫ a.structureMap d = (a.patch d.val i).ι ≫ a.π i := a.structure_apply d i
  rw [ai]
  exact q

theorem chart_preimage (i : a.I) :
    a.rationalMap d ⁻¹ᵁ (a.incl d i).opensRange = (a.U i).ι.opensRange := by
  rw [Scheme.Opens.opensRange_ι]
  ext x
  change (∃ v, a.incl d i v = a.rationalMap d x) ↔ x ∈ a.U i
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨j,hj⟩ := a.cover x
    let y : (a.U j).toScheme := ⟨x,hj⟩
    have same : a.incl d i v = a.incl d j (a.toPatch d j y) := by
      rw [hv]
      change (a.rationalMap d) ((a.U j).ι y) = _
      rw [← Scheme.Hom.comp_apply,rationalMap_chart]
      rfl
    obtain ⟨k,ki,kj,w,_,hw⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (a.system d)
      (i := i) (j := j) (xi := v) (xj := a.toPatch d j y)).mp same
    let h : a.U k ≤ a.U j := leOfHom kj
    have mem : a.lift j ((a.chart j).inv y) ∈ Set.range (a.arrow h) := by
      change (a.fromChart j) y ∈ _
      rw [← a.patch_eq d j,Scheme.Hom.comp_apply]
      change a.step d h w = a.toPatch d j y at hw
      exact ⟨w.val,(a.step_apply d h w).symm.trans (congrArg Subtype.val hw)⟩
    have inK := (a.generic_range h _).mp mem
    have yy : (a.chart j).hom ((a.chart j).inv y) = y := by
      rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]; rfl
    rw [yy] at inK
    exact (show a.U k ≤ a.U i from leOfHom ki) inK
  intro hi
  let y : (a.U i).toScheme := ⟨x,hi⟩
  exact ⟨a.toPatch d i y,congrArg (fun f : (a.U i).toScheme ⟶ a.glued d => f y)
    (a.rationalMap_chart d i).symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem rational_pullback :
    IsPullback (a.rationalMap d) A.hom (a.structureMap d) genericMap := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (Scheme.IsLocallyDirected.openCover (a.system d))
  intro i
  have pb : IsPullback (a.U i).ι (a.toPatch d i) (a.rationalMap d) (a.incl d i) :=
    (IsOpenImmersion.isPullback (a.toPatch d i) (a.U i).ι (a.incl d i) (a.rationalMap d)
      (a.rationalMap_chart d i) (a.chart_preimage d i)).flip
  change IsPullback (pullback.snd (a.rationalMap d) (a.incl d i))
    (pullback.fst _ _ ≫ A.hom) (a.incl d i ≫ a.structureMap d) genericMap
  refine (a.generic_chart d i).of_iso pb.isoPullback (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,pb.isoPullback_hom_snd]
  · rw [Iso.refl_hom,Category.comp_id,← Category.assoc,pb.isoPullback_hom_fst]
  · simp
  · simp

def generic_iso :
    (Over.pullback genericMap).obj (Over.mk (a.structureMap d)) ≅ A := by
  let h := a.rational_pullback d
  refine (Over.isoMk (f := A) (g := (Over.pullback genericMap).obj (Over.mk (a.structureMap d)))
    h.isoPullback ?_).symm
  exact h.isoPullback_hom_snd

instance compact_glued : CompactSpace (a.glued d) := by
  have each (i : a.I) : CompactSpace (a.patch d.val i).toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (a.patch d.val i : Set (a.X i)))
  rw [← isCompact_univ_iff]
  have all : (Set.univ : Set (a.glued d)) = ⋃ i, Set.range (a.incl d i) := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,y,h⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (a.system d) x
    exact Set.mem_iUnion.mpr ⟨i,y,h⟩
  rw [all]
  exact isCompact_iUnion (fun i => isCompact_range (a.incl d i).continuous)

open scoped CategoryTheory.MonObj in
theorem smooth_spread (X : Over (base ℚ)) [GrpObj X] [IsProper X.hom]
    [GeometricallyIntegral X.hom] :
    ∃ (Y : Scheme) (π : Y ⟶ Z), CompactSpace Y ∧ Smooth π ∧
      Nonempty ((Over.pullback genericMap).obj (Over.mk π) ≅ X) := by
  obtain ⟨b⟩ := integral_atlas X
  obtain ⟨r,hr⟩ := b.compatible
  let u : b.Cut := ⟨r,hr⟩
  exact ⟨b.glued u,b.structureMap u,b.compact_glued u,b.smooth_glued u,⟨b.generic_iso u⟩⟩

#print axioms smooth_spread
#print axioms rational_pullback
#print axioms generic_chart
#print axioms chart_preimage
#print axioms rationalMap_base
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.Atlas
