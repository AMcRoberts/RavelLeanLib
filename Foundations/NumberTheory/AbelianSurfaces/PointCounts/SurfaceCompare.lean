import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceModel

/-! Descend morphisms between generic fibres to a common integer base. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.Compare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev Index := OrderDual (Finset (nonZeroDivisors ℤ))

def den (i : Index) : ℤ := ∏ r ∈ OrderDual.ofDual i, r.val
theorem ne (i : Index) : den i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun r _ => mem_nonZeroDivisors_iff_ne_zero.mp r.property)

theorem divides {i j : Index} (h : i ≤ j) : den j ∣ den i :=
  Finset.prod_dvd_prod_of_subset _ _ Subtype.val (show OrderDual.ofDual j ⊆ OrderDual.ofDual i from h)

variable (Y : Scheme.{0})
abbrev U (i : Index) : Y.Opens := toZ Y ⁻¹ᵁ (PrimeSpectrum.basicOpen (den i) : Z.Opens)

theorem smaller {i j : Index} (h : i ≤ j) : U Y i ≤ U Y j := by
  intro x hx
  change den j ∉ (toZ Y x : PrimeSpectrum ℤ).asIdeal
  intro mem
  obtain ⟨k,hk⟩ := divides h
  apply (show den i ∉ (toZ Y x : PrimeSpectrum ℤ).asIdeal from hx)
  rw [hk]
  exact Ideal.mul_mem_right _ _ mem

abbrev stages : Index ⥤ Scheme where
  obj i := (U Y i).toScheme
  map h := Y.homOfLE (smaller Y (leOfHom h))
  map_id i := Y.homOfLE_rfl (U Y i)
  map_comp f g := (Y.homOfLE_homOfLE (smaller Y (leOfHom f)) (smaller Y (leOfHom g))).symm

@[reassoc] theorem stages_ι {i j : Index} (h : i ⟶ j) :
    (stages Y).map h ≫ (U Y j).ι = (U Y i).ι := Y.homOfLE_ι (smaller Y (leOfHom h))

instance affine_ι (i : Index) : IsAffineHom (U Y i).ι := by
  let V : Z.Opens := PrimeSpectrum.basicOpen (den i)
  have aff : IsAffine V.toScheme := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of ℤ) (den i)
  have pb : IsPullback (toZ Y ∣_ V) (U Y i).ι V.ι (toZ Y) := by
    apply IsOpenImmersion.isPullback
    · exact (morphismRestrict_ι _ _).symm
    rw [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι]
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) pb (by infer_instance)

instance affine_map {i j : Index} (h : i ⟶ j) : IsAffineHom ((stages Y).map h) := by
  have : IsAffineHom ((stages Y).map h ≫ (U Y j).ι) := by rw [stages_ι]; infer_instance
  exact IsAffineHom.of_comp _ (U Y j).ι

abbrev generic := pullback (toZ Y) genericMap
abbrev first : generic Y ⟶ Y := pullback.fst (toZ Y) genericMap

theorem lands (i : Index) : Set.range (first Y) ⊆ (U Y i).ι.opensRange := by
  rintro _ ⟨x,rfl⟩
  rw [Scheme.Opens.opensRange_ι]
  change den i ∉ (toZ Y (first Y x) : PrimeSpectrum ℤ).asIdeal
  rw [← Scheme.Hom.comp_apply,pullback.condition]
  let q : PrimeSpectrum ℚ := pullback.snd (toZ Y) genericMap x
  change algebraMap ℤ ℚ (den i) ∉ q.asIdeal
  rw [Ideal.eq_bot_of_prime q.asIdeal]
  exact Int.cast_ne_zero.mpr (ne i)

def project (i : Index) : generic Y ⟶ (stages Y).obj i :=
  IsOpenImmersion.lift _ _ (lands Y i)

@[reassoc] lemma project_ι (i : Index) : project Y i ≫ (U Y i).ι = first Y :=
  IsOpenImmersion.lift_fac _ _ _

abbrev cone : Cone (stages Y) where
  pt := generic Y
  π := { app := project Y
         naturality := by
           intro i j h
           change 𝟙 _ ≫ project Y j = project Y i ≫ (stages Y).map h
           rw [Category.id_comp,← cancel_mono (U Y j).ι,Category.assoc,
             stages_ι,project_ι,project_ι] }

abbrev into (s : Cone (stages Y)) : s.pt ⟶ Y :=
  s.π.app ⊤ ≫ (U Y ⊤).ι

lemma into_eq (s : Cone (stages Y)) (i : Index) : into Y s = s.π.app i ≫ (U Y i).ι := by
  let h : i ⟶ (⊤ : Index) := homOfLE le_top
  exact ((congrArg (fun f => f ≫ (U Y ⊤).ι) (s.w h)).symm.trans
    ((Category.assoc _ _ _).trans (congrArg (s.π.app i ≫ ·) (stages_ι Y h))))

private theorem global_unit (s : Cone (stages Y)) (r : nonZeroDivisors ℤ) :
    IsUnit (algebraMap ℤ (Γ(s.pt, ⊤)) r.val) := by
  let i := OrderDual.toDual ({r} : Finset (nonZeroDivisors ℤ))
  let g := into Y s ≫ toZ Y
  let T := Localization.Away r.val
  let j : base T ⟶ Z := Spec.map (CommRingCat.ofHom (algebraMap ℤ T))
  have cover : Set.range g ⊆ j.opensRange := by
    rintro _ ⟨x,rfl⟩
    change g x ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ T))
    rw [PrimeSpectrum.localization_away_comap_range T r.val]
    have eq : den i = r.val := Finset.prod_singleton _ _
    rw [← eq]
    unfold g
    rw [into_eq Y s i]
    exact (s.π.app i x).property
  let a := IsOpenImmersion.lift j g cover
  let f : CommRingCat.of T ⟶ Γ(s.pt, ⊤) := (Scheme.ΓSpecIso _).inv ≫ a.appTop
  have u := (IsLocalization.Away.algebraMap_isUnit (S := T) r.val).map f.hom
  simpa using u

def limitCone : IsLimit (cone Y) where
  lift s :=
    let q : ℚ →+* Γ(s.pt, ⊤) := IsLocalization.lift (global_unit Y s)
    pullback.lift (into Y s) (s.pt.toSpecΓ ≫ Spec.map (CommRingCat.ofHom q))
      (specZIsTerminal.hom_ext _ _)
  fac s i := by
    apply (cancel_mono (U Y i).ι).mp
    rw [Category.assoc,show (cone Y).π.app i ≫ (U Y i).ι = first Y from project_ι _ _]
    exact (pullback.lift_fst _ _ _).trans (into_eq Y s i)
  uniq s m h := by
    apply (cancel_mono (first Y)).mp
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    rw [← project_ι Y ⊤,← Category.assoc]
    exact congrArg (· ≫ (U Y ⊤).ι) (h ⊤)


def structureCone : stages Y ⟶ (Functor.const Index).obj Z where
  app i := toZ ((stages Y).obj i)
  naturality _ _ _ := specZIsTerminal.hom_ext _ _

variable [CompactSpace Y] [LocallyOfFiniteType (toZ Y)]
local instance noeth : IsNoetherian Y where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (toZ Y)

local instance stage_noeth (i : Index) : IsNoetherian ((stages Y).obj i) := by
  have cp : CompactSpace (U Y i).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have loc : IsLocallyNoetherian (U Y i).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (U Y i).ι
  exact { }

variable (X : Scheme.{0}) [LocallyOfFiniteType (toZ X)]

theorem descend (f : generic Y ⟶ X) :
    ∃ i : Index, ∃ g : (stages Y).obj i ⟶ X, project Y i ≫ g = f := by
  obtain ⟨i,g,e,_⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (stages Y) (structureCone Y) (toZ X) (cone Y) (limitCone Y) f (by
      apply NatTrans.ext
      funext i
      exact specZIsTerminal.hom_ext _ _)
  exact ⟨i,g,e⟩

theorem shrink (i : Index) (f g : (stages Y).obj i ⟶ X)
    (eq : project Y i ≫ f = project Y i ≫ g) :
    ∃ j : Index, ∃ p : j ⟶ i, (stages Y).map p ≫ f = (stages Y).map p ≫ g :=
  Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (stages Y) (structureCone Y) (toZ X) (cone Y) (limitCone Y)
    f g (specZIsTerminal.hom_ext _ _) (specZIsTerminal.hom_ext _ _) eq

omit [CompactSpace Y] [LocallyOfFiniteType (toZ Y)] [LocallyOfFiniteType (toZ X)] in
private theorem move_into {i j : Index} (h : i ≤ j) (u : (stages Y).obj i ⟶ X) :
    ∃ b : (stages Y).obj i ⟶ (stages X).obj j, b ≫ (U X j).ι = u := by
  have sub : Set.range u ⊆ (U X j).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    rintro _ ⟨x,rfl⟩
    change den j ∉ (toZ X (u x) : PrimeSpectrum ℤ).asIdeal
    rw [← Scheme.Hom.comp_apply,specZIsTerminal.hom_ext (u ≫ toZ X) ((U Y i).ι ≫ toZ Y)]
    exact smaller Y h x.property
  exact ⟨IsOpenImmersion.lift _ _ sub,IsOpenImmersion.lift_fac _ _ _⟩

omit [CompactSpace Y] [LocallyOfFiniteType (toZ Y)] in
private theorem point_into {K : Type} [Field K] {i : Index}
    (good : (den i : K) ≠ 0) (x : base K ⟶ Y) :
    ∃ p : base K ⟶ (stages Y).obj i, p ≫ (U Y i).ι = x := by
  have sub : Set.range x ⊆ (U Y i).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    rintro _ ⟨y,rfl⟩
    change den i ∉ (toZ Y (x y) : PrimeSpectrum ℤ).asIdeal
    rw [← Scheme.Hom.comp_apply,specZIsTerminal.hom_ext (x ≫ toZ Y)
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ K)))]
    let z : PrimeSpectrum K := y
    change algebraMap ℤ K (den i) ∉ z.asIdeal
    rw [Ideal.eq_bot_of_prime z.asIdeal]
    exact good
  exact ⟨IsOpenImmersion.lift _ _ sub,IsOpenImmersion.lift_fac _ _ _⟩

variable [CompactSpace X]

theorem count_le (e : generic Y ≅ generic X) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [Finite K], (d : K) ≠ 0 →
      Nat.card (base K ⟶ Y) ≤ Nat.card (base K ⟶ X) := by
  obtain ⟨i,f,ef⟩ := descend Y X (e.hom ≫ first X)
  obtain ⟨j,g,eg⟩ := descend X Y (e.inv ≫ first Y)
  let k := i ⊓ j
  let ki : k ⟶ i := homOfLE inf_le_left
  obtain ⟨a,ha⟩ := move_into Y X (show k ≤ j from inf_le_right) ((stages Y).map ki ≫ f)
  have eq : project Y k ≫ a = e.hom ≫ project X j := by
    apply (cancel_mono (U X j).ι).mp
    rw [Category.assoc,ha,← Category.assoc,Category.assoc (e.hom),project_ι]
    exact (congrArg (· ≫ f) ((cone Y).w ki)).trans ef
  have pair : project Y k ≫ a ≫ g = project Y k ≫ (U Y k).ι := by
    rw [← Category.assoc,eq,Category.assoc,eg,Iso.hom_inv_id_assoc,project_ι]
  obtain ⟨l,h,small⟩ := shrink Y Y k _ _ pair
  refine ⟨den l,ne l,?_⟩
  intro K inst fin good
  let : Finite (base K ⟶ X) := finite_points K (toZ X)
  choose p hp using point_into Y good
  let F (x : base K ⟶ Y) := p x ≫ (stages Y).map h ≫ a ≫ (U X j).ι
  have back (x : base K ⟶ Y) : (p x ≫ (stages Y).map h ≫ a) ≫ g = x := by
    rw [Category.assoc,Category.assoc,small,stages_ι,hp]
  apply Nat.card_le_card_of_injective F
  intro x y same
  have e' : p x ≫ (stages Y).map h ≫ a = p y ≫ (stages Y).map h ≫ a := by
    apply (cancel_mono (U X j).ι).mp
    simp only [Category.assoc]
    exact same
  exact (back x).symm.trans ((congrArg (· ≫ g) e').trans (back y))

section Models

variable {A : Over (base ℚ)} (M N : Model A)

def identify : generic M.X ≅ generic N.X := by
  have e (P : Model A) : generic P.X ≅ A.left := by
    unfold generic
    refine pullback.congrHom (specZIsTerminal.hom_ext (toZ P.X) P.π) (rfl : genericMap = genericMap) ≪≫ ?_
    exact (Over.forget (base ℚ)).mapIso P.generic
  exact e M ≪≫ (e N).symm

theorem same_counts :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [Finite K], (d : K) ≠ 0 →
      count M K = count N K := by
  have ft (P : Model A) : LocallyOfFiniteType (toZ P.X) := by
    rw [specZIsTerminal.hom_ext (toZ P.X) P.π]
    exact P.finiteType
  have ftM := ft M
  have ftN := ft N
  have cm := M.compact
  have cn := N.compact
  obtain ⟨d,h,one⟩ := count_le M.X N.X (identify M N)
  obtain ⟨e,g,two⟩ := count_le N.X M.X (identify N M)
  refine ⟨d*e,mul_ne_zero h g,?_⟩
  intro K _ _ nz
  rw [Int.cast_mul] at nz
  exact le_antisymm (one K (left_ne_zero_of_mul nz)) (two K (right_ne_zero_of_mul nz))

end Models

#print axioms same_counts
#print axioms count_le
#print axioms descend
#print axioms shrink

#print axioms limitCone
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.Compare
