/- Ravel Project, various models
Objectwise quotient presheaves over the geometric base. These are
not asserted to be sheafifications or represented by abelian schemes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitIsogeny
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

abbrev sections (T : Variety) := Index → Additive (T ⟶ A)
def restrictFour {T S : Variety} (u : S ⟶ T) : sections A T →+ sections A S where
  toFun x i := Additive.ofMul (u ≫ (x i).toMul)
  map_zero' := funext fun _ => congrArg Additive.ofMul (MonObj.comp_one (M := A) u)
  map_add' x y := funext fun i => congrArg Additive.ofMul (MonObj.comp_mul u (x i).toMul (y i).toMul)

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem restrict_comp {T S R : Variety} (u : S ⟶ T) (v : R ⟶ S) (x : sections A T) :
    restrictFour A v (restrictFour A u x) = restrictFour A (v ≫ u) x :=
  funext fun i => congrArg Additive.ofMul (Category.assoc v u (x i).toMul).symm

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem restrict_id {T : Variety} (x : sections A T) :
    restrictFour A (𝟙 T) x = x :=
  funext fun i => congrArg Additive.ofMul (Category.id_comp (x i).toMul)

variable {T S R : Variety}
def constants (n : ℕ) (t : T ⟶ geometricPoint) :=
  (orbitKernel A b H n).map (restrictFour A t)

abbrev sectionsMod (n : ℕ) (t : T ⟶ geometricPoint) :=
  sections A T ⧸ constants A b H n t

def pullSections (n : ℕ) (t : T ⟶ geometricPoint) (s : S ⟶ geometricPoint)
    (u : S ⟶ T) (hu : u ≫ t = s) :
    sectionsMod A b H n t →+ sectionsMod A b H n s :=
  QuotientAddGroup.map _ _ (restrictFour A u) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,by rw [restrict_comp,hu]⟩)

theorem pull_id (n : ℕ) (t : T ⟶ geometricPoint) (x : sectionsMod A b H n t) :
    pullSections A b H n t t (𝟙 T) (Category.id_comp _) x = x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (constants A b H n t) x
  exact congrArg (QuotientAddGroup.mk' _) (restrict_id A y)

theorem pull_comp (n : ℕ) (t : T ⟶ geometricPoint) (s : S ⟶ geometricPoint)
    (r : R ⟶ geometricPoint) (u : S ⟶ T) (v : R ⟶ S)
    (hu : u ≫ t = s) (hv : v ≫ s = r) (x : sectionsMod A b H n t) :
    pullSections A b H n s r v hv (pullSections A b H n t s u hu x) =
      pullSections A b H n t r (v ≫ u) (by rw [Category.assoc,hu,hv]) x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (constants A b H n t) x
  exact congrArg (QuotientAddGroup.mk' _) (restrict_comp A u v y)

def sectionBack (n : ℕ) (t : T ⟶ geometricPoint) :
    sectionsMod A b H n t →+ sections A T :=
  QuotientAddGroup.lift _ (p^n • AddMonoidHom.id (sections A T) : sections A T →+ sections A T)
    (by
      rintro _ ⟨x,hx,rfl⟩
      change p^n • restrictFour A t x = 0
      rw [← map_nsmul,orbit_killed A b H n x hx,map_zero])

def specialize (n : ℕ) (t : T ⟶ geometricPoint) (u : geometricPoint ⟶ T)
    (h : u ≫ t = 𝟙 _) : sectionsMod A b H n t →+ orbitQuotient A b H n :=
  QuotientAddGroup.map _ _ (restrictFour A u) (by
    rintro _ ⟨x,hx,rfl⟩
    change restrictFour A u (restrictFour A t x) ∈ orbitKernel A b H n
    rwa [restrict_comp,h,restrict_id])

theorem specialize_back (n : ℕ) (t : T ⟶ geometricPoint) (u : geometricPoint ⟶ T)
    (h : u ≫ t = 𝟙 _) (x : sectionsMod A b H n t) :
    reverseOrbit A b H n (specialize A b H n t u h x) =
      restrictFour A u (sectionBack A b H n t x) := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (constants A b H n t) x
  exact (map_nsmul (restrictFour A u) _ _).symm

def genericColumn (j : Index) : sections A (baseObject A) :=
  Pi.single j (Additive.ofMul (universal A))

theorem generic_value (j : Index) (x : Points A) :
    restrictFour A (asOver A x) (genericColumn A j) = Pi.single j x := by
  funext i
  by_cases e : i = j
  · subst i
    change Additive.ofMul (asOver A x ≫ (genericColumn A j j).toMul) = _
    rw [genericColumn,Pi.single_eq_same,Pi.single_eq_same]
    exact congrArg Additive.ofMul (universal_eval A x)
  · change Additive.ofMul (asOver A x ≫ (genericColumn A j i).toMul) = _
    rw [genericColumn,Pi.single_eq_of_ne e,Pi.single_eq_of_ne e]
    exact congrArg Additive.ofMul (MonObj.comp_one (M := A) _)

/-- A single generic section per column suffices. Compatibility with all
morphisms between test schemes is stronger than what is used here. -/
theorem generic_return {n m : ℕ}
    (e : orbitQuotient A b H n ≃+ orbitQuotient A b H m)
    (v : Index → sectionsMod A b H m (baseMap A))
    (ev : ∀ j x, specialize A b H m (baseMap A) (asOver A x) (base_eval A x) (v j) =
      e (projectOrbit A b H n (Pi.single j x))) :
    geometricReturn A b H n m := by
  refine ⟨e,fun i j => ?_⟩
  let w := (sectionBack A b H m (baseMap A) (v j) i).toMul
  refine ⟨pullback.lift w.left (projection A) w.w,pullback.lift_snd _ _ _,fun x => ?_⟩
  have h := specialize_back A b H m (baseMap A) (asOver A x) (base_eval A x) (v j)
  rw [ev j x] at h
  have eq : asOver A x ≫ w = (corner A (throughOrbit A b H n m e) i j x).toMul :=
    congrArg Additive.toMul (congrFun h.symm i)
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,lift_fst]
    exact congrArg (fun f => f.left) eq
  · rw [Category.assoc,pullback.lift_snd,lift_snd,lift_snd]

theorem natural_return {n m : ℕ}
    (e : orbitQuotient A b H n ≃+ orbitQuotient A b H m)
    (P : sectionsMod A b H n (baseMap A) → sectionsMod A b H m (baseMap A))
    (nat : ∀ x z, specialize A b H m (baseMap A) (asOver A x) (base_eval A x) (P z) =
      e (specialize A b H n (baseMap A) (asOver A x) (base_eval A x) z)) :
    geometricReturn A b H n m := by
  apply generic_return A b H e
    (fun j => P (QuotientAddGroup.mk' _ (genericColumn A j)))
  intro j x
  rw [nat]
  exact congrArg e (congrArg (projectOrbit A b H n) (generic_value A j x))

theorem failure_separates_sections (sc : scalarGeometry A) (fail : ¬ allComparisons A b) :
    ∃ K : Subgroup Galois, IsOpen (K : Set Galois) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j, i < j →
        ∀ (e : orbitQuotient A b K (s j) ≃+ orbitQuotient A b K (s i))
          (P : sectionsMod A b K (s j) (baseMap A) → sectionsMod A b K (s i) (baseMap A)),
        ∃ x z, specialize A b K (s i) (baseMap A) (asOver A x) (base_eval A x) (P z) ≠
          e (specialize A b K (s j) (baseMap A) (asOver A x) (base_eval A x) z) := by
  obtain ⟨K,op,s,mono,sep⟩ := failure_depths A b sc fail
  refine ⟨K,op,s,mono,?_⟩
  intro i j lt e P
  by_contra! nat
  exact sep i j lt (natural_return A b K e P nat)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
