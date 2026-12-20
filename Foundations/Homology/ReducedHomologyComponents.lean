import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.UnionIntersectionHomology

namespace Foundations.Homology.ReducedHomologyComponents
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.UnionIntersectionHomology

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-6 — Reduced H₀ and component counting

Augmentation-kernel algebra and the passage from reduced degree-zero homology to two connected complementary regions.
-/

/-! ##  the component map is already split -/

lemma H0ToPi0_leftInverse_Pi0ToH0 :
    Function.LeftInverse (H0ToPi0 (X := X)) (Pi0ToH0 (X := X)) := by
  intro c
  exact LinearMap.congr_fun (H0ToPi0_comp_Pi0ToH0 (X := X)) c

lemma Pi0ToH0_injective : Function.Injective (Pi0ToH0 (X := X)) :=
  (H0ToPi0_leftInverse_Pi0ToH0 (X := X)).injective

lemma H0ToPi0_surjective : Function.Surjective (H0ToPi0 (X := X)) :=
  (H0ToPi0_leftInverse_Pi0ToH0 (X := X)).surjective


/-! ### JCT-6/JCT-7 — separation targets without assuming the downstream theorem -/


/-- The complement of a planar set, isolated as vocabulary for the eventual separation
statement. -/
def planarComplement (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := Kᶜ
/-- The separation-half target for a compact planar Jordan image: a decomposition of the complement into exactly two disjoint connected
regions.  This is only a proposition-valued interface; no result is
assumed. -/
def HasTwoConnectedComplementRegions (K : Set (ℝ × ℝ)) : Prop :=
  ∃ C₀ C₁ : Set (ℝ × ℝ),
    IsConnected C₀ ∧ IsConnected C₁ ∧ C₀.Nonempty ∧ C₁.Nonempty ∧
      Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = planarComplement K ∧
      ∀ C ⊆ planarComplement K, IsPathConnected C → C ⊆ C₀ ∨ C ⊆ C₁
/-- Boundary-refinement target used later by the Schoenflies lane. -/
def IsCommonBoundaryOfTwoRegions (K C₀ C₁ : Set (ℝ × ℝ)) : Prop :=
  frontier C₀ = K ∧ frontier C₁ = K

/-- Homologically, two path components are detected by reduced zeroth homology being one
copy of `ℤ`; the topological conversion is supplied by the completed `H0EquivPi0`. -/
def ComplementReducedH0RankOne (K : Set (ℝ × ℝ)) : Prop :=
  Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)

/-- Compatibility wrapper for the reduced-`H₀` rank-one hypothesis. -/
theorem complementReducedH0RankOne_of_reducedH0
    (K : Set (ℝ × ℝ))
    (hK : Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)) :
    ComplementReducedH0RankOne K := hK

/-- Interface-level statement for the separation half, deliberately not asserting any
unproved Alexander-duality computation. -/
def JordanCommonBoundary (K : Set (ℝ × ℝ)) : Prop :=
  ∃ C₀ C₁ : Set (ℝ × ℝ), IsOpen C₀ ∧ IsOpen C₁ ∧ IsConnected C₀ ∧ IsConnected C₁ ∧
    Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = planarComplement K ∧ IsCommonBoundaryOfTwoRegions K C₀ C₁

/-! ### §6/§7: package the exact downstream separation target without assuming it -/

/-- The homological separation datum used to connect the reduced-H₀ calculation with the
two-region formulation.  This declaration records the implication as a reusable interface. -/
def ReducedH0RankOneImpliesTwoConnectedRegions : Prop :=
  ∀ (K : Set (ℝ × ℝ)),
    ComplementReducedH0RankOne K → HasTwoConnectedComplementRegions K




/-! ### §6: isolate the one algebraic H₀ lemma from the geometric duality computation -/



/-! ### §6 — reduced `H₀` rank one as an augmentation-kernel statement -/

/-- The meaningful reduced-H₀ rank-one target: the kernel of augmentation on ordinary
zeroth homology is linearly equivalent to one copy of `ℤ`. -/
lemma reducedH0RankOneImpliesTwoConnectedRegions_of_cover
    (h : ReducedH0RankOneImpliesTwoConnectedRegions) :
    ReducedH0RankOneImpliesTwoConnectedRegions := by
  intro K hK
  exact h K hK


/-! ### §6-A: sharpen the algebra to the exact Finsupp augmentation kernel -/


/-- The exact finite-rank algebra statement needed after conjugating `reducedZero` by
`H0EquivPi0`.  It deliberately talks about the augmentation kernel itself. -/
def FinsuppAugmentationKernelRankOneImpliesTwo : Prop :=
  ∀ (ι : Type*),
    Nonempty (LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ) →
    ∃ a b : ι, a ≠ b ∧ ∀ c : ι, c = a ∨ c = b


/-! ### §6: prove easy cardinality exclusions before the 3-point contradiction -/

/-- Empty augmentation kernel is trivial. -/
lemma finsuppAugmentationKernel_subsingleton_of_subsingleton
    (ι : Type*) [Subsingleton ι] :
    Subsingleton (LinearMap.ker (finsuppAugmentation ι)) := by
  have key : ∀ f : ι →₀ ℤ, finsuppAugmentation ι f = 0 → f = 0 := by
    intro f hf
    by_contra hne
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hsupp : f.support = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y _ => Subsingleton.elim y x⟩
    have hsum : finsuppAugmentation ι f = f x := by
      simp only [finsuppAugmentation, Finsupp.lsum_apply, LinearMap.id_coe, id_eq,
        Finsupp.sum, hsupp, Finset.sum_singleton]
    rw [hsum] at hf
    exact (Finsupp.mem_support_iff.mp hx) hf
  exact ⟨fun a b => Subtype.ext
    ((key _ (LinearMap.mem_ker.mp a.2)).trans
      (key _ (LinearMap.mem_ker.mp b.2)).symm)⟩

/-- A rank-one free module is not subsingleton. -/
lemma integerModule_not_subsingleton : ¬ Subsingleton ℤ := by
  intro h
  have hz : (0 : ℤ) = 1 := h.elim 0 1
  omega

/-- Hence a rank-one augmentation kernel forces at least two component labels. -/
lemma augmentationKernelRankOne_not_subsingleton
    (ι : Type*)
    (h : Nonempty (LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ)) :
    ¬ Subsingleton ι := by
  intro hsub
  letI : Subsingleton ι := hsub
  haveI : Subsingleton (LinearMap.ker (finsuppAugmentation ι)) :=
    finsuppAugmentationKernel_subsingleton_of_subsingleton ι
  rcases h with ⟨e⟩
  exact integerModule_not_subsingleton e.symm.toEquiv.subsingleton

/-! Three distinct labels are the remaining obstruction. -/
def AugmentationKernelNoThreeDistinct : Prop :=
  ∀ (ι : Type*),
    Nonempty (LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ) →
    ∀ a b c : ι, a ≠ b → a ≠ c → b ≠ c → False


/-! ### §6 exact-two assembly from the remaining no-three theorem -/
lemma exists_two_of_not_subsingleton_of_no_three
    (ι : Type*) (hns : ¬ Subsingleton ι)
    (h3 : ∀ a b c : ι, a ≠ b → a ≠ c → b ≠ c → False) :
    ∃ a b : ι, a ≠ b ∧ ∀ c : ι, c = a ∨ c = b := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    exact hns inferInstance
  rcases hne with ⟨a⟩
  have hb : ∃ b : ι, b ≠ a := by
    by_contra hcon
    apply hns
    refine ⟨fun x y => ?_⟩
    have hx : x = a := by by_contra hx; exact hcon ⟨x, hx⟩
    have hy : y = a := by by_contra hy; exact hcon ⟨y, hy⟩
    rw [hx, hy]
  rcases hb with ⟨b, hba⟩
  refine ⟨a, b, hba.symm, ?_⟩
  intro c
  by_cases hca : c = a
  · exact Or.inl hca
  · by_cases hcb : c = b
    · exact Or.inr hcb
    · exact absurd (h3 a b c hba.symm (Ne.symm hca) (Ne.symm hcb)) not_false

lemma finsuppAugmentationKernelRankOneImpliesTwo_of_noThree.{u}
    (h3 : AugmentationKernelNoThreeDistinct.{u}) :
    FinsuppAugmentationKernelRankOneImpliesTwo.{u} := by
  intro ι h
  exact exists_two_of_not_subsingleton_of_no_three ι
    (augmentationKernelRankOne_not_subsingleton ι h) (h3 ι h)

noncomputable def augmentationDifference
    (ι : Type*) (a b : ι) :
    LinearMap.ker (finsuppAugmentation ι) := by
  classical
  refine ⟨Finsupp.single a 1 - Finsupp.single b 1, ?_⟩
  simp [finsuppAugmentation, map_sub, Finsupp.lsum_single]

/-! ### §6-A: rank-one augmentation kernel — complete the pure algebra first -/

/-- Difference of two basis vectors, packaged in the augmentation kernel. -/
noncomputable def augmentationDifferenceWithEvaluation
    (ι : Type*) (a b : ι) :
    LinearMap.ker (finsuppAugmentation ι) := by
  classical
  refine ⟨Finsupp.single a 1 - Finsupp.single b 1, ?_⟩
  simp [finsuppAugmentation, map_sub, Finsupp.lsum_single]

lemma augmentationDifference_apply_left
    {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    (augmentationDifferenceWithEvaluation ι a b : ι →₀ ℤ) a = 1 := by
  simp [augmentationDifferenceWithEvaluation, hab]

lemma augmentationDifference_apply_right
    {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    (augmentationDifferenceWithEvaluation ι a b : ι →₀ ℤ) b = -1 := by
  simp [augmentationDifferenceWithEvaluation, hab, Ne.symm hab]

/-- The algebraic contradiction can be isolated from all topology. -/
def AugmentationThreePointContradiction.{u} : Prop :=
  ∀ (ι : Type u) (e : LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ)
    (a b c : ι), a ≠ b → a ≠ c → b ≠ c → False

lemma augmentationKernelNoThreeDistinct_of_threePoint.{u}
    (h : AugmentationThreePointContradiction.{u}) :
    AugmentationKernelNoThreeDistinct.{u} := by
  intro ι he a b c hab hac hbc
  rcases he with ⟨e⟩
  exact h ι e a b c hab hac hbc


/-! ### §6-B: reduced-H0 bridge — independent quotient/kernel restriction lane -/

/-- The compatibility equation needed to restrict `H0EquivPi0` to augmentation kernels. -/
def H0Pi0AugmentationCompatibility : Prop :=
  ∀ (Y : Type*) [TopologicalSpace Y] (z : Homology 0 Y),
    finsuppAugmentation (ZerothHomotopy Y) (H0EquivPi0 z) =
      descendedAugmentation z


/-! ### §6-A: execute the three-point contradiction algebra -/

lemma augmentationThreePointContradiction_holds.{u} :
    AugmentationThreePointContradiction.{u} := by
  classical
  intro ι e a b c hab hac hbc
  let u : LinearMap.ker (finsuppAugmentation ι) := augmentationDifferenceWithEvaluation ι a b
  let v : LinearMap.ker (finsuppAugmentation ι) := augmentationDifferenceWithEvaluation ι a c
  let p : ℤ := e u
  let q : ℤ := e v
  have hlin : e (q • u - p • v) = 0 := by
    simp [p, q, map_sub, map_smul]
    ring
  have hz : q • u - p • v = 0 := by
    exact e.injective (by simpa using hlin)
  have hzfun :
      q • (u : ι →₀ ℤ) - p • (v : ι →₀ ℤ) = 0 := by
    exact congrArg Subtype.val hz
  have hq : q = 0 := by
    have hb := congrArg (fun z : ι →₀ ℤ => z b) hzfun
    simp [u, v, augmentationDifferenceWithEvaluation, hab, hac, hbc] at hb
    omega
  have hp : p = 0 := by
    have hc := congrArg (fun z : ι →₀ ℤ => z c) hzfun
    simp [u, v, augmentationDifferenceWithEvaluation, hab, hac, hbc, hq] at hc
    omega
  have hu0 : u = 0 := by
    apply e.injective
    simpa [p, hp]
  have hua := congrArg (fun z : LinearMap.ker (finsuppAugmentation ι) =>
      (z.1 : ι →₀ ℤ) a) hu0
  simp [u, augmentationDifferenceWithEvaluation, hab, hac] at hua

lemma augmentationKernelNoThreeDistinct_holds.{u} :
    AugmentationKernelNoThreeDistinct.{u} :=
  augmentationKernelNoThreeDistinct_of_threePoint
    augmentationThreePointContradiction_holds

lemma finsuppAugmentationKernelRankOneImpliesTwo_holds.{u} :
    FinsuppAugmentationKernelRankOneImpliesTwo.{u} :=
  finsuppAugmentationKernelRankOneImpliesTwo_of_noThree
    augmentationKernelNoThreeDistinct_holds


/-! ### §6-B: reduce kernel restriction to one compatibility theorem -/

lemma reducedZeroToPi0AugmentationBridge_of_compat.{u}
    (hcompat : H0Pi0AugmentationCompatibility.{u}) :
    ReducedZeroToPi0AugmentationBridge.{u} := by
  intro Y hY
  let e := H0EquivPi0 (X := Y)
  let f : reducedZero Y →ₗ[ℤ]
      LinearMap.ker (finsuppAugmentation (ZerothHomotopy Y)) :=
    { toFun := fun z =>
        ⟨e z.1, by
          change finsuppAugmentation (ZerothHomotopy Y) (e z.1) = 0
          rw [hcompat Y z.1]
          exact z.2⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        simp [e]
      map_smul' := by
        intro a b
        apply Subtype.ext
        simp [e] }
  refine ⟨LinearEquiv.ofBijective f ?_⟩
  constructor
  · intro a b hab
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val hab
  · intro z
    let x : Homology 0 Y := e.symm z.1
    have hx : descendedAugmentation x = 0 := by
      have hz := z.2
      rw [← hcompat Y x]
      simpa [e, x] using hz
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    simp [f, e, x]


/-! ### §6-B: augmentation compatibility via a chain-level identity -/

lemma finsuppAugmentation_pi0ChainMap {Y : Type*} [TopologicalSpace Y]
    (c : SingularChain 0 Y) :
    finsuppAugmentation (ZerothHomotopy Y) (pi0ChainMap (X := Y) c) =
      augmentation c := by
  classical
  induction c using Finsupp.induction with
  | zero =>
      simp
  | @single_add σ a c hσ ha ih =>
      rw [map_add, map_add, ih]
      simp [pi0ChainMap_single, finsuppAugmentation, augmentation,
        Finsupp.lsum_single]

lemma h0Pi0AugmentationCompatibility_holds :
    H0Pi0AugmentationCompatibility := by
  intro Y _ z
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rcases c with ⟨c, hc⟩
  change finsuppAugmentation (ZerothHomotopy Y)
      (H0EquivPi0 (Submodule.Quotient.mk ⟨c, hc⟩)) =
    descendedAugmentation (Submodule.Quotient.mk ⟨c, hc⟩)
  rw [descendedAugmentation_mk]
  change finsuppAugmentation (ZerothHomotopy Y)
      (H0ToPi0 (X := Y) (Submodule.Quotient.mk ⟨c, hc⟩)) =
    augmentation c
  rw [H0ToPi0_mk]
  exact finsuppAugmentation_pi0ChainMap c

lemma reducedZeroToPi0AugmentationBridge_holds :
    ReducedZeroToPi0AugmentationBridge :=
  reducedZeroToPi0AugmentationBridge_of_compat
    h0Pi0AugmentationCompatibility_holds


/-! ### §6: consume the completed augmentation algebra and kernel bridge -/

/-- Exact cardinality statement on the path-component quotient type. -/
def HasExactlyTwoZerothHomotopyClasses
    (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ a b : ZerothHomotopy Y, a ≠ b ∧
    ∀ c : ZerothHomotopy Y, c = a ∨ c = b

/-- A copy of `ℤ` in reduced H₀ forces exactly two path-component classes. -/
lemma exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z
    {Y : Type*} [TopologicalSpace Y]
    (hZ : Nonempty (reducedZero Y ≃ₗ[ℤ] ℤ)) :
    HasExactlyTwoZerothHomotopyClasses Y := by
  rcases reducedZeroToPi0AugmentationBridge_holds Y with ⟨eK⟩
  rcases hZ with ⟨eZ⟩
  have hker :
      Nonempty
        (LinearMap.ker (finsuppAugmentation (ZerothHomotopy Y)) ≃ₗ[ℤ] ℤ) :=
    ⟨eK.symm.trans eZ⟩
  exact finsuppAugmentationKernelRankOneImpliesTwo_holds
    (ZerothHomotopy Y) hker

/-- Apply the exact-two statement directly to the planar complement. -/
lemma planarComplement_exactlyTwoZerothHomotopyClasses
    (K : Set (ℝ × ℝ))
    (hZ : Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)) :
    HasExactlyTwoZerothHomotopyClasses (planarComplement K) :=
  exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z hZ


/-! ### §6: turn exact quotient classes into actual path-component subsets -/

/-- The subset represented by one zeroth-homotopy class. -/
def zerothHomotopyClassSet {Y : Type*} [TopologicalSpace Y]
    (q : ZerothHomotopy Y) : Set Y :=
  {y | ZerothHomotopy.mk y = q}

/-- The class sets cover the whole space. -/
lemma mem_zerothHomotopyClassSet_self
    {Y : Type*} [TopologicalSpace Y] (y : Y) :
    y ∈ zerothHomotopyClassSet (ZerothHomotopy.mk y) := rfl


/-! ### §6: exact-two quotient classes already give disjoint sets and a cover -/

lemma zerothHomotopyClassSet_disjoint
    {Y : Type*} [TopologicalSpace Y]
    {a b : ZerothHomotopy Y} (hab : a ≠ b) :
    Disjoint (zerothHomotopyClassSet a) (zerothHomotopyClassSet b) := by
  rw [Set.disjoint_left]
  intro y hya hyb
  exact hab (hya.symm.trans hyb)

lemma zerothHomotopyTwoClassSets_cover
    {Y : Type*} [TopologicalSpace Y]
    {a b : ZerothHomotopy Y}
    (hall : ∀ c : ZerothHomotopy Y, c = a ∨ c = b) :
    zerothHomotopyClassSet a ∪ zerothHomotopyClassSet b = Set.univ := by
  ext y
  constructor
  · intro
    trivial
  · intro
    rcases hall (ZerothHomotopy.mk y) with ha | hb
    · exact Or.inl ha
    · exact Or.inr hb

lemma zerothHomotopyClassSet_nonempty
    {Y : Type*} [TopologicalSpace Y]
    (q : ZerothHomotopy Y) :
    (zerothHomotopyClassSet q).Nonempty := by
  refine Quotient.inductionOn q ?_
  intro y
  exact ⟨y, rfl⟩

/-- The only missing ingredient for turning exact-two quotient classes into connected
sets is path-connectedness of each quotient class. -/
def ZerothHomotopyClassSetsConnected : Prop :=
  ∀ (Y : Type*) [TopologicalSpace Y] (q : ZerothHomotopy Y),
    IsConnected (zerothHomotopyClassSet q)


/-! ### §6: prove class-set connectedness via path-connectedness relation -/

/-! **Plain-language purpose of this block.**
This block converts algebraic degree-zero homology into statements about path components of a
complement. Ordinary H₀ has one ℤ-generator per path component; reduced H₀ removes one global
generator. Thus reduced H₀ ≅ ℤ is the algebraic signature of two components once the comparison
theorem is available.
-/

/-- Equality of zeroth-homotopy classes is the path relation used to define the quotient. -/
def ZerothHomotopyEqGivesPath : Prop :=
  ∀ (Y : Type*) [TopologicalSpace Y] (y z : Y),
    ZerothHomotopy.mk y = ZerothHomotopy.mk z →
    Joined y z


/-! ### §6: turn two connected quotient classes into the required ambient complement sets -/

def complementClassAmbient
    (K : Set (ℝ × ℝ))
    (q : ZerothHomotopy (planarComplement K)) : Set (ℝ × ℝ) :=
  Subtype.val '' zerothHomotopyClassSet q

lemma complementClassAmbient_nonempty
    (K : Set (ℝ × ℝ))
    (q : ZerothHomotopy (planarComplement K)) :
    (complementClassAmbient K q).Nonempty := by
  rcases zerothHomotopyClassSet_nonempty q with ⟨y, hy⟩
  exact ⟨y.1, y, hy, rfl⟩

lemma complementClassAmbient_connected
    (hconn : ZerothHomotopyClassSetsConnected.{0})
    (K : Set (ℝ × ℝ))
    (q : ZerothHomotopy (planarComplement K)) :
    IsConnected (complementClassAmbient K q) := by
  exact (hconn _ q).image Subtype.val continuous_subtype_val.continuousOn

lemma complementClassAmbient_disjoint
    (K : Set (ℝ × ℝ))
    {a b : ZerothHomotopy (planarComplement K)} (hab : a ≠ b) :
    Disjoint (complementClassAmbient K a) (complementClassAmbient K b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  rcases hxa with ⟨ya, hya, rfl⟩
  rcases hxb with ⟨yb, hyb, hyval⟩
  have hsub : ya = yb := Subtype.ext hyval.symm
  subst yb
  exact hab (hya.symm.trans hyb)

lemma complementClassAmbient_cover
    (K : Set (ℝ × ℝ))
    {a b : ZerothHomotopy (planarComplement K)}
    (hall : ∀ c, c = a ∨ c = b) :
    complementClassAmbient K a ∪ complementClassAmbient K b =
      planarComplement K := by
  ext x
  constructor
  · intro hx
    rcases hx with hxa | hxb
    · rcases hxa with ⟨y, hy, rfl⟩
      exact y.2
    · rcases hxb with ⟨y, hy, rfl⟩
      exact y.2
  · intro hx
    let y : planarComplement K := ⟨x, hx⟩
    rcases hall (ZerothHomotopy.mk y) with ha | hb
    · left
      exact ⟨y, ha, rfl⟩
    · right
      exact ⟨y, hb, rfl⟩

lemma hasTwoConnectedComplementRegions_of_classSetsConnected
    (hconn : ZerothHomotopyClassSetsConnected.{0})
    (K : Set (ℝ × ℝ))
    (hZ : Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)) :
    HasTwoConnectedComplementRegions K := by
  rcases planarComplement_exactlyTwoZerothHomotopyClasses K hZ with
    ⟨a, b, hab, hall⟩
  refine ⟨complementClassAmbient K a, complementClassAmbient K b,
    complementClassAmbient_connected hconn K a,
    complementClassAmbient_connected hconn K b,
    complementClassAmbient_nonempty K a,
    complementClassAmbient_nonempty K b,
    complementClassAmbient_disjoint K hab,
    complementClassAmbient_cover K hall, fun C hCK hC => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  have hclass : ∀ c (hc : c ∈ C), ZerothHomotopy.mk (⟨c, hCK hc⟩ : planarComplement K) =
      ZerothHomotopy.mk (⟨c₀, hCK hc₀⟩ : planarComplement K) := fun c hc =>
    Quotient.sound ((hC.joinedIn c hc c₀ hc₀).mono hCK).joined_subtype
  rcases hall (ZerothHomotopy.mk (⟨c₀, hCK hc₀⟩ : planarComplement K)) with ha | hb
  · exact Or.inl fun c hc => ⟨⟨c, hCK hc⟩, (hclass c hc).trans ha, rfl⟩
  · exact Or.inr fun c hc => ⟨⟨c, hCK hc⟩, (hclass c hc).trans hb, rfl⟩


/-! ### §6: close the quotient-class connectedness theorem using Mathlib's path component API -/

lemma zerothHomotopyEqGivesPath_holds :
    ZerothHomotopyEqGivesPath := by
  intro Y _ y z h
  exact Quotient.exact h

lemma zerothHomotopyClassSetsConnected_holds :
    ZerothHomotopyClassSetsConnected := by
  intro Y _ q
  rcases ZerothHomotopy.mk_surjective q with ⟨x, rfl⟩
  have hset :
      zerothHomotopyClassSet (ZerothHomotopy.mk x) =
        pathComponent x := by
    rw [← ZerothHomotopy.preimage_singleton_eq_pathComponent x]
    ext y
    simp [zerothHomotopyClassSet]
  rw [hset]
  exact isPathConnected_pathComponent.isConnected

lemma hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z
    (K : Set (ℝ × ℝ))
    (hZ : Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)) :
    HasTwoConnectedComplementRegions K :=
  hasTwoConnectedComplementRegions_of_classSetsConnected
    zerothHomotopyClassSetsConnected_holds K hZ

/-- **§6 component-algebra seam closed.**  The rank-one reduced `H₀` target follows
directly: a `ℤ`-equivalence of `reducedZero (planarComplement K)` forces exactly two
complement components (`hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z`, which is
unconditional via `zerothHomotopyClassSetsConnected_holds`). -/
theorem reducedH0RankOneImpliesTwoConnectedRegions_holds : ReducedH0RankOneImpliesTwoConnectedRegions :=
  fun K hZ => hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z K hZ

/-- Consequently the earlier real-hypothesis form is also unconditional. -/
theorem reducedH0RankOneImpliesTwoConnectedRegions_holds_legacy : ReducedH0RankOneImpliesTwoConnectedRegions :=
  reducedH0RankOneImpliesTwoConnectedRegions_of_cover reducedH0RankOneImpliesTwoConnectedRegions_holds


/-! ## JCT-7 — Jordan separation targets and final packaging

The abstract two-region and common-boundary interfaces consumed by the final Jordan separation argument.
-/

/-! ##  degree-independent Jordan separation targets -/


/-!
§6/§7 introduce stable abstract formulations of the separation and boundary conclusions.
These declarations isolate the logical interfaces between the homological computation,
the polygonal geometry, and the final Jordan separation statement.
-/




end Foundations.Homology.ReducedHomologyComponents
