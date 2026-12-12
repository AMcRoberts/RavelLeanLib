import Foundations.Substitutions.ComponentActions.HistoryMultiplicity

/-!
# Finite linear carriers derived from actual geometric covering fibres

No pointed-family uniqueness or pre-existing linear phase action is assumed.
The actual parent map is injective over a good point; constant finite degree
makes it bijective between the two geometric fibres. Free linearization then
gives the carrier. It is a bundle over changing base points, not a finite-order
action on one fixed numbered sheet set. Descent to ORIGINAL incidence memory
is deliberately not asserted.
-/
namespace Foundations.Substitutions.ComponentActions.CoverFibreTransport

open Foundations.Substitutions.Geometry

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B]
  [DecidableEq B] [Fintype E] [AddCommGroup Q]
  [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

abbrev Fibre (z : T) := {r : Q × B // r ∈ S.cov z}

noncomputable def fibreMap (z : T) (n : ℕ) : Fibre S z → Fibre S (S.Φ^[n] z) :=
  fun r => ⟨S.pmap^[n] r.val,S.pmap_iter_mem_cov z n r.val r.property⟩

theorem fibreMap_bijective (z : T) (n : ℕ) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[n] z ∈ S.Off) :
    Function.Bijective (fibreMap S z n) := by
  have inj := contact_iterate_injective S z good n
  have image_subset : (S.pmap^[n]) '' S.cov z ⊆ S.cov (S.Φ^[n] z) := by
    rintro _ ⟨r,hr,rfl⟩
    exact S.pmap_iter_mem_cov z n r hr
  have image_eq : (S.pmap^[n]) '' S.cov z=S.cov (S.Φ^[n] z) := by
    apply Set.eq_of_subset_of_ncard_le image_subset ?_ (S.cov_finite _)
    rw [inj.ncard_image]
    exact (S.degree_eq_of_off _ _ offNext off).le
  constructor
  · intro r s same
    apply Subtype.ext
    exact inj r.property s.property (congrArg Subtype.val same)
  · intro r
    have present : r.val ∈ (S.pmap^[n]) '' S.cov z := by rw [image_eq]; exact r.property
    obtain ⟨s,hs,equal⟩ := present
    exact ⟨⟨s,hs⟩,Subtype.ext equal⟩

noncomputable def fibreEquiv (z : T) (n : ℕ) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[n] z ∈ S.Off) :
    Fibre S z ≃ Fibre S (S.Φ^[n] z) :=
  Equiv.ofBijective (fibreMap S z n) (fibreMap_bijective S z n good off offNext)

noncomputable def linearTransport {R : Type*} [CommRing R]
    (z : T) (n : ℕ) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[n] z ∈ S.Off) :
    (Fibre S z →₀ R) ≃ₗ[R] (Fibre S (S.Φ^[n] z) →₀ R) :=
  Finsupp.domLCongr (fibreEquiv S z n good off offNext)

theorem linearTransport_single {R : Type*} [CommRing R]
    (z : T) (n : ℕ) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[n] z ∈ S.Off) (r : Fibre S z) (c : R) :
    linearTransport S z n good off offNext (Finsupp.single r c)=
      Finsupp.single (fibreMap S z n r) c := by
  exact Finsupp.domLCongr_single _ _ _

noncomputable def augmentation {R X : Type*} [CommRing R] : (X →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ : X => (1 : R))

theorem augmentation_transport {R : Type*} [CommRing R]
    (z : T) (n : ℕ) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[n] z ∈ S.Off) (x : Fibre S z →₀ R) :
    augmentation (linearTransport S z n good off offNext x)=augmentation x := by
  have same : (augmentation (R := R)).comp
      (linearTransport (R := R) S z n good off offNext).toLinearMap=augmentation := by
    apply Finsupp.lhom_ext
    intro r c
    simp [augmentation,linearTransport_single]
  exact LinearMap.congr_fun same x

noncomputable def barycentre (z : T) : (Fibre S z →₀ ℤ) →ₗ[ℤ] Q :=
  Finsupp.linearCombination ℤ (fun r : Fibre S z => r.val.1)

noncomputable def digitCharge (z : T) : (Fibre S z →₀ ℤ) →ₗ[ℤ] Q :=
  Finsupp.linearCombination ℤ (fun r : Fibre S z => S.dq (S.pe r.val r.property.1))

/-- The exact cochain equation obstructing a direct descent from this
finite carrier to the source arithmetic action. No prefix term is dropped. -/
theorem barycentre_transport (z : T) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[1] z ∈ S.Off) (x : Fibre S z →₀ ℤ) :
    barycentre S (S.Φ^[1] z) (linearTransport S z 1 good off offNext x)=
      S.A (barycentre S z x)-digitCharge S z x := by
  have same : (barycentre S (S.Φ^[1] z)).comp
      (linearTransport (R := ℤ) S z 1 good off offNext).toLinearMap=
        S.A.toIntLinearEquiv.toLinearMap.comp (barycentre S z)-digitCharge S z := by
    apply Finsupp.lhom_ext
    intro r c
    change barycentre S (S.Φ^[1] z) (linearTransport S z 1 good off offNext (Finsupp.single r c))=
      S.A (barycentre S z (Finsupp.single r c))-digitCharge S z (Finsupp.single r c)
    rw [linearTransport_single]
    simp only [barycentre,digitCharge,Finsupp.linearCombination_single]
    change c • (S.pmap^[1] r.val).1=S.A (c • r.val.1)-c • S.dq (S.pe r.val r.property.1)
    simp only [Function.iterate_one]
    rw [S.pmap_fst r.val r.property.1,map_zsmul,smul_sub]
  exact LinearMap.congr_fun same x

theorem carrier_dimension (z : T) :
    Module.finrank ℚ (Fibre S z →₀ ℚ)=S.degree z := by
  letI : Fintype (Fibre S z) := (S.cov_finite z).fintype
  rw [Module.finrank_finsupp_self]
  change Fintype.card (S.cov z)=(S.cov z).ncard
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem basis_difference_nonzero {R X : Type*} [CommRing R] [Nontrivial R]
    (r s : X) (distinct : r≠s) :
    (Finsupp.single r (1 : R)-Finsupp.single s 1 : X →₀ R)≠0 := by
  classical
  intro zero
  have h := congrArg (fun x : X →₀ R => x r) zero
  simp [Finsupp.single_apply,distinct,Ne.symm distinct] at h

/-- A persistent distinction has an explicit nonzero augmentation-zero
linear carrier in the ACTUAL finite fibre. This is not yet a carrier in the
original letter module or its length kernel. -/
theorem transported_distinction {R : Type*} [CommRing R] [Nontrivial R]
    (z : T) (n : ℕ) (good : z ∈ S.goodSet)
    (off : z ∈ S.Off) (offNext : S.Φ^[n] z ∈ S.Off)
    (r s : Fibre S z) (distinct : r≠s) :
    augmentation (Finsupp.single r (1 : R)-Finsupp.single s 1)=0 ∧
      linearTransport S z n good off offNext (Finsupp.single r (1 : R)-Finsupp.single s 1)≠0 := by
  constructor
  · simp [augmentation]
  · intro zero
    have same := (linearTransport (R := R) S z n good off offNext).injective
      (zero.trans (map_zero (linearTransport (R := R) S z n good off offNext)).symm)
    exact basis_difference_nonzero r s distinct (by simpa using same)

def regularOrbit : Set T := {z | z ∈ S.goodSet ∧ ∀ n : ℕ, S.Φ^[n] z ∈ S.Off}

/-- There really are base points where these finite-fibre equivalences
are available at EVERY chronological depth. No endpoint/coincidence
assumption is used to manufacture such a point. -/
theorem regularOrbit_dense : Dense (regularOrbit S) := by
  classical
  have hg : IsGδ S.goodSet := by
    have hrw : S.goodSet = ⋂ ji : ℕ × (Q × E × E), (S.Φ^[ji.1]) ⁻¹' (S.badSet ji.2)ᶜ := by
      ext z
      simp [SelfReplicatingTiling.goodSet]
    rw [hrw]
    exact IsGδ.iInter_of_isOpen fun ji =>
      (S.badSet_closed ji.2).isOpen_compl.preimage (S.Φ_cont.iterate ji.1)
  let U : ℕ → Set T := fun n => (S.Φ^[n]) ⁻¹' S.Off
  have hUg (n : ℕ) : IsGδ (U n) := S.Off_gδ_dense.1.preimage (S.Φ_cont.iterate n)
  have hopen (n : ℕ) : IsOpenMap ((S.Φ : T → T)^[n]) := by
    induction n with
    | zero => exact IsOpenMap.id
    | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp S.Φh.isOpenMap
  have hUd (n : ℕ) : Dense (U n) := S.Off_gδ_dense.2.preimage (hopen n)
  have heq : regularOrbit S=S.goodSet ∩ ⋂ n : ℕ, U n := by
    ext z
    simp [regularOrbit,U]
  rw [heq]
  exact Dense.inter_of_Gδ hg (IsGδ.iInter hUg) S.goodSet_dense
    (dense_iInter_of_Gδ hUg hUd)

/-- Slab finiteness applies to ALL contacts over a bounded base orbit,
not merely to a sampled prefix of that orbit. -/
theorem orbit_cover_finite (z : T)
    (bounded : ∃ R : ℝ, ∀ n : ℕ, ‖S.Φ^[n] z‖≤R) :
    Set.Finite {r : Q × B | ∃ n : ℕ, r ∈ S.cov (S.Φ^[n] z)} := by
  obtain ⟨R,hR⟩ := bounded
  obtain ⟨Rt,hRt⟩ := S.tile_bound
  let W : ℝ := ∑ b, S.w b
  have finite := (S.slab (max (R+Rt) W)).prod (Set.finite_univ : (Set.univ : Set B).Finite)
  apply finite.subset
  rintro r ⟨n,member⟩
  have hheight : |S.v r.1|≤W := by
    rw [abs_of_nonneg member.1.1]
    exact member.1.2.le.trans (S.w_le_sum r.2)
  have hnorm : ‖S.γ r.1‖≤R+Rt := by
    calc
      ‖S.γ r.1‖ = ‖S.Φ^[n] z-(S.Φ^[n] z-S.γ r.1)‖ := by congr 1; abel
      _ ≤ ‖S.Φ^[n] z‖+‖S.Φ^[n] z-S.γ r.1‖ := norm_sub_le _ _
      _ ≤ R+Rt := add_le_add (hR n) (hRt r.2 _ member.2)
  exact ⟨⟨hnorm.trans (le_max_left _ _),hheight.trans (le_max_right _ _)⟩,Set.mem_univ _⟩

/-- A periodic pair is DERIVED from arithmetic slab finiteness and the
actual good-fibre injectivity. It is not inferred from a coarse graph's
finiteness or from a presumed finite-order action on ordered histories. -/
theorem persistent_pair_has_periodic_tail (z : T) (good : z ∈ S.goodSet)
    (bounded : ∃ R : ℝ, ∀ n : ℕ, ‖S.Φ^[n] z‖≤R)
    (r s : Q × B) (hr : r ∈ S.cov z) (hs : s ∈ S.cov z) (distinct : r≠s) :
    ∃ start period : ℕ, 0<period ∧
      S.pmap^[start] r≠S.pmap^[start] s ∧
      S.pmap^[period] (S.pmap^[start] r)=S.pmap^[start] r ∧
      S.pmap^[period] (S.pmap^[start] s)=S.pmap^[start] s := by
  classical
  let orbit : ℕ → (Q × B) × (Q × B) := fun n => (S.pmap^[n] r,S.pmap^[n] s)
  have finite : (Set.range orbit).Finite := by
    apply ((orbit_cover_finite S z bounded).prod (orbit_cover_finite S z bounded)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨n,S.pmap_iter_mem_cov z n r hr⟩,⟨n,S.pmap_iter_mem_cov z n s hs⟩⟩
  have not_injective : ¬ Function.Injective orbit := fun injective =>
    Set.infinite_range_of_injective injective finite
  simp only [Function.Injective,not_forall,Classical.not_imp] at not_injective
  obtain ⟨i,j,equal,separate⟩ := not_injective
  have repeated : ∃ i j : ℕ, i<j ∧ orbit i=orbit j := by
    rcases lt_or_gt_of_ne separate with h | h
    · exact ⟨i,j,h,equal⟩
    · exact ⟨j,i,h,equal.symm⟩
  obtain ⟨i,j,lt,equal⟩ := repeated
  refine ⟨i,j-i,by omega,?_,?_,?_⟩
  · exact fun h => distinct (contact_iterate_injective S z good i hr hs h)
  · have first := congrArg Prod.fst equal
    change S.pmap^[i] r=S.pmap^[j] r at first
    rw [← Function.iterate_add_apply,show (j-i)+i=j by omega]
    exact first.symm
  · have second := congrArg Prod.snd equal
    change S.pmap^[i] s=S.pmap^[j] s at second
    rw [← Function.iterate_add_apply,show (j-i)+i=j by omega]
    exact second.symm

end Foundations.Substitutions.ComponentActions.CoverFibreTransport
