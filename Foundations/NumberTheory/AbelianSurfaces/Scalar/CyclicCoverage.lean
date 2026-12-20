/- Ravel Project, various models
Weak Frobenius coverage in every finite continuous quotient.
The arithmetic lift is chosen at the prime and changed to geometric
convention only after passing to the finite group. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrobeniusCycles
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PacketPowers
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open DetectorFields NumberField IdealSeries Filter Topology
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [NumberField F]
local instance : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
local instance : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance : IsScalarTower (𝓞 F) F Closure := IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] galoisAbove absoluteGalois

def relative : Gal(Closure/F) →* baseSubgroup F :=
  (overBase F).codRestrict _ (by
    intro g
    rw [baseSubgroup,IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x,rfl⟩
    exact g.commutes x)

theorem relative_surj : Function.Surjective (relative F) := by
  intro g
  let h : Gal(Closure/F) :=
    { g.val.toRingEquiv with commutes' := fun x =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property _ ⟨x,rfl⟩ }
  exact ⟨h,rfl⟩

theorem overBase_cont : Continuous (overBase F) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro S hS
  rw [map_one,krullTopology_mem_nhds_one_iff] at hS
  obtain ⟨E,fin,inc⟩ := hS
  let b := Module.finBasis ℚ E
  have e : ∀ᶠ g : Gal(Closure/F) in 𝓝 1, ∀ i, g (b i).val = (b i).val := by
    apply eventually_all.mpr
    intro i
    have op := stabilizer_isOpen_of_isIntegral (K := F) (b i).val
    exact op.mem_nhds (Subgroup.one_mem _)
  filter_upwards [e] with g hg
  apply inc
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  have eq : (overBase F g).toLinearEquiv.toLinearMap.comp E.val.toLinearMap =
      E.val.toLinearMap := b.ext fun i => hg i
  intro x hx
  exact LinearMap.congr_fun eq ⟨x,hx⟩

theorem relative_cont : Continuous (relative F) :=
  (overBase_cont F).subtype_mk _

theorem chosen_relative (v : PrimeOf F) :
    ∃ g : Gal(Closure/F), FrobeniusAt v g ∧ (relative F g).val = (chosenFrob F (DetectorFields.atPrime v))⁻¹ := by
  obtain ⟨fix,Q,m,l,h⟩ := chosen_spec F (DetectorFields.atPrime v)
  let g : Gal(Closure/F) :=
    { ((chosenFrob F (DetectorFields.atPrime v))⁻¹).toRingEquiv with commutes' := fix }
  exact ⟨g,⟨Q,m,l,h⟩,rfl⟩

variable (p : ℕ) [Fact p.Prime] (bad : Finset (Place F))

theorem good_cofinite :
    ∀ᶠ v : PrimeOf F in cofinite, (p : 𝓞 F) ∉ v.asIdeal ∧ DetectorFields.atPrime v ∉ bad := by
  have h : ∀ᶠ v : PrimeOf F in cofinite, (p : 𝓞 F) ∉ v.asIdeal := by
    have nz : Ideal.span ({(p:𝓞 F)} : Set (𝓞 F)) ≠ 0 := by
      intro e
      have hm : (p:𝓞 F) ∈ Ideal.span ({(p:𝓞 F)} : Set (𝓞 F)) :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [e] at hm
      exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:𝓞 F) ≠ 0) hm
    have finite := Ideal.finite_factors nz
    rw [eventually_cofinite]
    apply finite.subset
    intro v hv
    rw [Set.mem_ofPred_eq,Ideal.dvd_iff_le]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (not_not.mp hv))
  have inj : Function.Injective (DetectorFields.atPrime (F := F)) := fun _ _ e =>
    IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val e)
  exact h.and (eventually_cofinite.mpr (by
    exact (bad.finite_toSet.preimage inj.injOn).subset (fun _ he => not_not.mp he)))

set_option maxHeartbeats 750000 in
theorem frobenius_powers {D : Type} [Group D] [Fintype D]
    (q : baseSubgroup F →* D) (onto : Function.Surjective q)
    (op : ∀ H : Subgroup D, IsOpen (H.comap q : Set (baseSubgroup F))) (x : D) :
    ∃ (v : Away F p bad) (n : ℕ), IsConj ((q (goodElement F bad v))^n) x := by
  have ev := good_cofinite F p bad
  rw [eventually_cofinite] at ev
  let Q := q.comp (relative F)
  have openQ (H : Subgroup D) : IsOpen (H.comap Q : Set Gal(Closure/F)) :=
    (op H).preimage (relative_cont F)
  obtain ⟨w,hw,hit⟩ := power_hit Q (onto.comp (relative_surj F)) openQ x⁻¹ ev.toFinset
  have good := not_not.mp (show ¬ ¬ _ from fun h => hw (ev.mem_toFinset.mpr h))
  let v : Away F p bad := ⟨DetectorFields.atPrime w,good⟩
  obtain ⟨g,hg,e⟩ := chosen_relative F w
  obtain ⟨n,hn⟩ := hit g hg
  have eq : relative F g = (goodElement F bad v)⁻¹ := Subtype.ext e
  refine ⟨v,n,?_⟩
  change IsConj ((q (relative F g))^n) x⁻¹ at hn
  rw [eq,map_inv,inv_pow] at hn
  obtain ⟨a,ha⟩ := isConj_iff.mp hn
  apply isConj_iff.mpr
  exact ⟨a,by simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv ha⟩

theorem no_omission : ¬ Spin.Omitted (goodElement (p := p) F bad) := by
  rintro ⟨N,x,fin,miss⟩
  let := Fintype.ofFinite (baseSubgroup F ⧸ N.toSubgroup)
  let q := QuotientGroup.mk' N.toSubgroup
  have openQ (H : Subgroup (baseSubgroup F ⧸ N.toSubgroup)) :
      IsOpen (H.comap q : Set (baseSubgroup F)) := by
    have : DiscreteTopology (baseSubgroup F ⧸ N.toSubgroup) :=
      QuotientGroup.discreteTopology N.isOpen
    exact (isOpen_discrete (H : Set (baseSubgroup F ⧸ N.toSubgroup))).preimage QuotientGroup.continuous_mk
  obtain ⟨v,n,h⟩ := frobenius_powers F p bad q QuotientGroup.mk_surjective openQ x
  exact miss v n h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
