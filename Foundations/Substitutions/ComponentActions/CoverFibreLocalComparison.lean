import Foundations.Substitutions.ComponentActions.CoverFibreTransport

/-!
# Independent geometric comparison of nearby actual covering fibres

Off-boundary contact sets are locally constant. The comparison retains
the literal arithmetic contact, rather than numbering sheets or using an
inflation path to choose a comparison. On regular orbits its commutation
with inflation holds at EVERY depth from the same initial chart.
-/
namespace Foundations.Substitutions.ComponentActions.CoverFibreTransport

open Foundations.Substitutions.Geometry Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B]
  [DecidableEq B] [Fintype E] [AddCommGroup Q]
  [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

/-- The contact coordinates themselves give the comparison. Its
definition uses neither pmap nor any chosen transport path. -/
def contactComparison {z w : T} (same : S.cov z=S.cov w) : Fibre S z ≃ Fibre S w where
  toFun r := ⟨r.val, same ▸ r.property⟩
  invFun r := ⟨r.val, same.symm ▸ r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem contactComparison_val {z w : T} (same : S.cov z=S.cov w)
    (r : Fibre S z) : (contactComparison S same r).val=r.val := rfl

theorem cov_iterate_eq_image (z : T) (n : ℕ) (regular : z∈regularOrbit S) :
    S.cov (S.Φ^[n] z)=(S.pmap^[n]) '' S.cov z := by
  ext r
  constructor
  · intro present
    obtain ⟨s,hs⟩ := (fibreMap_bijective S z n regular.1
      (by simpa using regular.2 0) (regular.2 n)).2 ⟨r,present⟩
    exact ⟨s.val,s.property,congrArg Subtype.val hs⟩
  · rintro ⟨s,present,rfl⟩
    exact S.pmap_iter_mem_cov z n s present

/-- Equality of the initial ACTUAL contact sets propagates forever on
regular orbits. No depth-dependent neighborhood is selected here. -/
theorem cov_eq_all_future {z w : T} (same : S.cov z=S.cov w)
    (rz : z∈regularOrbit S) (rw : w∈regularOrbit S) (n : ℕ) :
    S.cov (S.Φ^[n] z)=S.cov (S.Φ^[n] w) := by
  rw [cov_iterate_eq_image S z n rz,cov_iterate_eq_image S w n rw,same]

/-- The independently defined geometric comparison commutes with every
actual indexed-contact inflation map. This is an equality of contacts,
not just of dimensions, measures, or quotient state names. -/
theorem comparison_inflation_square {z w : T} (same : S.cov z=S.cov w)
    (rz : z∈regularOrbit S) (rw : w∈regularOrbit S) (n : ℕ) (r : Fibre S z) :
    contactComparison S (cov_eq_all_future S same rz rw n) (fibreMap S z n r)=
      fibreMap S w n (contactComparison S same r) := rfl

/-- One off-boundary neighborhood suffices simultaneously for ALL
future depths after restricting to actual regular orbits. -/
theorem eventually_all_future_comparison (z : T) (rz : z∈regularOrbit S) :
    ∀ᶠ w in 𝓝 z, w∈regularOrbit S →
      ∀ n : ℕ, S.cov (S.Φ^[n] z)=S.cov (S.Φ^[n] w) := by
  filter_upwards [S.eventually_cov_eq z (by simpa using rz.2 0)] with w same rw n
  exact cov_eq_all_future S same.symm rz rw n

/-- Exact cocycle law for independent comparisons: there is no phase
erasure or path-selected normalization in their composition. -/
theorem contactComparison_trans {z w x : T} (zw : S.cov z=S.cov w)
    (wx : S.cov w=S.cov x) (r : Fibre S z) :
    contactComparison S wx (contactComparison S zw r)=contactComparison S (zw.trans wx) r := rfl

noncomputable def localLinearComparison {R : Type*} [CommRing R] {z w : T} (same : S.cov z=S.cov w) :
    (Fibre S z →₀ R) ≃ₗ[R] (Fibre S w →₀ R) := Finsupp.domLCongr (contactComparison S same)

theorem localLinearComparison_single {R : Type*} [CommRing R] {z w : T}
    (same : S.cov z=S.cov w) (r : Fibre S z) (c : R) :
    localLinearComparison S same (Finsupp.single r c)=
      Finsupp.single (contactComparison S same r) c := Finsupp.domLCongr_single _ _ _

/-- The zero-curvature square also holds on the genuine finite linear
carriers, over any coefficient ring, retaining every contact basis vector. -/
theorem linear_comparison_inflation_square {R : Type*} [CommRing R] {z w : T}
    (same : S.cov z=S.cov w) (rz : z∈regularOrbit S) (rw : w∈regularOrbit S)
    (n : ℕ) (x : Fibre S z →₀ R) :
    localLinearComparison S (cov_eq_all_future S same rz rw n)
      (linearTransport S z n rz.1 (by simpa using rz.2 0) (rz.2 n) x)=
    linearTransport S w n rw.1 (by simpa using rw.2 0) (rw.2 n)
      (localLinearComparison S same x) := by
  have equal :
      (localLinearComparison (R := R) S (cov_eq_all_future S same rz rw n)).toLinearMap.comp
        (linearTransport S z n rz.1 (by simpa using rz.2 0) (rz.2 n)).toLinearMap =
      (linearTransport S w n rw.1 (by simpa using rw.2 0) (rw.2 n)).toLinearMap.comp
        (localLinearComparison S same).toLinearMap := by
    apply Finsupp.lhom_ext
    intro r c
    change localLinearComparison S _
      (linearTransport S z n rz.1 (by simpa using rz.2 0) (rz.2 n) (Finsupp.single r c))=
      linearTransport S w n rw.1 (by simpa using rw.2 0) (rw.2 n)
        (localLinearComparison S same (Finsupp.single r c))
    rw [linearTransport_single,localLinearComparison_single,
      localLinearComparison_single,linearTransport_single]
    exact congrArg (fun s => Finsupp.single s c) (comparison_inflation_square S same rz rw n r)
  exact LinearMap.congr_fun equal x

theorem regularOrbit_isGδ : IsGδ (regularOrbit S) := by
  have good : IsGδ S.goodSet := by
    have equal : S.goodSet=⋂ ji : ℕ × (Q × E × E), (S.Φ^[ji.1]) ⁻¹' (S.badSet ji.2)ᶜ := by
      ext z
      simp [SelfReplicatingTiling.goodSet]
    rw [equal]
    exact IsGδ.iInter_of_isOpen fun ji =>
      (S.badSet_closed ji.2).isOpen_compl.preimage (S.Φ_cont.iterate ji.1)
  have description : regularOrbit S=S.goodSet ∩ ⋂ n : ℕ, (S.Φ^[n]) ⁻¹' S.Off := by
    ext z
    simp [regularOrbit]
  rw [description]
  exact good.inter (IsGδ.iInter fun n => S.Off_gδ_dense.1.preimage (S.Φ_cont.iterate n))

/-- Actual regular anchors simultaneously exist for every member of a
countable shift family. This is proved from the geometry's dense G-delta
regular set, not assumed for an arbitrarily selected anchor. -/
theorem translated_regular_dense (shift : ℕ → T) :
    Dense (regularOrbit S ∩ ⋂ m : ℕ, (fun z => z+shift m) ⁻¹' regularOrbit S) := by
  have gd (m : ℕ) : IsGδ ((fun z => z+shift m) ⁻¹' regularOrbit S) :=
    (regularOrbit_isGδ S).preimage (continuous_id.add continuous_const)
  have dense (m : ℕ) : Dense ((fun z => z+shift m) ⁻¹' regularOrbit S) :=
    (regularOrbit_dense S).preimage (Homeomorph.addRight (shift m)).isOpenMap
  exact Dense.inter_of_Gδ (regularOrbit_isGδ S) (IsGδ.iInter gd)
    (regularOrbit_dense S) (dense_iInter_of_Gδ gd dense)

/-- Contraction supplies one independently compared actual contact
chart for a late shift and ALL subsequent inflation depths. -/
theorem contracting_shift_comparisons (shift : ℕ → T)
    (contracts : Tendsto shift atTop (𝓝 0)) :
    ∃ z : T, z∈regularOrbit S ∧ (∀ m, z+shift m∈regularOrbit S) ∧
      ∀ᶠ m in atTop, ∀ n : ℕ, S.cov (S.Φ^[n] z)=S.cov (S.Φ^[n] (z+shift m)) := by
  obtain ⟨z,rz,shifts⟩ := (translated_regular_dense S shift).nonempty
  have regular (m : ℕ) : z+shift m∈regularOrbit S := Set.mem_iInter.mp shifts m
  have tends : Tendsto (fun m => z+shift m) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add contracts
  refine ⟨z,rz,regular,?_⟩
  filter_upwards [tends.eventually (eventually_all_future_comparison S z rz)] with m compare
  exact compare (regular m)

end Foundations.Substitutions.ComponentActions.CoverFibreTransport
