import Implementation.Substitutions.SourcePhysicalReturnTransport
import Foundations.Substitutions.ComponentActions.FinitePhaseEnergy

/-! Actual physical return holonomy relative to the independently defined
geometric comparison. Its energy has a source-derived finite-sheet gap.
No identification with overlap survival mass or a Yang--Mills Hamiltonian.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions
open Foundations.Substitutions.ComponentActions.CoverFibreTransport
open Foundations.Substitutions.ComponentActions.FinitePhaseEnergy
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def sourceReturnHolonomy (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift)) :
    Equiv.Perm (Fibre (sourceTiling p) z) :=
  (sourceArithmeticSheetEquiv p z good shift).trans (contactComparison (sourceTiling p) chart).symm

theorem sourceReturnHolonomy_fixed_iff (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift))
    (r : Fibre (sourceTiling p) z) :
    sourceReturnHolonomy p z good shift chart r=r ↔
      sourceArithmeticSheetMap p z good shift r=contactComparison (sourceTiling p) chart r := by
  constructor
  · intro same
    have mapped := congrArg (contactComparison (sourceTiling p) chart) same
    simpa [sourceReturnHolonomy,sourceArithmeticSheetEquiv] using mapped
  · intro same
    simp [sourceReturnHolonomy,sourceArithmeticSheetEquiv,same]

noncomputable def sourceReturnHolonomyEnergy (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift)) : ℝ := by
  classical
  let : Fintype (Fibre (sourceTiling p) z) := ((sourceTiling p).cov_finite z).fintype
  exact energy (sourceReturnHolonomy p z good shift chart)

theorem sourceReturnHolonomyEnergy_gap (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift))
    (nontrivial : sourceReturnHolonomy p z good shift chart≠1) :
    4/(pmult p:ℝ) ≤ sourceReturnHolonomyEnergy p z good shift chart := by
  classical
  let : Fintype (Fibre (sourceTiling p) z) := ((sourceTiling p).cov_finite z).fintype
  have off : z∈(sourceTiling p).Off := by
    simpa [backPoint] using ((sourceReturnRegular_base p good) 0).2 0
  have card : Fintype.card (Fibre (sourceTiling p) z)=pmult p := by
    rw [pmult_eq p z off]
    change Fintype.card ((sourceTiling p).cov z)=((sourceTiling p).cov z).ncard
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have gap := energy_gap (sourceReturnHolonomy p z good shift chart) nontrivial
  simpa only [card,sourceReturnHolonomyEnergy] using gap

theorem sourceReturnHolonomyEnergy_zero_iff (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift)) :
    sourceReturnHolonomyEnergy p z good shift chart=0 ↔ sourceReturnHolonomy p z good shift chart=1 := by
  classical
  let : Fintype (Fibre (sourceTiling p) z) := ((sourceTiling p).cov_finite z).fintype
  exact energy_zero_iff _

/-- Actual canonical tiles at physical zero, before and after the proved
physical return. Equality concerns their left endpoints AND original labels. -/
noncomputable def sourceReturnRootCoincident (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) (r : Fibre (sourceTiling p) z) : Prop :=
  let C := sourceContactConfiguration p z (sourceReturnRegular_base p good) good.1 r
  let D := sourceContactConfiguration p (z+pγ p shift) (good.2 shift)
    (sourceReturnRegular_translate p good shift).1 (sourceArithmeticSheetMap p z good shift r)
  C.endpoint 0=D.endpoint 0 ∧ C.label 0=D.label 0

theorem sourceReturnHolonomy_fixed_iff_rootCoincident (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift))
    (r : Fibre (sourceTiling p) z) :
    sourceReturnHolonomy p z good shift chart r=r ↔ sourceReturnRootCoincident p z good shift r := by
  rw [sourceReturnHolonomy_fixed_iff]
  simp only [sourceReturnRootCoincident,sourceContactConfiguration_endpoint_zero,
    sourceContactConfiguration_label_zero,neg_inj]
  constructor
  · intro same
    have contacts := congrArg Subtype.val same
    exact ⟨(congrArg (pv p) (congrArg Prod.fst contacts)).symm,(congrArg Prod.snd contacts).symm⟩
  · rintro ⟨height,label⟩
    apply Subtype.ext
    apply Prod.ext _ label.symm
    apply Subtype.ext
    exact source_expanding_injective p height.symm

theorem sourceReturnHolonomyEnergy_zero_iff_all_roots_coincident (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift)) :
    sourceReturnHolonomyEnergy p z good shift chart=0 ↔
      ∀ r : Fibre (sourceTiling p) z, sourceReturnRootCoincident p z good shift r := by
  rw [sourceReturnHolonomyEnergy_zero_iff]
  constructor
  · intro same r
    apply (sourceReturnHolonomy_fixed_iff_rootCoincident p z good shift chart r).mp
    rw [same]
    rfl
  · intro roots
    apply Equiv.ext
    intro r
    exact (sourceReturnHolonomy_fixed_iff_rootCoincident p z good shift chart r).mpr (roots r)

/-- An actual NC root in a charted return has the proved positive
finite-sheet energy floor. This does not count extra original factors. -/
theorem source_noncoincident_root_energy_gap (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p)
    (chart : (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p shift))
    (r : Fibre (sourceTiling p) z) (bad : ¬sourceReturnRootCoincident p z good shift r) :
    4/(pmult p:ℝ) ≤ sourceReturnHolonomyEnergy p z good shift chart := by
  apply sourceReturnHolonomyEnergy_gap p z good shift chart
  intro same
  apply bad
  apply (sourceReturnHolonomy_fixed_iff_rootCoincident p z good shift chart r).mp
  rw [same]
  rfl

/-- Every fixed return-regular anchor eventually admits the independent
comparison for ALL later beta-inflates of any arithmetic shift. Smallness
uses the full Archimedean--adic carrier, not its physical real coordinate. -/
theorem source_eventually_inflated_return_charts (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) :
    ∀ᶠ n in atTop,
      (sourceTiling p).cov z=(sourceTiling p).cov (z+pγ p ((pA p)^[n] shift)) := by
  have commute (q : PQ p) : pγ p (pA p q)=sourceΦ p (pγ p q) := (sourceTiling p).A_γ q
  have power (n : ℕ) : pγ p ((pA p)^[n] shift)=(sourceΦ p)^[n] (pγ p shift) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',commute,ih,Function.iterate_succ_apply']
  have contracts : Tendsto (fun n => pγ p ((pA p)^[n] shift)) atTop (𝓝 0) := by
    simp only [power]
    apply tendsto_subtype_rng.mpr
    simpa only [sourceΦ_iterate_val,ZeroMemClass.coe_zero] using
      sourceMTInflate_iterates_tendsto_zero p (pγ p shift).val (pγ p shift).property
  have tends : Tendsto (fun n => z+pγ p ((pA p)^[n] shift)) atTop (𝓝 z) := by
    simpa only [add_zero] using tendsto_const_nhds.add contracts
  have off : z∈(sourceTiling p).Off := by
    simpa [backPoint] using ((sourceReturnRegular_base p good) 0).2 0
  filter_upwards [tends.eventually ((sourceTiling p).eventually_cov_eq z off)] with n equal
  exact equal.symm

/-- A fixed source has a uniform positive phase-energy gap across all
regular bases and all charted returns. Decay of THIS energy therefore
forces finite-time trivial holonomy; its decay is not assumed globally. -/
theorem sourceReturnHolonomy_eventually_trivial_of_decay (p : SourceData)
    (z : ℕ → PT p) (good : ∀ n, z n∈sourceReturnRegular p) (shift : ℕ → PQ p)
    (chart : ∀ n, (sourceTiling p).cov (z n)=(sourceTiling p).cov (z n+pγ p (shift n)))
    (decay : Tendsto (fun n => sourceReturnHolonomyEnergy p (z n) (good n) (shift n) (chart n))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, sourceReturnHolonomy p (z n) (good n) (shift n) (chart n)=1 := by
  have positive : (0:ℝ)<pmult p := by exact_mod_cast pmult_pos p
  have gap : (0:ℝ)<4/(pmult p:ℝ) := div_pos (by norm_num) positive
  filter_upwards [decay.eventually (gt_mem_nhds gap)] with n small
  by_contra nontrivial
  exact (not_le_of_gt small) (sourceReturnHolonomyEnergy_gap p _ (good n) _ (chart n) nontrivial)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
