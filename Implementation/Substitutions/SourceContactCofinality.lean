import Implementation.Substitutions.SourceBackwardHistory
import Foundations.Substitutions.Geometry.HistoryPhysicalRealization
import Foundations.Substitutions.Geometry.CanonicalPhysicalEncoding

/-! Genuine covering contacts produce cofinal original source histories
away from arithmetic base points. Cofinality is derived by contraction:
a bounded side stabilizes as a literal word and pins the base to its
arithmetic endpoint. Multiplicity one is never assumed. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.CoverFibreTransport
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem source_stable_pre_arithmetic (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z)
    (N : ℕ) (stable : ∀ n≥N,
      ((sourceBackwardHistory p z regular r).level n).pre=
        ((sourceBackwardHistory p z regular r).level N).pre) :
    z∈Set.range (sourceArithmeticEmbedding p) := by
  let H := sourceBackwardHistory p z regular r
  let q := r.val.1.val+SourcePairReturn.wordQ p (H.level N).pre
  have zero : z-sourceArithmeticEmbedding p q=0 := by
    apply contracting_compact_tail_zero (sourceTiling p) (⋃ a, ptile p a)
      (isCompact_iUnion fun a => ptile_compact p a) _ N
    intro n hn
    let c := backwardContact (sourceTiling p) z regular r n
    refine ⟨backPoint (sourceTiling p) z n-pγ p c.val.1,
      Set.mem_iUnion.mpr ⟨c.val.2,c.property.2⟩,?_⟩
    change z-sourceArithmeticEmbedding p q=
      (sourceΦ p)^[n] (backPoint (sourceTiling p) z n-pγ p c.val.1)
    rw [sourcePhi_iterate_sub,sourcePhi_backPoint,sourceBackwardHistory_prefix_center,stable n hn]
  exact ⟨q,(sub_eq_zero.mp zero).symm⟩

theorem source_stable_post_arithmetic (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z)
    (N : ℕ) (stable : ∀ n≥N,
      ((sourceBackwardHistory p z regular r).level n).post=
        ((sourceBackwardHistory p z regular r).level N).post) :
    z∈Set.range (sourceArithmeticEmbedding p) := by
  let H := sourceBackwardHistory p z regular r
  let q := r.val.1.val-SourcePairReturn.wordQ p (r.val.2 :: (H.level N).post)
  let K : Set (PT p) := ⋃ a, (fun x : PT p => x+sourceArithmeticEmbedding p
    (SourcePairReturn.wordQ p [a])) '' ptile p a
  have compact : IsCompact K := isCompact_iUnion fun a =>
    (ptile_compact p a).image (continuous_id.add continuous_const)
  have zero : z-sourceArithmeticEmbedding p q=0 := by
    apply contracting_compact_tail_zero (sourceTiling p) K compact _ N
    intro n hn
    let c := backwardContact (sourceTiling p) z regular r n
    let y := backPoint (sourceTiling p) z n-pγ p c.val.1
    refine ⟨y+sourceArithmeticEmbedding p (SourcePairReturn.wordQ p [c.val.2]),
      Set.mem_iUnion.mpr ⟨c.val.2,y,c.property.2,rfl⟩,?_⟩
    have difference : y+sourceArithmeticEmbedding p (SourcePairReturn.wordQ p [c.val.2])=
        backPoint (sourceTiling p) z n-
          (pγ p c.val.1-sourceArithmeticEmbedding p (SourcePairReturn.wordQ p [c.val.2])) := by
      dsimp [y]
      abel
    rw [difference]
    change z-sourceArithmeticEmbedding p q=(sourceΦ p)^[n]
      (backPoint (sourceTiling p) z n-
        (pγ p c.val.1-sourceArithmeticEmbedding p (SourcePairReturn.wordQ p [c.val.2])))
    rw [sourcePhi_iterate_sub,sourcePhi_backPoint,sourceBackwardHistory_right_center,stable n hn]
  exact ⟨q,(sub_eq_zero.mp zero).symm⟩

/-- Both sides grow without bound by the geometry, rather than by a
cofinality assumption or a restriction to interior occurrences. -/
theorem source_contact_history_unbounded (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    (∀ R : ℕ, ∃ n, R≤((sourceBackwardHistory p z regular r).level n).pre.length) ∧
    (∀ R : ℕ, ∃ n, R≤((sourceBackwardHistory p z regular r).level n).post.length) := by
  constructor
  · intro R
    by_contra missing
    have bounded : ∀ n, ((sourceBackwardHistory p z regular r).level n).pre.length≤R := by
      intro n
      by_contra large
      exact missing ⟨n,by omega⟩
    obtain ⟨N,stable⟩ := (sourceBackwardHistory p z regular r).bounded_pre_stabilizes R bounded
    exact nonarithmetic (source_stable_pre_arithmetic p z regular r N stable)
  · intro R
    by_contra missing
    have bounded : ∀ n, ((sourceBackwardHistory p z regular r).level n).post.length≤R := by
      intro n
      by_contra large
      exact missing ⟨n,by omega⟩
    obtain ⟨N,stable⟩ := (sourceBackwardHistory p z regular r).bounded_post_stabilizes R bounded
    exact nonarithmetic (source_stable_post_arithmetic p z regular r N stable)

noncomputable def sourceContactCofinalHistory (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    CofinalHistory p.sigma :=
  (sourceBackwardHistory p z regular r).cofinalOfUnbounded
    (source_contact_history_unbounded p z regular nonarithmetic r).1
    (source_contact_history_unbounded p z regular nonarithmetic r).2

/-- Actual legal physical tiling attached to EACH geometric contact,
including in a multiple covering. No degree-one model decoder is used. -/
noncomputable def sourceContactPhysicalTiling (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    PhysicalTiling p.sigma p.perronData.omega_dual :=
  realizeHistoryPhysical (sourceContactCofinalHistory p z regular nonarithmetic r)
    p.perronData.omega_dual p.perronData.omega_dual_pos (-(pv p r.val.1))

theorem source_contact_decoder_base_dense (p : SourceData) :
    Dense {z : PT p | TwoSidedRegular (sourceTiling p) z ∧
      z∉Set.range (sourceArithmeticEmbedding p)} := by
  simpa only [Set.mem_range,not_exists,ne_eq,eq_comm] using
    twoSidedRegular_avoids_dense (sourceTiling p) (sourceArithmeticEmbedding p)

theorem sourceContactCofinalHistory_root (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    (sourceContactCofinalHistory p z regular nonarithmetic r).label 0=r.val.2 :=
  (sourceContactCofinalHistory p z regular nonarithmetic r).agrees_with_every_level 0 0 r.val.2 rfl

noncomputable def sourceContactConfiguration (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    Configuration p.sigma p.perronData.omega_dual :=
  realizeHistory (sourceContactCofinalHistory p z regular nonarithmetic r)
    p.perronData.omega_dual p.perronData.omega_dual_pos (-(pv p r.val.1))

theorem sourceContactConfiguration_label_zero (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    (sourceContactConfiguration p z regular nonarithmetic r).label 0=r.val.2 :=
  sourceContactCofinalHistory_root p z regular nonarithmetic r

theorem sourceContactConfiguration_endpoint_zero (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    (sourceContactConfiguration p z regular nonarithmetic r).endpoint 0=-(pv p r.val.1) :=
  endpoint_zero _ _ _

theorem sourceContactConfiguration_owns_zero (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z) :
    OwnsZero (sourceContactConfiguration p z regular nonarithmetic r) 0 := by
  have window := r.property.1
  change 0≤pv p r.val.1 ∧ pv p r.val.1<p.perronData.omega_dual r.val.2 at window
  change (sourceContactConfiguration p z regular nonarithmetic r).endpoint 0≤0 ∧
    0<(sourceContactConfiguration p z regular nonarithmetic r).endpoint (0+1)
  rw [(sourceContactConfiguration p z regular nonarithmetic r).length_eq,
    sourceContactConfiguration_label_zero,sourceContactConfiguration_endpoint_zero]
  constructor <;> linarith [window.1,window.2]

/-- Faithfulness of the original rational expanding embedding follows
from the admitted irreducible relation and nonzero Perron normalization. -/
theorem source_expanding_injective (p : SourceData) : Function.Injective p.expanding.value := by
  obtain ⟨c,formula⟩ := p.expanding_value_eq
  have nonzero : c≠0 := by
    intro zero
    have value := formula (rationalizeZVector p.rel.length (p.weight ⟨0,p.N_pos⟩))
    rw [p.expanding.letter,zero,zero_mul] at value
    exact (p.perronData.omega_dual_pos ⟨0,p.N_pos⟩).ne' value
  intro q s same
  apply sub_eq_zero.mp
  apply p.evaluation_rat_injective
  have evaluated : p.expanding.value (q-s)=0 := by rw [map_sub,same,sub_self]
  rw [formula] at evaluated
  exact (mul_eq_zero.mp evaluated).resolve_left nonzero

/-- Different actual contacts give different legal physical sheets,
without assuming a degree-one covering or forgetting the ordered history. -/
theorem sourceContactPhysicalTiling_injective (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) :
    Function.Injective (sourceContactPhysicalTiling p z regular nonarithmetic) := by
  intro r s same
  let code (t : Fibre (sourceTiling p) z) : CanonicalEncoding p.sigma p.perronData.omega_dual :=
    ⟨sourceContactConfiguration p z regular nonarithmetic t,
      sourceContactConfiguration_owns_zero p z regular nonarithmetic t⟩
  have codes : code r=code s := canonical_unique _ _ same
  have labels : r.val.2=s.val.2 := by
    have equal := congrArg (fun c : CanonicalEncoding p.sigma p.perronData.omega_dual => c.val.label 0) codes
    simpa only [code,sourceContactConfiguration_label_zero] using equal
  have heights : pv p r.val.1=pv p s.val.1 := by
    have equal := congrArg (fun c : CanonicalEncoding p.sigma p.perronData.omega_dual => c.val.endpoint 0) codes
    simpa only [code,sourceContactConfiguration_endpoint_zero,neg_inj] using equal
  apply Subtype.ext
  apply Prod.ext _ labels
  apply Subtype.ext
  exact source_expanding_injective p heights

/-- A multiple covering now supplies genuinely distinct legal physical
tilings from two contacts over the SAME constructed geometric base. This
does not assume a physical-factor bijection as an input. -/
theorem multiple_source_has_distinct_physical_sheets (p : SourceData) (multiple : 1<pmult p) :
    ∃ z : PT p, ∃ regular : TwoSidedRegular (sourceTiling p) z,
      ∃ nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p),
      ∃ r s : Fibre (sourceTiling p) z, r≠s ∧
        sourceContactPhysicalTiling p z regular nonarithmetic r≠
          sourceContactPhysicalTiling p z regular nonarithmetic s := by
  classical
  obtain ⟨z,regular,nonarithmetic⟩ := (source_contact_decoder_base_dense p).nonempty
  have off : z∈(sourceTiling p).Off := by simpa [backPoint] using (regular 0).2 0
  have degree : 1<(sourceTiling p).degree z := by rw [← pmult_eq p z off]; exact multiple
  obtain ⟨r,hr,s,hs,distinct⟩ := (Set.one_lt_ncard ((sourceTiling p).cov_finite z)).mp degree
  let r' : Fibre (sourceTiling p) z := ⟨r,hr⟩
  let s' : Fibre (sourceTiling p) z := ⟨s,hs⟩
  have separate : r'≠s' := fun same => distinct (congrArg Subtype.val same)
  exact ⟨z,regular,nonarithmetic,r',s',separate,
    fun same => separate (sourceContactPhysicalTiling_injective p z regular nonarithmetic same)⟩

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
