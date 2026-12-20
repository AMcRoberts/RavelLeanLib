import Implementation.Substitutions.SourceContactAddressEvents
import Foundations.Substitutions.Geometry.ContactMultiplicityEvent

/-! Executable incoming-contact arithmetic from the ORIGINAL source words.
No source-family conversion, inverse of a reducible original incidence matrix,
or numerically approximated contact is used. Index records precede deduplication. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral Foundations.Spectral.BetaPrimary
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Geometry.ExactGamma
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceContactPredecessor (p : SourceData) (d : QV p.rel) (i j : pE p) : QV p.rel :=
  invβ p.rel (d + digitQ p ((pL p).get j) - digitQ p ((pL p).get i))

theorem sourceInverseBeta_val (p : SourceData) (d : PQ p) :
    ((pA p).symm d).val = invβ p.rel d.val := by
  have h := pA_val p ((pA p).symm d)
  rw [AddEquiv.apply_symm_apply] at h
  have hm : d.val = mulβ p.rel ((pA p).symm d).val := by
    rw [h, mulβ_eq_rationalBetaMul, rationalBetaMul_eq_ratAct]
  have hc : (p.rel.getD 0 0 : ℚ) ≠ 0 := by exact_mod_cast p.rel0_ne
  rw [hm, invβ_mulβ p.rel hc]

theorem sourceContactPredecessor_val (p : SourceData) (d : PQ p) (i j : pE p) :
    (((sourceTiling p).nbTarget d i j).1).val = sourceContactPredecessor p d.val i j := by
  rw [SelfReplicatingTiling.nbTarget]
  exact sourceInverseBeta_val p (d + pdq p j - pdq p i)

/-- The return-group proof is erased at runtime: the payload is the explicit
power-basis division above, not a choice-based inverse implementation. -/
def sourceIncomingTarget (p : SourceData) (d : PQ p) (i j : pE p) : PQ p :=
  ⟨sourceContactPredecessor p d.val i j, by
    rw [← sourceContactPredecessor_val]
    exact (((sourceTiling p).nbTarget d i j).1).property⟩

theorem sourceIncomingTarget_eq (p : SourceData) (d : PQ p) (i j : pE p) :
    sourceIncomingTarget p d i j = ((sourceTiling p).nbTarget d i j).1 :=
  Subtype.ext (sourceContactPredecessor_val p d i j).symm

/-- Keep the ORIGINAL letter module separately from its power-basis image. -/
def sourceIncomingParikhIncrement (p : SourceData) (i j : pE p) : StrandLattice (Fin p.N) :=
  wordVector ((pL p).get j).pre - wordVector ((pL p).get i).pre

theorem sourceIncomingParikhIncrement_weight (p : SourceData) (i j : pE p) :
    rationalizeZVector p.rel.length (latticePowerBasisVector p.rel.length
      (finAlphabetTable p.N) p.weight (sourceIncomingParikhIncrement p i j)) =
        digitQ p ((pL p).get j) - digitQ p ((pL p).get i) := by
  unfold sourceIncomingParikhIncrement digitQ
  rw [latticePowerBasisVector_sub, rationalizeZVector_zsub,
    latticePowerBasisVector_wordVector, latticePowerBasisVector_wordVector]

def sourceOriginalWeight (p : SourceData) (D : StrandLattice (Fin p.N)) : QV p.rel :=
  rationalizeZVector p.rel.length
    (latticePowerBasisVector p.rel.length (finAlphabetTable p.N) p.weight D)

theorem sourceOriginalWeight_add (p : SourceData) (D E : StrandLattice (Fin p.N)) :
    sourceOriginalWeight p (D+E) = sourceOriginalWeight p D + sourceOriginalWeight p E := by
  unfold sourceOriginalWeight
  rw [latticePowerBasisVector_add, rationalizeZVector_zadd']

theorem sourceOriginalWeight_incidence (p : SourceData) (D : StrandLattice (Fin p.N)) :
    sourceOriginalWeight p ((incidenceMatrixInt p.sigma).mulVec D) =
      rationalBetaMul p.ring (sourceOriginalWeight p D) := by
  unfold sourceOriginalWeight
  rw [latticePowerBasisVector_incidence_of_weightTransport p.ring
    (finAlphabetTable p.N) p.sigma p.weight p.weightTransport,
    ← rationalBetaMul_rationalizeZVector p.ring]

/-- Retain the ORIGINAL-module relation, including its possible kernel,
rather than pretending field division inverted the original incidence action. -/
theorem sourceIncomingOriginalRelation (p : SourceData)
    (D D' : StrandLattice (Fin p.N)) (i j : pE p)
    (relation : (incidenceMatrixInt p.sigma).mulVec D' = D + sourceIncomingParikhIncrement p i j) :
    sourceOriginalWeight p D' = sourceContactPredecessor p (sourceOriginalWeight p D) i j := by
  have he := congrArg (sourceOriginalWeight p) relation
  rw [sourceOriginalWeight_incidence, sourceOriginalWeight_add] at he
  have hi : sourceOriginalWeight p (sourceIncomingParikhIncrement p i j) =
      digitQ p ((pL p).get j)-digitQ p ((pL p).get i) :=
    sourceIncomingParikhIncrement_weight p i j
  rw [hi] at he
  have hm : mulβ p.rel (sourceOriginalWeight p D') =
      sourceOriginalWeight p D + digitQ p ((pL p).get j)-digitQ p ((pL p).get i) := by
    rw [mulβ_eq_rationalBetaMul]
    simpa only [add_sub_assoc] using he
  have hc : (p.rel.getD 0 0 : ℚ) ≠ 0 := by exact_mod_cast p.rel0_ne
  unfold sourceContactPredecessor
  rw [← hm, invβ_mulβ p.rel hc]

structure SourceIncomingRecord (p : SourceData) where
  sourceIndex : ℕ
  sourceContact : PQ p × Fin p.N
  minusOccurrence : pE p
  targetContact : PQ p × Fin p.N
  originalIncrement : StrandLattice (Fin p.N)

/-- ONE chosen plus occurrence, all compatible original minus occurrences.
The source contact and minus occurrence remain in every record. -/
def sourceIncomingRecords (p : SourceData) (F : List (PQ p × Fin p.N)) (i : pE p) :
    List (SourceIncomingRecord p) :=
  F.zipIdx.flatMap fun vi => (List.finRange (pL p).length).filterMap fun j =>
    if pletter p j = vi.1.2 then
      some ⟨vi.2, vi.1, j, (sourceIncomingTarget p vi.1.1 i j, pparent p j),
        sourceIncomingParikhIncrement p i j⟩ else none

/-- Event-level deduplication only. The indexed records above remain available
for history/debugging; alternatives are unioned when measuring membership. -/
def sourceIncomingFrontier (p : SourceData) (F : List (PQ p × Fin p.N)) (i : pE p) :
    Finset (PQ p × Fin p.N) :=
  ((sourceIncomingRecords p F i).map SourceIncomingRecord.targetContact).toFinset

theorem sourceIncomingRecord_sound (p : SourceData) (F : List (PQ p × Fin p.N)) (i : pE p)
    (r : SourceIncomingRecord p) (hr : r ∈ sourceIncomingRecords p F i) :
    F[r.sourceIndex]? = some r.sourceContact ∧
      pletter p r.minusOccurrence = r.sourceContact.2 ∧
      r.targetContact = (sourceIncomingTarget p r.sourceContact.1 i r.minusOccurrence,
        pparent p r.minusOccurrence) ∧
      r.originalIncrement = sourceIncomingParikhIncrement p i r.minusOccurrence := by
  obtain ⟨vi, hv, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hr
  split_ifs at hj with hl
  cases Option.some.inj hj
  exact ⟨List.mem_zipIdx_iff_getElem?.mp hv, hl, rfl, rfl⟩

theorem mem_sourceIncomingFrontier (p : SourceData) (F : List (PQ p × Fin p.N))
    (i : pE p) (v' : PQ p × Fin p.N) :
    v' ∈ sourceIncomingFrontier p F i ↔
      ∃ v ∈ F, ∃ j : pE p, pletter p j = v.2 ∧
        v' = (sourceIncomingTarget p v.1 i j, pparent p j) := by
  unfold sourceIncomingFrontier
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, hv'⟩
    have hs := sourceIncomingRecord_sound p F i r hr
    exact ⟨r.sourceContact, List.mem_of_getElem? hs.1, r.minusOccurrence, hs.2.1,
      hv'.symm.trans hs.2.2.1⟩
  · rintro ⟨v, hv, j, hl, rfl⟩
    obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hv
    refine ⟨⟨idx, v, j, (sourceIncomingTarget p v.1 i j, pparent p j),
      sourceIncomingParikhIncrement p i j⟩, ?_, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨(v,idx), List.mk_mem_zipIdx_iff_getElem?.mpr hidx,
      List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
    simp [hl]

/-- The executable enumerator is the same frontier transition whose event
and Haar-Markov equations were proved in Foundations. -/
theorem sourceIncomingFrontier_eq (p : SourceData) (F : List (PQ p × Fin p.N)) (i : pE p) :
    sourceIncomingFrontier p F i = (sourceTiling p).nextContactFrontier i F.toFinset := by
  ext v'
  rw [mem_sourceIncomingFrontier, SelfReplicatingTiling.nextContactFrontier_mem]
  simp only [List.mem_toFinset, sourceIncomingTarget_eq, sourceTiling]

/-- A uniform, certified emptiness filter. The unfiltered indexed records
remain available; integral candidates are NOT declared source-realized merely
because they survive this test. Unit directions require no special adapter. -/
def sourceIncomingIntegerRecords (p : SourceData) (F : List (PQ p × Fin p.N)) (i : pE p) :
    List (SourceIncomingRecord p) :=
  (sourceIncomingRecords p F i).filter fun r =>
    !(localizedFractionOutside (rel := p.rel) r.targetContact.1.val)

def sourceIncomingIntegerFrontier (p : SourceData) (F : List (PQ p × Fin p.N)) (i : pE p) :
    Finset (PQ p × Fin p.N) :=
  ((sourceIncomingIntegerRecords p F i).map SourceIncomingRecord.targetContact).toFinset

/-- Removing exactly certified fractional empty contacts preserves the event
POINTWISE. This is geometric pruning, not treating a search cap as extinction. -/
theorem sourceIncomingIntegerFrontier_event (p : SourceData)
    (F : List (PQ p × Fin p.N)) (i : pE p) :
    (sourceTiling p).frontierEvent (pparent p i) (sourceIncomingIntegerFrontier p F i) =
      (sourceTiling p).frontierEvent (pparent p i) (sourceIncomingFrontier p F i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hraw := (List.mem_filter.mp hr).1
    apply Set.mem_iUnion₂.mpr
    refine ⟨v, List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hraw, heq⟩), hxv⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hkeep : localizedFractionOutside (rel := p.rel) r.targetContact.1.val = false := by
      cases hq : localizedFractionOutside (rel := p.rel) r.targetContact.1.val with
      | false => rfl
      | true =>
        have he := contact_empty_of_localizedFractionOutside p r.targetContact.1
          (pparent p i) r.targetContact.2 hq
        have hx' : x ∈ (sourceTiling p).contact r.targetContact.1 (pparent p i) r.targetContact.2 := by
          rw [heq]
          exact hxv
        rw [he] at hx'
        exact False.elim hx'
    apply Set.mem_iUnion₂.mpr
    refine ⟨v, List.mem_toFinset.mpr ?_, hxv⟩
    apply List.mem_map.mpr
    exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [hkeep]⟩, heq⟩

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
