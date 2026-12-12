import Foundations.Substitutions.WilsonTick.FieldContinuumRefinementCharge
import Foundations.Substitutions.WilsonTick.FieldContinuumForestConnection
import Foundations.Substitutions.WilsonTick.FieldContinuumPivotExchange
import Foundations.Substitutions.WilsonTick.FieldContinuumRailForest

/-! A repair lies between consecutive native cuts. An interaction
can meet repairs in at most two consecutive layers. The summed
paid odds use the original Wilson measure and preserve the weight
on already settled parts of the history. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Native interactions whose colors must remain constant across
a proposed cut. -/
def pinnedUnpaidInteractions (paid : Finset (PinnedInteraction N a n)) :
    Finset (PinnedInteraction N a n) := by
  classical
  exact Finset.univ \ paid

private theorem mem_pinnedUnpaidInteractions {paid : Finset (PinnedInteraction N a n)}
    {i : PinnedInteraction N a n} :
    i ∈ pinnedUnpaidInteractions paid ↔ i ∉ paid := by
  classical
  simp [pinnedUnpaidInteractions]

open Foundations.Spectral.ReplicaCluster in
/-- Prescribing the exchanged and fixed reads determines the full
physical cut once a roster of interactions may be charged. Close the
exchanged reads under every unpaid plaquette and under the unpaid
terminal factor. A cut exists exactly when this reaches no fixed read. -/
theorem pinned_paid_cut_iff
    (H L D : Finset (PinnedLink N a n)) (paid : Finset (PinnedInteraction N a n)) :
    (∃ R : Finset (PinnedLink N a n), L ⊆ R ∧ Disjoint R D ∧
      pinnedCutInteractionsOffMatches H R ⊆ paid) ↔
    ∀ v ∈ D, ¬ Reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions paid) L v := by
  classical
  constructor
  · rintro ⟨R,inside,outside,bill⟩
    have all {v} (reach : Reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions paid) L v) :
        v ∈ R := by
      induction reach with
      | seed hu => exact inside hu
      | @cross i u v hi hu hv _ ih =>
        by_contra leave
        have cross : i ∈ pinnedCutInteractionsOffMatches H R :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u,hu,ih⟩,⟨v,hv,leave⟩⟩
        exact (mem_pinnedUnpaidInteractions.mp hi) (bill cross)
    exact fun v hv reach => Finset.disjoint_left.mp outside (all reach) hv
  · intro misses
    rcases separated_or_reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions paid) L D with
      ⟨R,inside,outside,closed⟩ | ⟨v,hv,hit⟩
    · refine ⟨R,inside,outside,fun i hi => ?_⟩
      by_contra free
      obtain ⟨_,⟨u,hu,huR⟩,⟨v,hv,hvR⟩⟩ := Finset.mem_filter.mp hi
      rcases closed i (mem_pinnedUnpaidInteractions.mpr free) with clear | all
      · exact Finset.disjoint_left.mp clear hu huR
      · exact hvR (all hv)
    · exact (misses v hv hit).elim

open Foundations.Spectral.ReplicaCluster in
/-- Complete the cut in relative colors around a paid representative.
The target and fixed links prescribe the relative colors by symmetric
difference. Outside the paid roster, every interaction forces its
unmatched relative colors to agree, including links off the chart. -/
theorem pinned_relative_cut_completion_iff
    (H P L D : Finset (PinnedLink N a n)) (J : Finset (PinnedInteraction N a n)) :
    let L' := (L \ P) ∪ (D ∩ P)
    let D' := (D \ P) ∪ (L ∩ P)
    (∃ R : Finset (PinnedLink N a n), L ⊆ R ∧ Disjoint R D ∧
      pinnedCutInteractionsOffMatches H (R ∆ P) ⊆ J) ↔
    ∀ v ∈ D', ¬ Reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions J) L' v := by
  classical
  intro L' D'
  have boundary (R : Finset (PinnedLink N a n)) :
      (L ⊆ R ∧ Disjoint R D) ↔ (L' ⊆ R ∆ P ∧ Disjoint (R ∆ P) D') := by
    simp only [Finset.subset_iff,Finset.disjoint_left,Finset.mem_symmDiff]
    constructor
    · rintro ⟨inside,outside⟩
      constructor
      · intro x hx
        rcases Finset.mem_union.mp hx with ha|hb
        · obtain ⟨hL,hP⟩ := Finset.mem_sdiff.mp ha
          exact Or.inl ⟨inside hL,hP⟩
        · obtain ⟨hD,hP⟩ := Finset.mem_inter.mp hb
          exact Or.inr ⟨hP,fun hR => outside hR hD⟩
      · intro x hx hD'
        rcases Finset.mem_union.mp hD' with ha|hb
        · obtain ⟨hD,hP⟩ := Finset.mem_sdiff.mp ha
          exact hx.elim (fun e => outside e.1 hD) (fun e => hP e.1)
        · obtain ⟨hL,hP⟩ := Finset.mem_inter.mp hb
          exact hx.elim (fun e => e.2 hP) (fun e => e.2 (inside hL))
    · rintro ⟨inside,outside⟩
      constructor
      · intro x hL
        by_cases hP : x ∈ P
        · by_contra off
          exact outside (Or.inr ⟨hP,off⟩) (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hL,hP⟩))
        · have hx := inside (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL,hP⟩))
          exact hx.elim And.left (fun e => (hP e.1).elim)
      · intro x hR hD
        by_cases hP : x ∈ P
        · have h := inside (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hD,hP⟩))
          exact h.elim (fun e => e.2 hP) (fun e => e.2 hR)
        · exact outside (Or.inl ⟨hR,hP⟩) (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hD,hP⟩))
  rw [← pinned_paid_cut_iff H L' D' J]
  constructor
  · rintro ⟨R,Lr,Dr,paid⟩
    obtain ⟨head,tail⟩ := (boundary R).mp ⟨Lr,Dr⟩
    exact ⟨R ∆ P,head,tail,paid⟩
  · rintro ⟨Q,Lq,Dq,paid⟩
    let R := Q ∆ P
    have h : R ∆ P = Q := symmDiff_symmDiff_cancel_right P Q
    obtain ⟨head,tail⟩ := (boundary R).mpr (by rw [h]; exact ⟨Lq,Dq⟩)
    exact ⟨R,head,tail,by rw [h]; exact paid⟩

/-- An unchanged temporal column passes through the full range of
Wilson interactions. Exchanging its end while fixing its beginning
must charge at least one native temporal plaquette of that column,
unless the intervening records already contain a held match. -/
theorem pinned_paid_cut_crosses_temporal_column
    (H R : Finset (PinnedLink N a n)) (e : Tile a n) (s t : Fin (N+1))
    (ordered : s.val ≤ t.val) (start : (s,e) ∉ R) (stop : (t,e) ∈ R)
    (off : ∀ u : Fin (N+1), s.val ≤ u.val → u.val ≤ t.val → (u,e) ∉ H) :
    ∃ j : Fin N, s.val ≤ j.val ∧ j.val < t.val ∧
      (Sum.inr (j,Sum.inl e) : PinnedInteraction N a n) ∈ pinnedCutInteractionsOffMatches H R := by
  classical
  let moved := (Finset.univ : Finset (Fin (N+1))).filter
    (fun u => s.val ≤ u.val ∧ u.val ≤ t.val ∧ (u,e) ∈ R)
  have hit : t ∈ moved := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ordered,le_rfl,stop⟩
  let v := moved.min' ⟨t,hit⟩
  have hv := (Finset.mem_filter.mp (moved.min'_mem ⟨t,hit⟩)).2
  have strict : s.val < v.val := by
    refine lt_of_le_of_ne hv.1 (fun h => ?_)
    exact start (Fin.ext h ▸ hv.2.2)
  let j : Fin N := ⟨v.val-1,by have := v.isLt; omega⟩
  have succ : j.succ = v := Fin.ext (by dsimp [j]; omega)
  have past : s.val ≤ j.val := by dsimp [j]; omega
  have before : (j.castSucc,e) ∉ R := by
    intro h
    have seen : j.castSucc ∈ moved := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,past,by dsimp [j]; omega, h⟩
    have hle := moved.min'_le j.castSucc seen
    have bad : v.val ≤ j.val := hle
    dsimp [j] at bad
    omega
  let p : PinnedInteraction N a n := .inr (j,.inl e)
  have a₁ : (j.succ,e) ∈ pinnedUnmatchedSupport H p := Finset.mem_sdiff.mpr
    ⟨by simp [p,pinnedInteractionSupport],by rw [succ]; exact off v hv.1 hv.2.1⟩
  have a₀ : (j.castSucc,e) ∈ pinnedUnmatchedSupport H p := Finset.mem_sdiff.mpr
    ⟨by simp [p,pinnedInteractionSupport],off j.castSucc past (by dsimp [j]; omega)⟩
  exact ⟨j,past,by dsimp [j]; omega,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨(j.succ,e),a₁,succ.symm ▸ hv.2.2⟩,⟨(j.castSucc,e),a₀,before⟩⟩⟩

/-- The count of paid plaquettes traversed by a physical route.
All other interactions, including the terminal factor if present,
are traversed at cost zero. -/
def pinnedInteractionToll (J : Finset (PinnedInteraction N a n)) (i : PinnedInteraction N a n) : ℕ := by
  classical
  exact if i ∈ J then 1 else 0

/-- An occurrence walk retains its full Wilson interaction supports
after removing held matches. Its length counts just the interactions
in the fixed roster. -/
inductive PinnedPaidReach (H L : Finset (PinnedLink N a n))
    (J : Finset (PinnedInteraction N a n)) : ℕ → PinnedLink N a n → Prop
  | seed {v} : v ∈ L → PinnedPaidReach H L J 0 v
  | cross {d i v w} : v ∈ pinnedUnmatchedSupport H i → w ∈ pinnedUnmatchedSupport H i →
      PinnedPaidReach H L J d v → PinnedPaidReach H L J (d+pinnedInteractionToll J i) w

open Foundations.Spectral.ReplicaCluster in
/-- An unpaid part of a physical walk changes its endpoint but
does not change its exact paid crossing count. -/
theorem pinned_paid_reach_follow_unpaid {H L : Finset (PinnedLink N a n)}
    {J : Finset (PinnedInteraction N a n)} {d : ℕ} {v w : PinnedLink N a n}
    (path : PinnedPaidReach H L J d v)
    (tail : Reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions J) {v} w) :
    PinnedPaidReach H L J d w := by
  classical
  induction tail with
  | seed hz => exact (Finset.mem_singleton.mp hz).symm ▸ path
  | @cross i x y h hx hy _ ih =>
      have toll : pinnedInteractionToll J i = 0 := by
        simp [pinnedInteractionToll,(mem_pinnedUnpaidInteractions.mp h)]
      simpa only [toll,add_zero] using ih.cross hx hy

/-- Only the read addresses and the endpoints of paid interactions
are needed to keep exact accounts. An ambient path between two of
these addresses is a single zero-cost move. -/
def pinnedPaidBoundary (H L D : Finset (PinnedLink N a n))
    (J : Finset (PinnedInteraction N a n)) : Finset (PinnedLink N a n) :=
  L ∪ D ∪ J.biUnion (pinnedUnmatchedSupport H)

open Foundations.Spectral.ReplicaCluster in
inductive PinnedBoundaryPaidReach (H L D : Finset (PinnedLink N a n))
    (J : Finset (PinnedInteraction N a n)) : ℕ → PinnedLink N a n → Prop
  | seed {v} : v ∈ L → PinnedBoundaryPaidReach H L D J 0 v
  | free {d v w} : w ∈ pinnedPaidBoundary H L D J →
      Reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions J) {v} w →
      PinnedBoundaryPaidReach H L D J d v → PinnedBoundaryPaidReach H L D J d w
  | pay {d i v w} : i ∈ J → v ∈ pinnedUnmatchedSupport H i → w ∈ pinnedUnmatchedSupport H i →
      PinnedBoundaryPaidReach H L D J d v → PinnedBoundaryPaidReach H L D J (d+1) w

open Foundations.Spectral.ReplicaCluster in
/-- Contracting the ambient walks preserves the complete native
coverage with all paid crossings counted at their original addresses. -/
theorem pinned_boundary_paid_reach_iff (H L D : Finset (PinnedLink N a n))
    (J : Finset (PinnedInteraction N a n)) (d : ℕ) (w : PinnedLink N a n)
    (atBoundary : w ∈ pinnedPaidBoundary H L D J) :
    PinnedBoundaryPaidReach H L D J d w ↔ PinnedPaidReach H L J d w := by
  classical
  constructor
  · intro path
    clear atBoundary
    induction path with
    | seed h => exact .seed h
    | free _ tail _ ih => exact pinned_paid_reach_follow_unpaid ih tail
    | @pay k i u v hi hu hv _ ih =>
      have toll : pinnedInteractionToll J i = 1 := by simp [pinnedInteractionToll,hi]
      simpa only [toll] using ih.cross hu hv
  · intro path
    have split : ∃ v, PinnedBoundaryPaidReach H L D J d v ∧
        Reached (pinnedUnmatchedSupport H) (pinnedUnpaidInteractions J) {v} w := by
      clear atBoundary
      induction path with
      | @seed v h => exact ⟨v,.seed h,.seed (Finset.mem_singleton_self _)⟩
      | @cross k i u v hu hv early ih =>
        obtain ⟨x,paid,tail⟩ := ih
        by_cases hi : i ∈ J
        · have boundary : u ∈ pinnedPaidBoundary H L D J :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hu⟩)
          have part := PinnedBoundaryPaidReach.pay hi hu hv
            (PinnedBoundaryPaidReach.free boundary tail paid)
          have toll : pinnedInteractionToll J i = 1 := by simp [pinnedInteractionToll,hi]
          rw [toll]
          exact ⟨v,part,.seed (Finset.mem_singleton_self _)⟩
        · have toll : pinnedInteractionToll J i = 0 := by simp [pinnedInteractionToll,hi]
          rw [toll,add_zero]
          exact ⟨x,paid,.cross (mem_pinnedUnpaidInteractions.mpr hi) hu hv tail⟩
    obtain ⟨v,paid,tail⟩ := split
    exact .free atBoundary tail paid

/-- A route pays for a transition only when one of the two native
addresses is marked. Crossing a plaquette through two unmarked
members carries no toll, even if a third member is marked. -/
def pinnedMarkedToll (G : Finset (PinnedLink N a n)) (x y : PinnedLink N a n) : ℕ := by
  classical
  exact if x ∈ G ∨ y ∈ G then 1 else 0

inductive PinnedMarkedReach (H L G : Finset (PinnedLink N a n)) : ℕ → PinnedLink N a n → Prop
  | seed {v} : v ∈ L → PinnedMarkedReach H L G 0 v
  | cross {d i v w} : v ∈ pinnedUnmatchedSupport H i → w ∈ pinnedUnmatchedSupport H i →
      PinnedMarkedReach H L G d v → PinnedMarkedReach H L G (d+pinnedMarkedToll G v w) w

set_option maxHeartbeats 1000000 in
/-- Build complete native cuts from the first arrivals at alternate
paid levels. Every straddling pair has an address assigned to its
stage, and the stage rosters are disjoint. Earlier interactions are
covered by later cuts even when the cuts run through the ambient. -/
theorem pinned_marked_reach_builds_exterior_monochromatic_separators
    (H L D G : Finset (PinnedLink N a n)) (M : ℕ)
    (gap : ∀ d < 2*M, ∀ v ∈ D, ¬ PinnedMarkedReach H L G d v) :
    ∃ (R P : Fin M → Finset (PinnedLink N a n)), Monotone R ∧
      (∀ k, L ⊆ R k ∧ Disjoint (R k) D ∧ P k ⊆ G \ H ∧
        pinnedCutInteractionsOffMatches (H ∪ P k) (R k) = ∅) ∧
      (∀ j k, j ≠ k → Disjoint (P j) (P k)) ∧
      ∀ j k, j < k → ∀ i ∈ pinnedCutInteractionsOffMatches H (R j),
        pinnedUnmatchedSupport H i ⊆ R k := by
  classical
  let R (j : Fin M) : Finset (PinnedLink N a n) :=
    Finset.univ.filter fun v => ∃ d ≤ 2*j.val, PinnedMarkedReach H L G d v
  let P (j : Fin M) : Finset (PinnedLink N a n) := (G \ H).filter fun v =>
    (∃ d ≤ 2*j.val+1, PinnedMarkedReach H L G d v) ∧
      ∀ d < 2*j.val, ¬ PinnedMarkedReach H L G d v
  have reads (j : Fin M) (v : PinnedLink N a n) : v ∈ R j ↔
      ∃ d ≤ 2*j.val, PinnedMarkedReach H L G d v := by simp [R]
  have marks (j : Fin M) (v : PinnedLink N a n) : v ∈ P j ↔ v ∈ G \ H ∧
      (∃ d ≤ 2*j.val+1, PinnedMarkedReach H L G d v) ∧
        ∀ d < 2*j.val, ¬ PinnedMarkedReach H L G d v := by simp [P]
  have toll (v w : PinnedLink N a n) : pinnedMarkedToll G v w ≤ 1 := by
    unfold pinnedMarkedToll
    split <;> omega
  have mono : Monotone R := fun j k jk v hv => by
    obtain ⟨d,h,p⟩ := (reads j v).mp hv
    exact (reads k v).mpr ⟨d,h.trans (Nat.mul_le_mul_left 2 jk),p⟩
  have crosses (j : Fin M) (i : PinnedInteraction N a n)
      {v w : PinnedLink N a n} (hv : v ∈ pinnedUnmatchedSupport H i)
      (hw : w ∈ pinnedUnmatchedSupport H i) (left : v ∈ R j) (right : w ∉ R j) : v ∈ P j ∨ w ∈ P j := by
    obtain ⟨d,hd,p⟩ := (reads j v).mp left
    have step := p.cross hv hw
    by_cases vG : v ∈ G
    · refine Or.inl ((marks j v).mpr ⟨Finset.mem_sdiff.mpr ⟨vG,(Finset.mem_sdiff.mp hv).2⟩,
        ⟨d,by omega,p⟩,fun k hk p' => ?_⟩)
      exact right ((reads j w).mpr ⟨k+pinnedMarkedToll G v w,by have := toll v w; omega,p'.cross hv hw⟩)
    · by_cases wG : w ∈ G
      · refine Or.inr ((marks j w).mpr ⟨Finset.mem_sdiff.mpr ⟨wG,(Finset.mem_sdiff.mp hw).2⟩,
          ⟨d+pinnedMarkedToll G v w,by have := toll v w; omega,step⟩,
          fun k hk p' => right ((reads j w).mpr ⟨k,hk.le,p'⟩)⟩)
      · rw [show pinnedMarkedToll G v w = 0 by simp [pinnedMarkedToll,vG,wG],add_zero] at step
        exact (right ((reads j w).mpr ⟨d,hd,step⟩)).elim
  refine ⟨R,P,mono,?_,?_,?_⟩
  · intro j
    refine ⟨fun v h => (reads j v).mpr ⟨0,Nat.zero_le _,.seed h⟩,
      Finset.disjoint_left.mpr ?_,Finset.filter_subset _ _,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    · intro v hv hD
      obtain ⟨d,hd,road⟩ := (reads j v).mp hv
      exact gap d (by have := j.isLt; omega) v hD road
    · intro i hi
      obtain ⟨_,⟨v,hv,left⟩,⟨w,hw,right⟩⟩ := Finset.mem_filter.mp hi
      have hv' : v ∈ pinnedUnmatchedSupport H i := by
        obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨on,fun h => off (Finset.mem_union_left _ h)⟩
      have hw' : w ∈ pinnedUnmatchedSupport H i := by
        obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hw
        exact Finset.mem_sdiff.mpr ⟨on,fun h => off (Finset.mem_union_left _ h)⟩
      rcases crosses j i hv' hw' left right with on|on
      · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ on)
      · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ on)
  · have apart (j k : Fin M) (h : j < k) : Disjoint (P j) (P k) := by
      apply Finset.disjoint_left.mpr
      intro v hj hk
      obtain ⟨_,⟨d,hd,p⟩,_⟩ := (marks j v).mp hj
      exact ((marks k v).mp hk).2.2 d (by change j.val < k.val at h; omega) p
    intro j k ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact apart j k lt
    · exact (apart k j lt).symm
  · intro j k jk i hi v hv
    obtain ⟨_,⟨w,hw,on⟩,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨d,hd,p⟩ := (reads j w).mp on
    exact (reads k v).mpr ⟨d+pinnedMarkedToll G w v,
      by change j.val < k.val at jk; have := toll w v; omega,p.cross hw hv⟩

/-- A single roster suffices to build every ordered cut. The cuts
are the first-arrival levels of the number of paid plaquettes.
A plaquette crossing one level is absorbed entirely by the next. -/
theorem pinned_paid_reach_builds_separators
    (H L D : Finset (PinnedLink N a n)) (J : Finset (PinnedInteraction N a n)) (M : ℕ)
    (gap : ∀ d < M, ∀ v ∈ D, ¬ PinnedPaidReach H L J d v) :
    ∃ R : Fin M → Finset (PinnedLink N a n), Monotone R ∧
      (∀ j, L ⊆ R j ∧ Disjoint (R j) D ∧ pinnedCutInteractionsOffMatches H (R j) ⊆ J) ∧
      ∀ j k, j ≠ k → Disjoint (pinnedCutInteractionsOffMatches H (R j))
        (pinnedCutInteractionsOffMatches H (R k)) := by
  classical
  let R (j : Fin M) : Finset (PinnedLink N a n) :=
    Finset.univ.filter fun v => ∃ d ≤ j.val, PinnedPaidReach H L J d v
  have ever (j) (v) : v ∈ R j ↔ ∃ d ≤ j.val, PinnedPaidReach H L J d v := by simp [R]
  have mono : Monotone R := by
    intro j k hj v hv
    obtain ⟨d,hd,road⟩ := (ever j v).mp hv
    exact (ever k v).mpr ⟨d,hd.trans hj,road⟩
  have fact (j : Fin M) (i : PinnedInteraction N a n)
      (hit : i ∈ pinnedCutInteractionsOffMatches H (R j)) :
      i ∈ J ∧ ∀ k : Fin M, j < k → pinnedUnmatchedSupport H i ⊆ R k := by
    obtain ⟨_,⟨v,hv,on⟩,⟨w,hw,off⟩⟩ := Finset.mem_filter.mp hit
    obtain ⟨d,hd,road⟩ := (ever j v).mp on
    have paid : i ∈ J := by
      by_contra h
      have edge := road.cross hv hw
      rw [show pinnedInteractionToll J i = 0 by simp [pinnedInteractionToll,h],add_zero] at edge
      exact off ((ever j w).mpr ⟨d,hd,edge⟩)
    refine ⟨paid,fun k hk u hu => (ever k u).mpr ⟨d+1,by omega,?_⟩⟩
    have edge := road.cross hv hu
    simpa only [show pinnedInteractionToll J i = 1 by simp [pinnedInteractionToll,paid]] using edge
  refine ⟨R,mono,fun j => ⟨?_,?_,fun i hi => (fact j i hi).1⟩,?_⟩
  · exact fun v hv => (ever j v).mpr ⟨0,Nat.zero_le _,.seed hv⟩
  · exact Finset.disjoint_left.mpr fun v hv hd => by
      obtain ⟨d,hle,h⟩ := (ever j v).mp hv
      exact gap d (hle.trans_lt j.isLt) v hd h
  · have ascending (j k : Fin M) (hk : j < k) :
        Disjoint (pinnedCutInteractionsOffMatches H (R j))
          (pinnedCutInteractionsOffMatches H (R k)) := by
      apply Finset.disjoint_left.mpr
      intro i hj hi
      obtain ⟨_,_,⟨v,hv,off⟩⟩ := Finset.mem_filter.mp hi
      exact off ((fact j i hj).2 k hk hv)
    intro j k h
    rcases lt_or_gt_of_ne h with h|h
    · exact ascending j k h
    · exact (ascending k j h).symm

/-- All temporal plaquettes in the window with an unmatched member
on each of their two physical slices. -/
def pinnedUnmatchedTimeWindow (H : Finset (PinnedLink N a n)) (s M : ℕ) :
    Finset (PinnedInteraction N a n) := by
  classical
  exact Finset.univ.filter fun i =>
    match i with
    | .inr (j,.inl e) =>
        s ≤ j.val ∧ j.val < s+M ∧ (j.castSucc,e) ∉ H ∧ (j.succ,e) ∉ H
    | _ => False

/-- Every physical path through the time window must traverse its
full width in paid plaquettes. Spatial detours and the terminal
factor stay within one slice. -/
theorem pinned_paid_time_window_le_path_cost
    (H L : Finset (PinnedLink N a n)) (s M : ℕ)
    (late : ∀ v ∈ L, s+M ≤ v.1.val) {d : ℕ} {v : PinnedLink N a n}
    (path : PinnedPaidReach H L (pinnedUnmatchedTimeWindow H s M) d v) :
    min M (s+M-v.1.val) ≤ d := by
  classical
  induction path with
  | seed hv => simp [Nat.sub_eq_zero_of_le (late _ hv)]
  | @cross d i u v hu hv _ ih =>
    let J := pinnedUnmatchedTimeWindow H s M
    change min M (s+M-v.1.val) ≤ d + pinnedInteractionToll J i
    have within : v.1.val = u.1.val →
        min M (s+M-v.1.val) ≤ d + pinnedInteractionToll J i :=
      fun h => (h ▸ ih).trans (Nat.le_add_right _ _)
    have uSupp := (Finset.mem_sdiff.mp hu).1
    have vSupp := (Finset.mem_sdiff.mp hv).1
    rcases i with _|⟨j,e|f|f⟩
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp uSupp
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp vSupp
      exact within rfl
    · simp only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] at uSupp vSupp
      rcases uSupp with h|h <;> rcases vSupp with k|k <;> subst u <;> subst v
      · exact within rfl
      · have mono : s+M-(j.succ : Fin (N+1)).val ≤ s+M-j.castSucc.val := by
          simp only [Fin.val_succ,Fin.val_castSucc]
          omega
        exact ((min_le_min_left _ mono).trans ih).trans (Nat.le_add_right _ _)
      · by_cases window : s ≤ j.val ∧ j.val < s+M
        · have both : (Sum.inr (j,Sum.inl e) : PinnedInteraction N a n) ∈ J := by
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,window.1,window.2,
              (Finset.mem_sdiff.mp hv).2,(Finset.mem_sdiff.mp hu).2⟩
          rw [show pinnedInteractionToll J (.inr (j,.inl e)) = 1 by simp [pinnedInteractionToll,both]]
          simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
          omega
        · simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
          omega
      · exact within rfl
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp uSupp
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp vSupp
      exact within rfl
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp uSupp
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp vSupp
      exact within rfl

/-- Order a family of complete native cuts by the number of cuts
containing each address. The first cut keeps the intersection, and
each later cut adds the next level of this count. -/
def orderedPinnedCut {M : ℕ} (R : Fin M → Finset (PinnedLink N a n))
    (k : Fin M) : Finset (PinnedLink N a n) := by
  classical
  exact Finset.univ.filter fun v => M-k.val ≤ ∑ j : Fin M, (if v ∈ R j then 1 else 0 : ℕ)

theorem ordered_pinned_cut_monotone {M : ℕ} (R : Fin M → Finset (PinnedLink N a n)) :
    Monotone (orderedPinnedCut R) := by
  classical
  intro j k h v hv
  have atJ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Nat.sub_le_sub_left h M).trans atJ⟩

theorem ordered_pinned_cut_keeps_prescribed_reads {M : ℕ}
    (R : Fin M → Finset (PinnedLink N a n)) (L D : Finset (PinnedLink N a n))
    (inside : ∀ j, L ⊆ R j) (outside : ∀ j, Disjoint (R j) D) (k : Fin M) :
    L ⊆ orderedPinnedCut R k ∧ Disjoint (orderedPinnedCut R k) D := by
  classical
  constructor
  · intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp only [inside _ hv,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact Nat.sub_le _ _
  · apply Finset.disjoint_left.mpr
    intro v hv hd
    have each (j) : v ∉ R j := fun h => Finset.disjoint_left.mp (outside j) h hd
    have stripe := (Finset.mem_filter.mp hv).2
    simp only [each,if_false,Finset.sum_const_zero] at stripe
    have bound := k.isLt
    omega

set_option maxHeartbeats 900000 in
/-- Ordering complete cuts does not add a single physical
straddler. Each old straddler is assigned to exactly one new cut,
with the same colors on all unmatched reads of its support. -/
theorem ordered_pinned_cut_reassigns_straddlers {M : ℕ}
    (H : Finset (PinnedLink N a n)) (R : Fin M → Finset (PinnedLink N a n))
    (apart : ∀ j k, j ≠ k → Disjoint (pinnedCutInteractionsOffMatches H (R j))
      (pinnedCutInteractionsOffMatches H (R k))) :
    (∀ k i, i ∈ pinnedCutInteractionsOffMatches H (orderedPinnedCut R k) →
      ∃ j, i ∈ pinnedCutInteractionsOffMatches H (R j)) ∧
    ∀ j i, i ∈ pinnedCutInteractionsOffMatches H (R j) →
      ∃ k, i ∈ pinnedCutInteractionsOffMatches H (orderedPinnedCut R k) ∧
        (∀ l, i ∈ pinnedCutInteractionsOffMatches H (orderedPinnedCut R l) → l = k) ∧
        ∀ v ∈ pinnedUnmatchedSupport H i, v ∈ orderedPinnedCut R k ↔ v ∈ R j := by
  classical
  let J : Finset (Fin M) := Finset.univ
  let cnt (v : PinnedLink N a n) : ℕ := ∑ j ∈ J, if v ∈ R j then 1 else 0
  have leM (v) : cnt v ≤ M := by
    calc
      _ ≤ ∑ j ∈ J, (1:ℕ) := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      _ = _ := by simp [J]
  let Q := orderedPinnedCut R
  have memQ (k : Fin M) (v) : v ∈ Q k ↔ M-k.val ≤ cnt v := by
    simp [Q,orderedPinnedCut,cnt,J]
  have same {i j u v} (clear : i ∉ pinnedCutInteractionsOffMatches H (R j))
      (hu : u ∈ pinnedUnmatchedSupport H i) (hv : v ∈ pinnedUnmatchedSupport H i) :
      u ∈ R j ↔ v ∈ R j := by
    constructor
    · intro h
      by_contra h'
      exact clear (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u,hu,h⟩,⟨v,hv,h'⟩⟩)
    · intro h
      by_contra h'
      exact clear (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,h⟩,⟨u,hu,h'⟩⟩)
  constructor
  · intro k i hk
    by_contra none
    push Not at none
    obtain ⟨_,⟨u,hu,huQ⟩,⟨v,hv,hvQ⟩⟩ := Finset.mem_filter.mp hk
    have e : cnt u = cnt v := Finset.sum_congr rfl fun j _ => by
      simp only [same (none j) hu hv]
    exact hvQ ((memQ k v).mpr (e ▸ (memQ k u).mp huQ))
  · intro j i hj
    obtain ⟨_,⟨x,hx,hxR⟩,⟨y,hy,hyR⟩⟩ := Finset.mem_filter.mp hj
    let base : ℕ := ∑ l ∈ J.erase j, if x ∈ R l then 1 else 0
    have counts (v) (hv : v ∈ pinnedUnmatchedSupport H i) :
        cnt v = base + (if v ∈ R j then 1 else 0) := by
      unfold cnt base
      rw [← Finset.sum_erase_add J _ (show j ∈ J from Finset.mem_univ j)]
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      have clear : i ∉ pinnedCutInteractionsOffMatches H (R l) :=
        fun h => Finset.disjoint_left.mp (apart j l (Finset.ne_of_mem_erase hl).symm) hj h
      simp only [same clear hv hx]
    have cap : base+1 ≤ M := by simpa only [counts x hx,hxR,if_true] using leM x
    let k : Fin M := ⟨M-(base+1),by omega⟩
    have level : M-k.val = base+1 := by dsimp [k]; omega
    have colors (v) (hv : v ∈ pinnedUnmatchedSupport H i) : v ∈ Q k ↔ v ∈ R j := by
      rw [memQ,level,counts v hv]
      by_cases h : v ∈ R j <;> simp [h]
    refine ⟨k,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,⟨x,hx,(colors x hx).mpr hxR⟩,⟨y,hy,fun h => hyR ((colors y hy).mp h)⟩⟩,
      ?_,colors⟩
    intro l hl
    obtain ⟨_,⟨u,hu,huR⟩,⟨v,hv,hvR⟩⟩ := Finset.mem_filter.mp hl
    have top : M-l.val ≤ base+1 := ((memQ l u).mp huR).trans (by
      rw [counts u hu]
      split_ifs <;> omega)
    have bottom : base < M-l.val := lt_of_le_of_lt (by rw [counts v hv]; split_ifs <;> omega)
      (lt_of_not_ge (fun h => hvR ((memQ l v).mpr h)))
    apply Fin.ext
    have hi := l.isLt
    have hj := k.isLt
    omega

/-- A repair changes ownership only inside its new shell. Tree
records may be included in the shell and then removed exactly. -/
def nativeLayerRepair (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) (k : ℕ) : Finset (PinnedLink N a n) :=
  (C k \ pinnedContourLayers B k) \ H

/-- Every new straddler is absorbed by the second next layer.
Repairs separated by two layers therefore share no such action
term. This uses the entire Wilson interaction support. -/
theorem native_layer_repairs_apart (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) {i j : ℕ} (room : i+2 ≤ j)
    (hi : C i ⊆ pinnedContourLayers B (i+1)) :
    Disjoint (pinnedCutInteractionsOffMatches H (nativeLayerRepair H B C i))
      (pinnedCutInteractionsOffMatches H (nativeLayerRepair H B C j)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨_,⟨u,hu,ui⟩,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,⟨v,hv,vj⟩,_⟩ := Finset.mem_filter.mp hq
  have hold : u ∈ pinnedContourLayers B (i+1) :=
    hi (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ui).1).1
  have covered : v ∈ pinnedContourLayers B (i+2) := by
    change v ∈ pinnedContourGrow (pinnedContourLayers B (i+1))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,
      (Finset.mem_sdiff.mp hv).1,u,(Finset.mem_sdiff.mp hu).1,hold⟩)
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp vj).1).2
    (pinned_contour_layers_mono B room covered)

open Classical in
/-- Allocate all repaired interactions to one roster. Each native
term can be charged twice, independently of the volume and number
of layers. The parity partition is just the incidence proof. -/
theorem sum_native_layer_repair_charges_le (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (within : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1))
    (f : PinnedInteraction N a n → ℝ) (f0 : ∀ i, 0 ≤ f i) :
    let R k := pinnedCutInteractionsOffMatches H (nativeLayerRepair H B C k)
    (∑ k ∈ Finset.range M,∑ i ∈ R k,f i) ≤
      2*(∑ i ∈ (Finset.range M).biUnion R,f i) := by
  classical
  intro R
  let J := Finset.range M
  let A := J.biUnion R
  have cost (K : Finset ℕ) (sub : K ⊆ J) (par : ∀ i ∈ K, ∀ j ∈ K, i%2 = j%2) :
      (∑ k ∈ K,∑ i ∈ R k,f i) ≤ ∑ i ∈ A,f i := by
    have apart : (K : Set ℕ).PairwiseDisjoint R := by
      intro i hi j hj ne
      have h := par i hi j hj
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact native_layer_repairs_apart H B C (by omega) (within i (Finset.mem_range.mp (sub hi)))
      · exact (native_layer_repairs_apart H B C (by omega)
          (within j (Finset.mem_range.mp (sub hj)))).symm
    rw [← Finset.sum_biUnion apart]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => f0 p)
    intro p hp
    obtain ⟨k,hk,has⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨k,sub hk,has⟩
  let even (k : ℕ) := k%2 = 0
  have a := cost (J.filter even) (Finset.filter_subset _ _)
    (fun i hi j hj => ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm)
  have b := cost (J.filter (fun k => ¬even k)) (Finset.filter_subset _ _) (fun i hi j hj => by
    have pi := (Finset.mem_filter.mp hi).2
    have pj := (Finset.mem_filter.mp hj).2
    dsimp only [even] at pi pj
    omega)
  have split := Finset.sum_filter_add_sum_filter_not J even (fun k => ∑ i ∈ R k,f i)
  change (∑ k ∈ J,∑ i ∈ R k,f i) ≤ 2*∑ i ∈ A,f i
  linarith only [split,a,b]

private theorem framed_off_tree_member_sq_bm
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (v : PinnedLink N a n) :
    BM (fun w : PairedHistory N a n =>
      let q := repaintPairedHistory (U ((joinStationaryShell H).symm w).1)⁻¹ w
      (pinnedOffMatchesChord q.1 q.2 H v)^2) := by
  apply bm_of_selected_shell_frame H U Um (fun q => (pinnedOffMatchesChord q.1 q.2 H v)^2)
  by_cases hv : v ∈ H
  · simp only [pinnedOffMatchesChord,if_pos hv]
    exact continuous_const
  · simp only [pinnedOffMatchesChord,if_neg hv]
    apply Continuous.pow _ 2
    let lift (u : SUtwo.El) := (Orient.lift u : ℍ[ℝ])
    have lc : Continuous lift := continuous_subtype_val.comp Orient.lift_cont
    have node (j : Fin (N+1)) : Continuous (fun z : PairedHistory N a n =>
        Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j) := by
      induction j using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
    unfold pinnedExchangeChord pinnedHistoryLink
    exact ((lc.comp ((continuous_apply v.2).comp (node v.1).snd)).sub
      (lc.comp ((continuous_apply v.2).comp (node v.1).fst))).norm

private theorem bm_finsetSum {X I : Type*} [MeasurableSpace X] [Nonempty X] (T : Finset I) (f : I → X → ℝ)
    (hb : ∀ i ∈ T, BM (f i)) : BM (fun x => ∑ i ∈ T, f i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (BM.const (X := X) 0)
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have old := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have next := (hb i (Finset.mem_insert_self _ _)).sub ((BM.const 0).sub old)
    simpa only [zero_sub,sub_neg_eq_add] using next

/-- The undivided action of a large exchange is paid by the specified
roster of actual Wilson interactions. The same squared chord pays
both orientations of a cut because the exchange only swaps its order. -/
theorem held_framed_cut_abs_action_le_paid_interactions
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (J : Finset (PinnedInteraction N a n))
    (guard : ∀ e : Tile a n, (0,e) ∉ R)
    (sub : pinnedCutInteractionsOffMatches H R ⊆ J)
    (vacuum : (Sum.inl () : PinnedInteraction N a n) ∉ J)
    (z : PairedHistory N a n)
    (matched : ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2) :
    let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    |heldFramedMaskAction β H U R z| ≤
      ∑ i ∈ J, (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
        (pinnedOffMatchesChord q.1 q.2 H v)^2) := by
  intro q
  let r := exchangePinnedHistory R q.2
  let D (p : Fin N → WilsonSlicePair a n) (v : PinnedLink N a n) :=
    pinnedOffMatchesChord q.1 p H v
  let B (p : Fin N → WilsonSlicePair a n) : ℝ :=
    ∑ i ∈ J, (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,(D p v)^2)
  have safe : Disjoint R (pinnedDisagreement N q.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hr hd
    have h : j = 0 := ((Finset.mem_filter.mp hd).2).1
    exact guard e (h ▸ hr)
  have matched' (v) (hv : v ∈ H) :
      (pinnedHistoryLink q.1 r v).1 = (pinnedHistoryLink q.1 r v).2 := by
    unfold r
    rw [pinnedHistoryLink_exchange q.1 q.2 R safe]
    split_ifs
    · exact (matched v hv).symm
    · exact matched v hv
  have chord (v) : D r v = D q.2 v := by
    unfold D r pinnedOffMatchesChord
    by_cases h : v ∈ H
    · simp only [h,if_pos]
    · simp only [if_neg h,pinnedExchangeChord,pinnedHistoryLink_exchange q.1 q.2 R safe]
      split_ifs
      · exact norm_sub_rev _ _
      · rfl
  have stable : B r = B q.2 := by simp only [B,chord]
  have upper (p : Fin N → WilsonSlicePair a n)
      (same : ∀ v ∈ H, (pinnedHistoryLink q.1 p v).1 = (pinnedHistoryLink q.1 p v).2) :
      pinnedContourLogAction β q.1 p R ≤ B p := by
    have h := pinned_contour_action_le_off_matches_pairs hβ q.1 p H R same
      (fun hit => vacuum (sub hit))
    exact h.trans ((Finset.sum_le_sum fun i _ =>
      pinned_off_matches_pair_charge_le_squared_members hβ hn q.1 p H i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  change |pinnedContourLogAction β q.1 q.2 R| ≤ B q.2
  have other := upper r matched'
  rw [stable,show pinnedContourLogAction β q.1 r R = -pinnedContourLogAction β q.1 q.2 R
    from pinned_contour_log_action_exchange β q.1 q.2 R safe] at other
  exact abs_le.mpr ⟨neg_le.mp other,upper q.2 matched⟩

set_option maxHeartbeats 900000 in
/-- The roster pays the original contour odds on any retained law.
Both the odds and the charge use the full Wilson coupling. -/
theorem held_framed_cut_retained_payment_of_interactions
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (J : Finset (PinnedInteraction N a n))
    (guard : ∀ e : Tile a n, (0,e) ∉ R)
    (sub : pinnedCutInteractionsOffMatches H R ⊆ J)
    (vacuum : (Sum.inl () : PinnedInteraction N a n) ∉ J)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (W : PairedHistory N a n → ℝ) (Wb : BM W) (W0 : ∀ z, 0 ≤ W z) {C : ℝ} :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let B (z : PairedHistory N a n) := ∑ i ∈ J, (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
      let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedOffMatchesChord q.1 q.2 H v)^2)
    (∫ z,W z*B z ∂μ) ≤ C*(∫ z,W z ∂μ) →
      Real.exp (-C)*(∫ z,W z ∂μ) ≤
        ∫ z,W z*(1-|contourOdds (heldFramedMaskAction β H U R z)|) ∂μ := by
  intro μ B mean
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let A := heldFramedMaskAction β H U R
  have Bd : BM B := bm_finsetSum J _ (fun i _ => (BM.const (3*β/2)).mul
    (bm_finsetSum (pinnedInteractionSupport i) _ (fun v _ => framed_off_tree_member_sq_bm H U Um v)))
  have B0 (z : PairedHistory N a n) : 0 ≤ B z :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have eb : BM (fun z => Real.exp (-B z)) :=
    ⟨Bd.1.neg.exp,1,fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (B0 z)))⟩
  have Ab := (held_framed_mask_action_bm hβ H U Um R).1
  have ob : BM (fun z => |contourOdds (A z)|) :=
    ⟨(continuous_contourOdds.measurable.comp Ab).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have bound (z) : |A z| ≤ B z :=
    held_framed_cut_abs_action_le_paid_interactions hn hβ H R U J guard sub vacuum z (matched z)
  refine (contour_paid_mass_from_mean Wb Bd W0 mean).trans
    (integral_mono (Wb.mul eb).int (Wb.mul ((BM.const 1).sub ob)).int fun z =>
      mul_le_mul_of_nonneg_left ?_ (W0 z))
  have loss := abs_contourOdds_le (A z)
  exact (Real.exp_le_exp.mpr (neg_le_neg (bound z))).trans (by linarith only [loss])

/-- The retained common mass of a simultaneous cut edit is paid
by its off-tree straddlers. The squared-member bound includes both
native spatial half weights and each temporal face. -/
theorem held_framed_mask_retained_acceptance_loss_le_straddlers
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (H E : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (W : PairedHistory N a n → ℝ) (wb : BM W)
    (w0 : ∀ z, 0 ≤ W z)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (vacuum : (Sum.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractionsOffMatches H E) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,W z*(1-min 1 (Real.exp (-heldFramedMaskAction β H U E z))) ∂μ) ≤
      ∫ z,W z*(∑ i ∈ pinnedCutInteractionsOffMatches H E,
        (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
          let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
          (pinnedOffMatchesChord q.1 q.2 H v)^2)) ∂μ := by
  intro μ
  let _ : IsProbabilityMeasure μ :=
    wilson_stationary_pair_path_probability hβ N
  let A := heldFramedMaskAction β H U E
  let q (z : PairedHistory N a n) :=
    repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  let L := pinnedCutInteractionsOffMatches H E
  let D (v : PinnedLink N a n) (z : PairedHistory N a n) :=
    (pinnedOffMatchesChord (q z).1 (q z).2 H v)^2
  have dB (v) : BM (D v) := framed_off_tree_member_sq_bm H U Um v
  have B (i : PinnedInteraction N a n) : BM (fun z => (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,D v z)) :=
    (BM.const (3*β/2)).mul (bm_finsetSum _ _ (fun v _ => dB v))
  have Ab := held_framed_mask_action_bm hβ H U Um E
  have acc : BM (fun z => min 1 (Real.exp (-A z))) := by
    refine ⟨measurable_const.min Ab.1.neg.exp,1,fun z => ?_⟩
    rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
    exact min_le_left _ _
  have cost (z : PairedHistory N a n) : A z ≤ ∑ i ∈ L,(3*β/2)*(∑ v ∈ pinnedInteractionSupport i,D v z) :=
    (pinned_contour_action_le_off_matches_pairs hβ (q z).1 (q z).2 H E (matched z) vacuum).trans
      (Finset.sum_le_sum (fun i _ => pinned_off_matches_pair_charge_le_squared_members
        hβ hn (q z).1 (q z).2 H i))
  have pt (z : PairedHistory N a n) :
      W z*(1-min 1 (Real.exp (-A z))) ≤ W z*(∑ i ∈ L,(3*β/2)*(∑ v ∈ pinnedInteractionSupport i,D v z)) := by
    let C := ∑ i ∈ L,(3*β/2)*(∑ v ∈ pinnedInteractionSupport i,D v z)
    have c0 : 0 ≤ C := by
      unfold C
      exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h : 1-min 1 (Real.exp (-A z)) ≤ C := by
      have e := le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr c0))
        (Real.exp_le_exp.mpr (neg_le_neg (cost z)))
      linarith only [e,Real.add_one_le_exp (-C)]
    exact mul_le_mul_of_nonneg_left h (w0 z)
  exact integral_mono (wb.mul ((BM.const 1).sub acc)).int
    (wb.mul (bm_finsetSum _ _ (fun i _ => B i))).int pt


/-- Both versions exchange actual recorded links inside the cut.
Tree links are represented by the frame and can be left held. -/
def nativeFreeLayerCut (H B : Finset (PinnedLink N a n)) (k : ℕ) : Finset (PinnedLink N a n) :=
  pinnedContourLayers B k \ H

/-- Editing inside the chart does not create or delete an exterior
straddler. It can change that straddler's native price. -/
theorem pinned_exterior_straddlers_unchanged_by_chart_edit
    (H G R P : Finset (PinnedLink N a n)) (fit : P ⊆ G) :
    pinnedCutInteractionsOffMatches (H ∪ G) (R ∆ P) = pinnedCutInteractionsOffMatches (H ∪ G) R := by
  classical
  have color (i : PinnedInteraction N a n) (v : PinnedLink N a n)
      (hv : v ∈ pinnedUnmatchedSupport (H ∪ G) i) : v ∈ R ∆ P ↔ v ∈ R := by
    have off := (Finset.mem_sdiff.mp hv).2
    have no : v ∉ P := fun e => off (Finset.mem_union_right _ (fit e))
    simp [Finset.mem_symmDiff,no]
  ext i
  constructor
  · intro h
    obtain ⟨_,⟨v,hv,on⟩,w,hw,off⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,(color i v hv).mp on⟩,
      w,hw,fun h => off ((color i w hw).mpr h)⟩
  · intro h
    obtain ⟨_,⟨v,hv,on⟩,w,hw,off⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,(color i v hv).mpr on⟩,
      w,hw,fun h => off ((color i w hw).mp h)⟩

/-- Relative recuts pay each ambient straddler on at most one stage
of the native sweep. Every later layer has already absorbed all the
unmatched slots of that plaquette. -/
theorem native_ambient_relative_straddlers_disjoint
    (H B : Finset (PinnedLink N a n)) (P G : ℕ → Finset (PinnedLink N a n))
    (fit : ∀ k, P k ⊆ G k) (j k : ℕ) (ne : j ≠ k) :
    Disjoint (pinnedCutInteractionsOffMatches (H ∪ G j) (nativeFreeLayerCut H B j ∆ P j))
      (pinnedCutInteractionsOffMatches (H ∪ G k) (nativeFreeLayerCut H B k ∆ P k)) := by
  classical
  rw [pinned_exterior_straddlers_unchanged_by_chart_edit H (G j) (nativeFreeLayerCut H B j) (P j) (fit j),
    pinned_exterior_straddlers_unchanged_by_chart_edit H (G k) (nativeFreeLayerCut H B k) (P k) (fit k)]
  have ordered (i l : ℕ) (early : i < l) :
      Disjoint (pinnedCutInteractionsOffMatches (H ∪ G i) (nativeFreeLayerCut H B i))
        (pinnedCutInteractionsOffMatches (H ∪ G l) (nativeFreeLayerCut H B l)) := by
    apply Finset.disjoint_left.mpr
    intro f h₁ h₂
    obtain ⟨_,⟨v,hv,on⟩,_⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_,_,w,hw,off⟩ := Finset.mem_filter.mp h₂
    have spread : w ∈ pinnedContourLayers B (i+1) := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,(Finset.mem_sdiff.mp hw).1,
        v,(Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp on).1⟩)
    have hH : w ∉ H := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
    exact off (Finset.mem_sdiff.mpr ⟨pinned_contour_layers_mono B early spread,hH⟩)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ordered j k h
  · exact (ordered k j h).symm

private theorem native_free_layer_diff (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) (k : ℕ) (expands : pinnedContourLayers B k ⊆ C k) :
    nativeFreeLayerCut H B k ∆ (C k \ H) = nativeLayerRepair H B C k := by
  ext v
  have here : v ∈ pinnedContourLayers B k → v ∈ C k := fun h => expands h
  simp only [nativeFreeLayerCut,nativeLayerRepair,Finset.mem_symmDiff,Finset.mem_sdiff]
  tauto

/-- The earlier action is frozen exactly under every later native
edit of the full surrounding layer. Matched parent links need
not be changed as part of the physical edit. -/
theorem held_framed_layer_action_fixed_by_later_cut
    {β : ℝ} (H B F : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n)
    {i k : ℕ} (early : i < k) (covers : pinnedContourLayers B k \ H ⊆ F)
    (free : ∀ e : Tile a n, (0,e) ∉ F) (dis : Disjoint F H)
    (z : PairedHistory N a n)
    (matched : ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2) :
    heldFramedMaskAction β H U (nativeFreeLayerCut H B i) (exchangeHeldFramedLinks H U F z) =
      heldFramedMaskAction β H U (nativeFreeLayerCut H B i) z := by
  classical
  let u := U ((joinStationaryShell H).symm z).1
  let q := repaintPairedHistory u⁻¹ z
  let y := exchangeHeldFramedLinks H U F z
  have align : U ((joinStationaryShell H).symm y).1 = u :=
    exchange_held_framed_links_frame H U F z
  have read : repaintPairedHistory u⁻¹ y = (q.1,exchangePinnedHistory F q.2) :=
    exchange_held_framed_links_in_frame H U F dis z
  have safe : Disjoint F (pinnedDisagreement N q.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,e⟩ hE hP
    have atParent : t = 0 := ((Finset.mem_filter.mp hP).2).1
    exact free e (atParent ▸ hE)
  have h (j) (hj : j ∈ pinnedCutInteractions (nativeFreeLayerCut H B i))
      (v) (hv : v ∈ pinnedInteractionSupport j) (off : v ∉ H) : v ∈ F := by
    obtain ⟨_,⟨x,hx,hR⟩,_⟩ := Finset.mem_filter.mp hj
    have covered : v ∈ pinnedContourLayers B (i+1) := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hv,x,hx,(Finset.mem_sdiff.mp hR).1⟩)
    exact covers (Finset.mem_sdiff.mpr ⟨pinned_contour_layers_mono B early covered,off⟩)
  change heldFramedMaskAction β H U (nativeFreeLayerCut H B i) y = _
  unfold heldFramedMaskAction
  rw [align,read]
  exact pinned_contour_action_fixed_by_covered_swap β q.1 q.2 H (nativeFreeLayerCut H B i) F safe matched h

private theorem framed_odds_bm {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E : Finset (PinnedLink N a n)) :
    BM (fun w => |contourOdds (heldFramedMaskAction β H U E w)|) := by
  have m := (held_framed_mask_action_bm hβ H U Um E).1
  refine ⟨(continuous_contourOdds.measurable.comp m).abs,1,fun w => ?_⟩
  rw [abs_abs]
  exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))

/-- A retained lower cut seed, multiplied only by the native
survival odds of the preceding actual cuts. -/
def nativeRepairSurvivor (β : ℝ) (H B : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n)
    (W₀ : PairedHistory N a n → ℝ) (k : ℕ) (w : PairedHistory N a n) : ℝ :=
  W₀ w*∏ i ∈ Finset.range k, |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B i) w)|

private theorem native_repair_survivor_bm {β : ℝ} (hβ : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (k : ℕ) :
    BM (nativeRepairSurvivor β H B U W₀ k) := by
  apply wb.mul
  refine ⟨Finset.measurable_prod _ (fun i _ => (framed_odds_bm hβ H U Um (nativeFreeLayerCut H B i)).1),
    1,fun w => ?_⟩
  rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ =>
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))

private theorem native_repair_survivor_range {β : ℝ}
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (W₀ : PairedHistory N a n → ℝ) (w0 : ∀ w, 0 ≤ W₀ w) (k : ℕ) (z : PairedHistory N a n) :
    0 ≤ nativeRepairSurvivor β H B U W₀ k z ∧ nativeRepairSurvivor β H B U W₀ k z ≤ W₀ z := by
  constructor
  · exact mul_nonneg (w0 z) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  · exact mul_le_of_le_one_right (w0 z) (Finset.prod_le_one
      (fun _ _ => abs_nonneg _) (fun _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))

set_option maxHeartbeats 800000 in
private theorem repair_survivor_fixed {β : ℝ} (H B D : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (W₀ : PairedHistory N a n → ℝ)
    (k : ℕ) (covers : pinnedContourLayers B k \ H ⊆ D) (free : ∀ e : Tile a n, (0,e) ∉ D)
    (dis : Disjoint D H)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
       (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (fixed : ∀ z, W₀ (exchangeHeldFramedLinks H U D z) = W₀ z) (z : PairedHistory N a n) :
    nativeRepairSurvivor β H B U W₀ k (exchangeHeldFramedLinks H U D z) =
      nativeRepairSurvivor β H B U W₀ k z := by
  unfold nativeRepairSurvivor
  rw [fixed]
  apply congrArg (fun r : ℝ => W₀ z * r)
  apply Finset.prod_congr rfl
  intro i hi
  rw [held_framed_layer_action_fixed_by_later_cut (β := β) H B D U (Finset.mem_range.mp hi) covers free dis z (matched z)]


set_option maxHeartbeats 1400000 in
open Classical in
/-- Aggregate all repairs in a native sequence of separating
layers. The odds difference is paid on surviving mass. The old
odds are frozen by the later edits, and every original straddler
in the repair roster is used at most twice. -/
theorem native_layer_total_odds_defect_le
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (low : ∀ k < M, pinnedContourLayers B k ⊆ C k)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1))
    (past : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M)
    (future : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers B M)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (w0 : ∀ z, 0 ≤ W₀ z)
    (fixed : ∀ k < M, ∀ z,
      W₀ (exchangeHeldFramedLinks H U (nativeFreeLayerCut H B k) z) = W₀ z ∧
      W₀ (exchangeHeldFramedLinks H U (C k \ H) z) = W₀ z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let R k := pinnedCutInteractionsOffMatches H (nativeLayerRepair H B C k)
    let Cost (z : PairedHistory N a n) := ∑ i ∈ (Finset.range M).biUnion R,
        (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
          let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
          (pinnedOffMatchesChord q.1 q.2 H v)^2)
    let A := heldFramedMaskAction β H U
    (∑ k ∈ Finset.range M,∫ z,nativeRepairSurvivor β H B U W₀ k z*
       abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
         abs (contourOdds (A (C k \ H) z))) ∂μ) ≤ 8*(∫ z,W₀ z*Cost z ∂μ) := by
  classical
  intro μ R Cost A
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let I := Finset.range M
  let W k := nativeRepairSurvivor β H B U W₀ k
  let q (z : PairedHistory N a n) :=
    repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  let Bterm (z : PairedHistory N a n) (i : PinnedInteraction N a n) :=
    (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,(pinnedOffMatchesChord (q z).1 (q z).2 H v)^2)
  have termB (i : PinnedInteraction N a n) : BM (fun z => Bterm z i) :=
    (BM.const (3*β/2)).mul (bm_finsetSum _ _ (fun v _ => framed_off_tree_member_sq_bm H U Um v))
  have term0 (z) (i) : 0 ≤ Bterm z i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have costB : BM Cost := bm_finsetSum _ _ (fun i _ => termB i)
  have stage (k : ℕ) (hk : k ∈ I) :
      (∫ z,W k z*abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
        abs (contourOdds (A (C k \ H) z))) ∂μ) ≤
        4*(∫ z,W₀ z*∑ i ∈ R k,Bterm z i ∂μ) := by
    have hk' := Finset.mem_range.mp hk
    let E := nativeFreeLayerCut H B k
    let F := C k \ H
    let D := nativeLayerRepair H B C k
    have ef (x : Tile a n) : (0,x) ∉ E := fun h =>
      past x (pinned_contour_layers_mono B hk'.le (Finset.mem_sdiff.mp h).1)
    have ff (x : Tile a n) : (0,x) ∉ F := fun h =>
      past x (pinned_contour_layers_mono B (Nat.succ_le_of_lt hk') (high k hk' (Finset.mem_sdiff.mp h).1))
    have eH : Disjoint E H := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
    have fH : Disjoint F H := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
    have holdE : ∀ z, W k (exchangeHeldFramedLinks H U E z) = W k z :=
      repair_survivor_fixed H B E U W₀ k (subset_refl _) ef eH matched (fun z => (fixed k hk' z).1)
    have holdF : ∀ z, W k (exchangeHeldFramedLinks H U F z) = W k z :=
      repair_survivor_fixed H B F U W₀ k
        (fun v hv => Finset.mem_sdiff.mpr ⟨low k hk' (Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp hv).2⟩)
          ff fH matched (fun z => (fixed k hk' z).2)
    have noVac : (Sum.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractionsOffMatches H D := by
      apply fun h => (pinned_vacuum_off_contour D (Or.inr (fun x hx =>
        future x (pinned_contour_layers_mono B (Nat.succ_le_of_lt hk')
          (high k hk' (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)))))
        (pinned_cut_off_matches_subset _ _ h)
    have wb' := native_repair_survivor_bm hβ H B U Um W₀ wb k
    have w0' (z) := (native_repair_survivor_range H B U W₀ w0 k z (β := β)).1
    have move := held_framed_mask_odds_change_le_retained_loss hβ H U Um E F eH fH ef ff (W k) wb' w0' holdE holdF
    dsimp only at move
    rw [show E ∆ F = D from native_free_layer_diff H B C k (low k hk')] at move
    have paid := held_framed_mask_retained_acceptance_loss_le_straddlers hn hβ H D U Um
      (W k) wb' w0' matched noVac
    have b : BM (fun z => ∑ i ∈ R k,Bterm z i) :=
      bm_finsetSum _ _ (fun i _ => termB i)
    have outside := integral_mono (μ := μ) (wb'.mul b).int (wb.mul b).int (fun z => by
      change W k z*(∑ i ∈ R k,Bterm z i) ≤ W₀ z*(∑ i ∈ R k,Bterm z i)
      exact mul_le_mul_of_nonneg_right (native_repair_survivor_range H B U W₀ w0 k z (β := β)).2
        (Finset.sum_nonneg fun i _ => term0 z i))
    exact move.trans (mul_le_mul_of_nonneg_left (paid.trans outside) (by norm_num))
  have sum := Finset.sum_le_sum stage
  rw [← Finset.mul_sum] at sum
  have ib (k : ℕ) : BM (fun z => W₀ z*∑ i ∈ R k,Bterm z i) :=
    wb.mul (bm_finsetSum _ _ (fun i _ => termB i))
  have alloc : (∑ k ∈ I, ∫ z,W₀ z*∑ i ∈ R k,Bterm z i ∂μ) ≤
      2*(∫ z,W₀ z*Cost z ∂μ) := by
    rw [← integral_finsetSum I (fun k _ => (ib k).int),← integral_const_mul]
    apply integral_mono (μ := μ) ((bm_finsetSum _ _ (fun j _ => ib j)).int)
      ((wb.mul costB).int.const_mul 2)
    intro z
    change (∑ k ∈ I, W₀ z*∑ i ∈ R k,Bterm z i) ≤ 2*(W₀ z*Cost z)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (sum_native_layer_repair_charges_le H B C M high (Bterm z) (term0 z)) (w0 z)).trans_eq (by ring)
  exact sum.trans ((mul_le_mul_of_nonneg_left alloc (by norm_num)).trans_eq (by ring))


open Classical in
/-- An actual edited address is new at exactly one stage of a
nested sweep. Only its adjacent interactions can cost a second
charge at a neighbouring stage. -/
theorem native_layer_repair_addresses_disjoint (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1)) :
    ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint (nativeLayerRepair H B C) := by
  intro i hi j hj ne
  have apart {k l : ℕ} (hk : k < M) (hkl : k < l) :
      Disjoint (nativeLayerRepair H B C k) (nativeLayerRepair H B C l) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have on := high k hk (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
      (pinned_contour_layers_mono B (Nat.succ_le_of_lt hkl) on)
  rcases lt_or_gt_of_ne ne with h|h
  · exact apart (Finset.mem_range.mp hi) h
  · exact (apart (Finset.mem_range.mp hj) h).symm

set_option maxHeartbeats 1300000 in
open Classical in
/-- Charge only the newly edited addresses, in the same frame
throughout. Curvature pays for the untouched partners on a crossing
plaquette. In particular their frame chords may have no thermal
bound. The entire Wilson likelihood and the survivor weight are
retained in the odds comparison. -/
theorem native_layer_total_odds_defect_le_sparse_thermal
    (hn : 2 ≤ n.val) {β ρ Q : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ) (Q0 : 0 ≤ Q)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (low : ∀ k < M, pinnedContourLayers B k ⊆ C k)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1))
    (past : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M)
    (future : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers B M)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (w0 : ∀ z, 0 ≤ W₀ z) (w1 : ∀ z, W₀ z ≤ 1)
    (fixed : ∀ k < M, ∀ z,
      W₀ (exchangeHeldFramedLinks H U (nativeFreeLayerCut H B k) z) = W₀ z ∧
      W₀ (exchangeHeldFramedLinks H U (C k \ H) z) = W₀ z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let D := nativeLayerRepair H B C
    (∀ k < M, ∀ v ∈ D k, β*(∫ z,(framedMaskChord H (D k) U v z)^2 ∂μ) ≤ Q) →
    let A := heldFramedMaskAction β H U
    (∑ k ∈ Finset.range M,∫ z,nativeRepairSurvivor β H B U W₀ k z*
       abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
         abs (contourOdds (A (C k \ H) z))) ∂μ) ≤
      4*(((Finset.range M).biUnion D).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*
        (16*(1+ρ⁻¹)*Q+8*ρ*wilsonVacuumLocalThermalConstant a) := by
  intro μ D thermal A
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let W k := nativeRepairSurvivor β H B U W₀ k
  let K := (pinnedIncidentCapacity a:ℝ)*(16*(1+ρ⁻¹)*Q+8*ρ*wilsonVacuumLocalThermalConstant a)
  have stage (k : ℕ) (hk : k ∈ Finset.range M) :
      (∫ z,W k z*abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
         abs (contourOdds (A (C k \ H) z))) ∂μ) ≤ 4*((D k).card:ℝ)*K := by
    have hk' := Finset.mem_range.mp hk
    let E := nativeFreeLayerCut H B k
    let F := C k \ H
    have ef (x : Tile a n) : (0,x) ∉ E := fun h =>
      past x (pinned_contour_layers_mono B hk'.le (Finset.mem_sdiff.mp h).1)
    have ff (x : Tile a n) : (0,x) ∉ F := fun h =>
      past x (pinned_contour_layers_mono B (Nat.succ_le_of_lt hk')
        (high k hk' (Finset.mem_sdiff.mp h).1))
    have eH : Disjoint E H := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
    have fH : Disjoint F H := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
    have holdE z : W k (exchangeHeldFramedLinks H U E z) = W k z :=
      repair_survivor_fixed H B E U W₀ k (subset_refl _) ef eH matched (fun z => (fixed k hk' z).1) z
    have holdF z : W k (exchangeHeldFramedLinks H U F z) = W k z :=
      repair_survivor_fixed H B F U W₀ k
        (fun v hv => Finset.mem_sdiff.mpr ⟨low k hk' (Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp hv).2⟩)
        ff fH matched (fun z => (fixed k hk' z).2) z
    have buffer (e : Tile a n) : (Fin.last N,e) ∉ D k := fun h =>
      future e (pinned_contour_layers_mono B (Nat.succ_le_of_lt hk')
         (high k hk' (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1))
    have Wb := native_repair_survivor_bm β0 H B U Um W₀ wb k
    have nn z := native_repair_survivor_range H B U W₀ w0 k z (β := β)
    have move := held_framed_mask_odds_change_le_retained_loss β0 H U Um E F
      eH fH ef ff (W k) Wb (fun z => (nn z).1) holdE holdF
    dsimp only at move
    rw [show E ∆ F = D k from native_free_layer_diff H B C k (low k hk')] at move
    have raw := framed_mask_action_le_sparse_thermal hn hβ hρ H (D k) ∅ buffer U Um
      (by simp) Q Q0 (by simpa only [Finset.sdiff_empty] using thermal k hk')
    simp only [Finset.sdiff_empty] at raw
    let loss (z : PairedHistory N a n) := 1-min 1 (Real.exp (-A (D k) z))
    have loss0 z : 0 ≤ loss z := sub_nonneg.mpr (min_le_left _ _)
    have loss1 z : loss z ≤ 1 := sub_le_self _ (le_min zero_le_one (Real.exp_nonneg _))
    have aB := held_framed_mask_action_bm β0 H U Um (D k)
    have lB : BM loss :=
      ⟨measurable_const.sub (measurable_const.min aB.1.neg.exp),1,
        fun z => (abs_of_nonneg (loss0 z)).trans_le (loss1 z)⟩
    have bill : (∫ z,W k z*loss z ∂μ) ≤ ∫ z,|A (D k) z| ∂μ := by
      apply integral_mono (Wb.mul lB).int aB.int.abs
      intro z
      have exp := Real.exp_le_exp.mpr (neg_le_neg (le_abs_self (A (D k) z)))
      have pos := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (A (D k) z)))
      have bound : loss z ≤ |A (D k) z| :=
        (sub_le_sub_left (le_min pos exp) 1).trans (by linarith [Real.add_one_le_exp (-|A (D k) z|)])
      exact (mul_le_of_le_one_left (loss0 z) ((nn z).2.trans (w1 z))).trans bound
    have paid := move.trans (mul_le_mul_of_nonneg_left (bill.trans raw) (by norm_num))
    simpa only [K,mul_assoc] using paid
  have total := Finset.sum_le_sum stage
  have count := Finset.card_biUnion (native_layer_repair_addresses_disjoint H B C M high)
  rw [← Finset.sum_mul,← Finset.mul_sum] at total
  have countR : (∑ i ∈ Finset.range M, ((D i).card:ℝ)) =
      (((Finset.range M).biUnion D).card:ℝ) := by exact_mod_cast count.symm
  rw [countR] at total
  simpa only [K,mul_assoc] using total

private theorem ordered_mass_telescope (s : ℕ → ℝ) (hs : Antitone s)
    {δ : ℝ} (δ0 : 0 ≤ δ) (M : ℕ) (err : ℕ → ℝ)
    (loses : ∀ k < M, δ*s k ≤ s k-s (k+1)+err k) :
    (1+δ*(M:ℝ))*s M ≤ s 0+∑ k ∈ Finset.range M,err k := by
  have bound (k : ℕ) (hk : k ∈ Finset.range M) : δ*s M ≤ s k-s (k+1)+err k :=
    (mul_le_mul_of_nonneg_left (hs (Finset.mem_range.mp hk).le) δ0).trans (loses k (Finset.mem_range.mp hk))
  have telescope (J : ℕ) : (∑ k ∈ Finset.range J,(s k-s (k+1))) = s 0-s J := by
    induction J with
    | zero => simp
    | succ J ih => rw [Finset.sum_range_succ,ih]; ring
  have total := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range,telescope] at total
  linarith only [total]

set_option maxHeartbeats 1300000 in
private theorem native_repaired_layer_survival_le_defect
    {β δ : ℝ} (hβ : 0 ≤ β) (δ0 : 0 ≤ δ)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (w0 : ∀ z, 0 ≤ W₀ z)
    (err : ℕ → ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let W k := nativeRepairSurvivor β H B U W₀ k
    (∀ k < M, δ*(∫ z,W k z ∂μ) ≤
      (∫ z,W k z*(1-abs (contourOdds (A (C k \ H) z))) ∂μ)+err k) →
    (1+δ*(M:ℝ))*(∫ z,W M z ∂μ) ≤
      (∫ z,W₀ z ∂μ)+(∑ k ∈ Finset.range M,err k)+(∑ k ∈ Finset.range M,∫ z,W k z*
        abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
          abs (contourOdds (A (C k \ H) z))) ∂μ) := by
  classical
  intro μ A W pay
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let s k := ∫ z,W k z ∂μ
  let q k (z : PairedHistory N a n) := abs (contourOdds (A (nativeFreeLayerCut H B k) z))
  let p k (z : PairedHistory N a n) := abs (contourOdds (A (C k \ H) z))
  let d k := ∫ z,W k z*abs (q k z-p k z) ∂μ
  have q0 (k) (z) : 0 ≤ q k z := abs_nonneg _
  have q1 (k) (z) : q k z ≤ 1 := (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have wB (k) : BM (W k) := native_repair_survivor_bm hβ H B U Um W₀ wb k
  have ww0 (k) (z) : 0 ≤ W k z := (native_repair_survivor_range H B U W₀ w0 k z (β := β)).1
  have step (k) (z : PairedHistory N a n) : W (k+1) z = W k z*q k z := by
    unfold W nativeRepairSurvivor q A
    rw [Finset.prod_range_succ,mul_assoc]
  have monot : Antitone s := by
    apply antitone_nat_of_succ_le
    intro k
    exact integral_mono (μ := μ) (wB (k+1)).int (wB k).int (fun z =>
      (step k z).le.trans (mul_le_of_le_one_right (ww0 k z) (q1 k z)))
  have bill (k) (hk : k < M) : δ*s k ≤ s k-s (k+1)+(err k+d k) := by
    have ab (G : Finset (PinnedLink N a n)) : BM (fun w => abs (contourOdds (A G w))) :=
      framed_odds_bm hβ H U Um G
    have qb : BM (q k) := ab (nativeFreeLayerCut H B k)
    have pb : BM (p k) := ab (C k \ H)
    have tb : BM (fun z => abs (q k z-p k z)) := by
      have o := qb.sub pb
      obtain ⟨L,hL⟩ := o.2
      exact ⟨o.1.abs,L,by simpa only [abs_abs] using hL⟩
    have b₁ := (wB k).mul ((BM.const 1).sub qb)
    have b₂ := (wB k).mul tb
    have cmp := integral_mono (μ := μ) ((wB k).mul ((BM.const 1).sub pb)).int
      (b₁.int.add b₂.int) (fun z => by
        have h := le_abs_self (q k z-p k z)
        change W k z*(1-p k z) ≤ W k z*(1-q k z)+W k z*abs (q k z-p k z)
        linarith only [mul_le_mul_of_nonneg_left h (ww0 k z)])
    change (∫ z,W k z*(1-p k z) ∂μ) ≤
      (∫ z,W k z*(1-q k z)+W k z*abs (q k z-p k z) ∂μ) at cmp
    rw [integral_add (f := fun z => W k z*(1-q k z)) b₁.int b₂.int] at cmp
    have eq : (∫ z,W k z*(1-q k z) ∂μ) = s k-s (k+1) := by
      have p (z) : W k z*(1-q k z) = W k z-W (k+1) z := by
        rw [step k z,mul_sub,mul_one]
      simp_rw [p]
      exact integral_sub (wB k).int (wB (k+1)).int
    rw [eq] at cmp
    exact (pay k hk).trans (by linarith only [cmp])
  have all := ordered_mass_telescope s monot δ0 M (fun k => err k+d k) bill
  rw [Finset.sum_add_distrib] at all
  have base : s 0 = ∫ z,W₀ z ∂μ := by simp [s,W,nativeRepairSurvivor]
  rw [base] at all
  simpa only [add_assoc] using all

set_option maxHeartbeats 1400000 in
open Classical in
/-- The raw repair ledger pays the original survival sequence.
Only the retained mass at each step is asked to pay at the
reference. The number of physical opportunities comes from
telescoping distinct cut releases. -/
theorem native_repaired_layer_survival_le_paid_budget
    (hn : 2 ≤ n.val) {β δ : ℝ} (hβ : 0 ≤ β) (δ0 : 0 ≤ δ)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (low : ∀ k < M, pinnedContourLayers B k ⊆ C k)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1))
    (past : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M)
    (future : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers B M)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (w0 : ∀ z, 0 ≤ W₀ z)
    (fixed : ∀ k < M, ∀ z,
      W₀ (exchangeHeldFramedLinks H U (nativeFreeLayerCut H B k) z) = W₀ z ∧
      W₀ (exchangeHeldFramedLinks H U (C k \ H) z) = W₀ z)
    (err : ℕ → ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let R k := pinnedCutInteractionsOffMatches H (nativeLayerRepair H B C k)
    let Cost (z : PairedHistory N a n) := ∑ i ∈ (Finset.range M).biUnion R,
        (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
          let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
          (pinnedOffMatchesChord q.1 q.2 H v)^2)
    let A := heldFramedMaskAction β H U
    let W k := nativeRepairSurvivor β H B U W₀ k
    (∀ k < M, δ*(∫ z,W k z ∂μ) ≤
      (∫ z,W k z*(1-abs (contourOdds (A (C k \ H) z))) ∂μ)+err k) →
    (1+δ*(M:ℝ))*(∫ z,W M z ∂μ) ≤
      (∫ z,W₀ z ∂μ)+(∑ k ∈ Finset.range M,err k)+8*(∫ z,W₀ z*Cost z ∂μ) := by
  intro μ R Cost A W pay
  have all := native_repaired_layer_survival_le_defect hβ δ0 H B U Um C M W₀ wb w0 err pay
  have cover := native_layer_total_odds_defect_le hn hβ H B U Um C M low high past future matched W₀ wb w0 fixed
  exact all.trans (add_le_add le_rfl cover)

set_option maxHeartbeats 1500000 in
/-- The reference cuts are paid from their ordinary stationary
action means. At threshold `T` a mark costs only the stationary
tail divided by `T`. The surviving histories may be correlated
with the mark. -/
theorem native_repaired_layer_survival_le_sparse_thermal
    (hn : 2 ≤ n.val) {β ρ Q : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ) (Q0 : 0 ≤ Q)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (low : ∀ k < M, pinnedContourLayers B k ⊆ C k)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1))
    (past : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M)
    (future : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers B M)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    {T : ℝ} (positive : 0 < T) (E : ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let D := nativeLayerRepair H B C
    let A := heldFramedMaskAction β H U
    (∀ k < M, ∀ v ∈ D k, β*(∫ z,(framedMaskChord H (D k) U v z)^2 ∂μ) ≤ Q) →
    (∑ k ∈ Finset.range M, ∫ z,|A (C k \ H) z| ∂μ) ≤ (M:ℝ)*E →
    (1+Real.exp (-T)*(M:ℝ))*(∫ z,nativeRepairSurvivor β H B U (fun _ => 1) M z ∂μ) ≤
      1+(Real.exp (-T)/T)*((M:ℝ)*E) +
      4*(((Finset.range M).biUnion D).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*
        (16*(1+ρ⁻¹)*Q+8*ρ*wilsonVacuumLocalThermalConstant a) := by
  classical
  intro μ D A thermal reference
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let W := nativeRepairSurvivor β H B U (fun _ => 1)
  let δ := Real.exp (-T)
  have δ0 : 0 ≤ δ := (Real.exp_pos _).le
  let err (k : ℕ) := (δ/T)*(∫ z,|A (C k \ H) z| ∂μ)
  have pay (k : ℕ) (_ : k < M) :
      δ*(∫ z,W k z ∂μ) ≤ (∫ z,W k z*(1-abs (contourOdds (A (C k \ H) z))) ∂μ)+err k := by
    let u (z : PairedHistory N a n) := A (C k \ H) z
    let p (z : PairedHistory N a n) := |contourOdds (u z)|
    have wb : BM (W k) := native_repair_survivor_bm β0 H B U Um (fun _ => 1) (BM.const 1) k
    have pb : BM p := framed_odds_bm β0 H U Um (C k \ H)
    have ub : BM u := held_framed_mask_action_bm β0 H U Um (C k \ H)
    have w (z) : 0 ≤ W k z ∧ W k z ≤ 1 :=
      native_repair_survivor_range H B U (fun _ => 1) (fun _ => zero_le_one) k z (β := β)
    have point (z) : δ*W k z ≤ W k z*(1-p z)+(δ/T)*|u z| := by
      have odds := abs_contourOdds_le (u z)
      have loss : Real.exp (-|u z|) ≤ 1-p z := by linarith only [odds]
      by_cases h : |u z| ≤ T
      · have l : δ ≤ 1-p z := (Real.exp_le_exp.mpr (neg_le_neg h)).trans loss
        calc
          δ*W k z = W k z*δ := mul_comm _ _
          _ ≤ W k z*(1-p z) := mul_le_mul_of_nonneg_left l (w z).1
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · have bill : δ ≤ (δ/T)*|u z| := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ positive).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) δ0)
        have total : δ*W k z ≤ (δ/T)*|u z| :=
          (mul_le_of_le_one_right δ0 (w z).2).trans bill
        exact total.trans (le_add_of_nonneg_left (mul_nonneg (w z).1 ((Real.exp_pos _).le.trans loss)))
    have paid := integral_mono (μ := μ) (wb.int.const_mul δ)
      (((wb.mul ((BM.const 1).sub pb)).int).add (ub.int.abs.const_mul (δ/T))) point
    change (∫ z,δ*W k z ∂μ) ≤ ∫ z,W k z*(1-p z)+(δ/T)*|u z| ∂μ at paid
    rw [integral_const_mul,integral_add ((wb.mul ((BM.const 1).sub pb)).int)
      (ub.int.abs.const_mul (δ/T)),integral_const_mul] at paid
    exact paid
  have main := native_repaired_layer_survival_le_defect β0 δ0 H B U Um C M
    (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) err pay
  have repairs := native_layer_total_odds_defect_le_sparse_thermal hn hβ hρ Q0 H B U Um C M
    low high past future matched (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ _ => ⟨rfl,rfl⟩) thermal
  have errors : (∑ k ∈ Finset.range M, err k) ≤ (δ/T)*((M:ℝ)*E) := by
    unfold err
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left reference (div_nonneg δ0 positive.le)
  change (1+δ*(M:ℝ))*(∫ z,W M z ∂μ) ≤ _ at main
  simp only [integral_const,probReal_univ,one_smul] at main
  exact main.trans (add_le_add (add_le_add le_rfl errors) repairs)

/-- Accumulated reference payment on a single physical history.
Every summand comes from an undivided native action. -/
def nativeReferencePayment (β : ℝ) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (C : ℕ → Finset (PinnedLink N a n))
    (M : ℕ) (z : PairedHistory N a n) : ℝ :=
  ∑ k ∈ Finset.range M, (1-|contourOdds (heldFramedMaskAction β H U (C k \ H) z)|)

set_option maxHeartbeats 1200000 in
/-- Count the reference payment on the original histories that
survive. This does not assume a stationary action moment or any
independence between the successive cuts. -/
theorem native_repaired_layer_reference_tally
    {β : ℝ} (hβ : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (w0 : ∀ z, 0 ≤ W₀ z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let W k := nativeRepairSurvivor β H B U W₀ k
    (∫ z,W M z*(1+nativeReferencePayment β H U C M z) ∂μ) ≤
      (∫ z,W₀ z ∂μ) +
      ∑ k ∈ Finset.range M, ∫ z,W k z*
        abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
          abs (contourOdds (A (C k \ H) z))) ∂μ := by
  classical
  intro μ A W
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let q k (z : PairedHistory N a n) := abs (contourOdds (A (nativeFreeLayerCut H B k) z))
  let p k (z : PairedHistory N a n) := abs (contourOdds (A (C k \ H) z))
  let E k (z : PairedHistory N a n) := W k z*|q k z-p k z|
  let I := Finset.range M
  have wB (k) := native_repair_survivor_bm hβ H B U Um W₀ wb k
  have wr (k) (z) := native_repair_survivor_range H B U W₀ w0 k z (β := β)
  have qb (k) : BM (q k) := framed_odds_bm hβ H U Um (nativeFreeLayerCut H B k)
  have pb (k) : BM (p k) := framed_odds_bm hβ H U Um (C k \ H)
  have eB (k) : BM (E k) := by
    have cut := (qb k).sub (pb k)
    obtain ⟨K,cap⟩ := cut.2
    exact (wB k).mul ⟨cut.1.abs,K,fun z => by simpa only [abs_abs] using cap z⟩
  have payB : BM (nativeReferencePayment β H U C M) :=
    bm_finsetSum I _ (fun k _ => (BM.const 1).sub (pb k))
  have wk (k) (z) : W (k+1) z = W k z*q k z := by
    unfold W nativeRepairSurvivor q A
    rw [Finset.prod_range_succ,mul_assoc]
  have mono (z) : Antitone (fun k => W k z) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [wk]
    exact mul_le_of_le_one_right (wr k z).1
      ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have bl (z) : W M z*(1+nativeReferencePayment β H U C M z) ≤ W₀ z+∑ k ∈ I,E k z := by
    have point (k) (hk : k ∈ I) :
        W M z*(1-p k z) ≤ (W k z-W (k+1) z)+E k z := by
      have p1 : p k z ≤ 1 :=
        (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
      have a := mul_le_mul_of_nonneg_right (mono z (Finset.mem_range.mp hk).le) (sub_nonneg.mpr p1)
      have b := mul_le_mul_of_nonneg_left (le_abs_self (q k z-p k z)) (wr k z).1
      rw [wk]
      change W M z*(1-p k z) ≤ W k z-W k z*q k z+W k z*|q k z-p k z|
      linarith only [a,b]
    have sum := Finset.sum_le_sum point
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at sum
    have telescope : (∑ k ∈ I, (W k z-W (k+1) z)) = W₀ z-W M z := by
      unfold I
      have e : (∑ k ∈ Finset.range M, (W (k+1) z-W k z)) = W M z-W 0 z :=
        Finset.sum_range_sub (fun i => W i z) M
      have base : W 0 z = W₀ z := by simp [W,nativeRepairSurvivor]
      calc
        _ = -(∑ k ∈ Finset.range M, (W (k+1) z-W k z)) := by simp [neg_sub]
        _ = _ := by rw [e,base,neg_sub]
    rw [telescope] at sum
    change W M z*(∑ k ∈ I, (1-p k z)) ≤ W₀ z-W M z+∑ k ∈ I,E k z at sum
    change W M z*(1+∑ k ∈ I, (1-p k z)) ≤ _
    linarith only [sum]
  have pB : BM (fun z => 1+nativeReferencePayment β H U C M z) := by
    obtain ⟨L,cap⟩ := payB.2
    exact ⟨measurable_const.add payB.1,|1|+L,fun z => (abs_add_le _ _).trans (add_le_add_right (cap z) _)⟩
  have pay := integral_mono (μ := μ) ((wB M).mul pB).int
    (wb.int.add (bm_finsetSum I E (fun k _ => eB k)).int) bl
  change _ ≤ ∫ z,W₀ z+∑ k ∈ I,E k z ∂μ at pay
  rw [integral_add wb.int (integrable_finsetSum I (fun k _ => (eB k).int)),
    integral_finsetSum I (fun k _ => (eB k).int)] at pay
  exact pay

set_option maxHeartbeats 1100000 in
/-- A threshold for the total reference payment separates the
stationary low-payment tail from the remaining repaired survival.
Only the measurable frequency of genuine payments enters here. -/
theorem native_repaired_layer_survival_le_payment_tail
    {β : ℝ} (hβ : 0 ≤ β) {T : ℝ} (T0 : 0 ≤ T)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (W₀ : PairedHistory N a n → ℝ) (wb : BM W₀) (w0 : ∀ z, 0 ≤ W₀ z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let W k := nativeRepairSurvivor β H B U W₀ k
    let bad := {z | nativeReferencePayment β H U C M z < T}
    (1+T)*(∫ z,W M z ∂μ) ≤ (∫ z,W₀ z ∂μ) +
      (∑ k ∈ Finset.range M, ∫ z,W k z*
        abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
          abs (contourOdds (A (C k \ H) z))) ∂μ) +
      T*∫ z in bad,W₀ z ∂μ := by
  classical
  intro μ A W bad
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let P := nativeReferencePayment β H U C M
  have pb : BM P := bm_finsetSum (Finset.range M) _ (fun k _ =>
    (BM.const 1).sub (framed_odds_bm hβ H U Um (C k \ H)))
  have mask : MeasurableSet bad := measurableSet_lt pb.1 measurable_const
  have indB : BM (bad.indicator W₀) := by
    obtain ⟨L,hL⟩ := wb.2
    refine ⟨wb.1.indicator mask,max L 0,?_⟩
    intro z
    by_cases h : z ∈ bad
    · rw [Set.indicator_of_mem h]
      exact (hL z).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem h,abs_zero]
      exact le_max_right _ _
  have point (z : PairedHistory N a n) :
      (1+T)*W M z ≤ W M z*(1+P z)+T*(bad.indicator W₀ z) := by
    have wr := native_repair_survivor_range H B U W₀ w0 M z (β := β)
    by_cases h : z ∈ bad
    · rw [Set.indicator_of_mem h]
      have P0 : 0 ≤ P z := Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr
        ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
      nlinarith only [mul_nonneg wr.1 P0,mul_le_mul_of_nonneg_left wr.2 T0]
    · rw [Set.indicator_of_notMem h,mul_zero,add_zero,mul_comm (1+T)]
      have above : T ≤ P z := le_of_not_gt h
      exact mul_le_mul_of_nonneg_left (add_le_add_right above 1) wr.1
  have wB := native_repair_survivor_bm hβ H B U Um W₀ wb M
  have plusB : BM (fun z => 1+P z) := by
    obtain ⟨L,cap⟩ := pb.2
    exact ⟨measurable_const.add pb.1,|1|+L,fun z => (abs_add_le _ _).trans (add_le_add_right (cap z) _)⟩
  have right := wB.mul plusB
  have h := integral_mono (μ := μ) (wB.int.const_mul (1+T)) (right.int.add (indB.int.const_mul T)) point
  change (∫ z,(1+T)*W M z ∂μ) ≤ ∫ z,W M z*(1+P z)+T*(bad.indicator W₀ z) ∂μ at h
  rw [integral_const_mul,integral_add right.int (indB.int.const_mul T),integral_const_mul,
    integral_indicator mask] at h
  exact h.trans (add_le_add (native_repaired_layer_reference_tally hβ H B U Um C M W₀ wb w0) le_rfl)

private theorem layer_recorded_core_member
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (nf : Side) (Nf : ℕ) (s : Fin (N+1)) (S : Finset (Tile a n))
    (e : Tile a n) (he : e ∈ S) (l : Edge (Site nf))
    (hl : l ∈ returnReadLinks (refinedWilsonCoreRoute sigma m t b nf (s,e)).1
      (refinedWilsonCoreRoute sigma m t b nf (s,e)).2)
    (space : l.2 ≠ a) (time : (l.1 a).val < Nf+1) :
    wilsonFineHistoryAddress l space time ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf s S := by
  refine Finset.mem_biUnion.mpr ⟨e,he,?_⟩
  unfold wilsonFineRouteSupport
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,space,time,rfl⟩

private theorem refined_wilson_readout_odd_on_native_forest_cut
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (E : Finset (PinnedLink Nf a nf)) (free : Disjoint E K.frameSupport)
    (padded : ∀ e : Tile a nf, (0,e) ∉ E)
    (padEnd : ∀ e : Tile a nf, (0,e) ∉ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D)
    (keep : Disjoint E (refinedWilsonSliceCoreSupport sigma m t b nf Nf s S))
    (flip : refinedWilsonSliceCoreSupport sigma m t b nf Nf u D \ K.frameSupport ⊆ E)
    (w : PairedHistory Nf a nf) :
    let Q := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
    Q (exchangeHeldFramedLinks K.frameSupport K.onFrameSupport.frame E w) = -Q w := by
  classical
  intro Q
  let H := K.frameSupport
  let U := K.onFrameSupport.frame
  let B := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
  let all := E ∪ (B ∩ H)
  let frame := U ((joinStationaryShell H).symm w).1
  let y := exchangeHeldFramedLinks H U E w
  have sourceShape : y = (w.1,exchangeParentFramedHistory frame E w.2) := by
    simpa only [Finset.union_empty] using
      (K.exchange_gives_full_color E ∅ free (Finset.empty_subset _) w)
  have targetShape : y = (w.1,exchangeParentFramedHistory frame all w.2) :=
    K.exchange_gives_full_color E (B ∩ H) free Finset.inter_subset_right w
  have parent (e : Tile a nf) : (0,e) ∉ all := by
    intro he
    rcases Finset.mem_union.mp he with h|h
    · exact padded e h
    · exact padEnd e (Finset.mem_inter.mp h).1
  have src (e : Tile a n) (he : e ∈ S) :
      let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor (Finset.univ \ E) core.1 core.2 true := by
    intro core l hl space
    let time := recordSrc e he l hl
    let v := wilsonFineHistoryAddress l space time
    have hv := layer_recorded_core_member sigma m t b nf Nf s S e he l hl space time
    have stays : v ∈ Finset.univ \ E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp keep h hv⟩
    exact ⟨time,⟨fun _ => rfl,fun _ => stays⟩⟩
  have tgt (e : Tile a n) (he : e ∈ D) :
      let core := refinedWilsonCoreRoute sigma m t b nf (u,e)
      WilsonFineRouteColor (Finset.univ \ all) core.1 core.2 false := by
    intro core l hl space
    let time := recordEnd e he l hl
    let v := wilsonFineHistoryAddress l space time
    have terminal := layer_recorded_core_member sigma m t b nf Nf u D e he l hl space time
    have moves : v ∈ all := by
      by_cases h : v ∈ H
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨terminal,h⟩)
      · exact Finset.mem_union_left _ (flip (Finset.mem_sdiff.mpr ⟨terminal,h⟩))
    exact ⟨time,⟨fun h => ((Finset.mem_sdiff.mp h).2 moves).elim,fun h => Bool.noConfusion h⟩⟩
  have first := refined_core_slice_read_under_parent_frame sigma m t b direction hn w.1 w.2
    E padded frame s S true srcChart src f fLocal fInv
  have second := refined_core_slice_read_under_parent_frame sigma m t b direction hn w.1 w.2
    all parent frame u D false endChart tgt g gLocal gInv
  simp only [if_true,← sourceShape] at first
  simp only [Bool.false_eq_true,if_false,← targetShape] at second
  change Q y = -Q w
  dsimp only [Q,refinedWilsonPairReadout]
  have f₁ := congrArg (fun q : ℝ × ℝ => q.1) first
  have f₂ := congrArg (fun q : ℝ × ℝ => q.2) first
  have g₁ := congrArg (fun q : ℝ × ℝ => q.1) second
  have g₂ := congrArg (fun q : ℝ × ℝ => q.2) second
  dsimp only at f₁ f₂ g₁ g₂
  rw [f₁,f₂,g₁,g₂]
  ring


private theorem refined_wilson_slice_core_in_native_rail_addresses
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (nf : Side) (Nf : ℕ) (s : Fin (N+1)) (S : Finset (Tile a n))
    (V : Finset (PinnedLink N a n)) (covered : ∀ e ∈ S, (s,e) ∈ V) :
    refinedWilsonSliceCoreSupport sigma m t b nf Nf s S ⊆
      nativeRailAddresses a nf Nf t (pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b V)) := by
  intro w hw
  obtain ⟨e,he,read⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨l,hl,sp,dt,rfl⟩ := (Finset.mem_filter.mp read).2
  obtain ⟨k,_,chart,eq⟩ := refined_wilson_core_read_cover sigma m t b nf V (s,e)
    (covered e he) l hl
  apply Finset.mem_biUnion.mpr
  refine ⟨k,chart,?_⟩
  subst l
  simpa only [dif_pos sp,dif_pos dt] using
    (Finset.mem_singleton_self (wilsonFineHistoryAddress _ sp dt))

set_option maxHeartbeats 1100000 in
/-- Complete chart matching supplies one actual exchange of the
whole terminal readout. Its undivided action is paid by the
unmatched chart addresses in the common rail frame. -/
theorem pisot_refined_wilson_pair_cut_sparse_action
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (direction : Flat a) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    ∀ ε : ℝ, 0 < ε → ∃ depth : ℕ, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), 2 ≤ nf.val → limit ≤ Nf → Nf < nf.val →
        let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
        let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
        ∃ (B : Finset (PinnedLink Nf a nf)) (F : HeldShellForest B),
          let R := Target \ F.frameSupport
          (∀ {β : ℝ}, 1 ≤ β →
            (∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame R z|
              ∂wilsonStationaryPairPathLaw β Nf) ≤ ε*lambda^m) ∧
          ((∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
            ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1) →
          (∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
            ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1) →
          Disjoint (Source \ F.frameSupport) R →
          ∀ z, let Q := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
            Q (exchangeHeldFramedLinks F.frameSupport F.onFrameSupport.frame R z) = -Q z) := by
  classical
  let V := S.image (fun e => (s,e)) ∪ D.image (fun e => (u,e))
  intro ε ε0
  obtain ⟨depth,placed⟩ := pisot_refined_chart_sparse_undivided_action sigma pisot irr lengths a
    (wilsonRefinedChartEdges b V) ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,native⟩ := placed m hm
  refine ⟨t,limit,fun nf Nf hfine large inside => ?_⟩
  intro Source Target
  obtain ⟨B,F,pad,price⟩ := native nf Nf hfine large inside
  let R := Target \ F.frameSupport
  have inChart := refined_wilson_slice_core_in_native_rail_addresses sigma m t b nf Nf u D V
    (fun e he => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))
  have free : Disjoint R F.frameSupport :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  refine ⟨B,F,?_⟩
  change (∀ {β : ℝ}, 1 ≤ β → _) ∧ _
  refine ⟨fun {β} hb => price R (Finset.sdiff_subset.trans inChart) free (β := β) hb,?_⟩
  intro readsSrc readsEnd sep z
  have padEnd (e : Tile a nf) : (0,e) ∉ Target := fun h => Nat.lt_irrefl _ (pad _ (inChart h)).1
  exact refined_wilson_readout_odd_on_native_forest_cut sigma m t b direction nf Nf hn
    s u S D srcChart endChart readsSrc readsEnd f g fLocal gLocal fInv gInv
    F R free (fun e h => padEnd e (Finset.mem_sdiff.mp h).1) padEnd
    (Finset.disjoint_left.mpr fun _ h g => Finset.disjoint_left.mp sep
      (Finset.mem_sdiff.mpr ⟨g,(Finset.mem_sdiff.mp h).2⟩) h)
    (Finset.Subset.refl _) z

set_option maxHeartbeats 1600000 in
/-- Native cuts may be found independently. Ordering them preserves
each charged plaquette once and freezes the earlier actions. The
whole ordered exchange is then bounded by the one undivided charge
on the union of the original paid interactions. -/
theorem held_framed_ordered_cut_decay_of_paid_roster
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    {M : ℕ} (M0 : 0 < M) (R : Fin M → Finset (PinnedLink N a n))
    (J : Finset (PinnedInteraction N a n))
    (apart : ∀ j k, j ≠ k → Disjoint (pinnedCutInteractionsOffMatches H (R j))
      (pinnedCutInteractionsOffMatches H (R k)))
    (paid : ∀ j, pinnedCutInteractionsOffMatches H (R j) ⊆ J)
    (vacuum : (Sum.inl () : PinnedInteraction N a n) ∉ J)
    (free : ∀ j, Disjoint (R j) H) (guard : ∀ j e, ((0,e) : PinnedLink N a n) ∉ R j)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (F : PairedHistory N a n → ℝ) (Fb : BM F) {K : ℝ} (cap : ∀ z, |F z| ≤ K)
    (odd : ∀ j z, F (exchangeHeldFramedLinks H U (orderedPinnedCut R j) z) = -F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let B (z : PairedHistory N a n) := ∑ i ∈ J, (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
      let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedOffMatchesChord q.1 q.2 H v)^2)
    |∫ z,F z ∂μ| ≤ K*(∫ z,Real.exp (-((M:ℝ)*Real.exp (-(B z/M)))) ∂μ) := by
  classical
  intro μ B
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let Q := orderedPinnedCut R
  let D j := pinnedCutInteractionsOffMatches H (Q j)
  have hsort := ordered_pinned_cut_reassigns_straddlers H R apart
  have sub (j) : D j ⊆ J := fun i hh => by
    obtain ⟨k,hk⟩ := hsort.1 j i hh
    exact paid k hk
  have apartQ (j k : Fin M) (ne : j ≠ k) : Disjoint (D j) (D k) := by
    apply Finset.disjoint_left.mpr
    intro i hj hk
    obtain ⟨l,hl⟩ := hsort.1 j i hj
    obtain ⟨u,_,unique,_⟩ := hsort.2 l i hl
    exact ne ((unique j hj).trans (unique k hk).symm)
  let fixed := H ∪ Finset.univ.image (fun e : Tile a n => ((0 : Fin (N+1)),e))
  have fixedValid (j) : Disjoint (R j) fixed := by
    refine Finset.disjoint_union_right.mpr ⟨free j,Finset.disjoint_left.mpr ?_⟩
    intro v hv hp
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
    exact guard j e hv
  have fixedQ (j) : Disjoint (Q j) fixed :=
    (ordered_pinned_cut_keeps_prescribed_reads R ∅ fixed (fun _ => Finset.empty_subset _) fixedValid j).2
  have freeQ (j) : Disjoint (Q j) H := (Finset.disjoint_union_right.mp (fixedQ j)).1
  have guardQ (j e) : ((0,e) : PinnedLink N a n) ∉ Q j := fun h =>
    Finset.disjoint_left.mp (fixedQ j) h
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))
  let Qn (k : ℕ) := if h : k < M then Q ⟨k,h⟩ else ∅
  let A k := heldFramedMaskAction β H U (Qn k)
  let T k := exchangeHeldFramedLinks H U (Qn k)
  have earlier (i k : ℕ) (hik : i < k) (hk : k < M) (z : PairedHistory N a n) :
      A i (T k z) = A i z := by
    have hi := hik.trans hk
    let I : Fin M := ⟨i,hi⟩
    let L : Fin M := ⟨k,hk⟩
    let u := U ((joinStationaryShell H).symm z).1
    let p := repaintPairedHistory u⁻¹ z
    let y := exchangeHeldFramedLinks H U (Q L) z
    have shape : repaintPairedHistory u⁻¹ y = (p.1,exchangePinnedHistory (Q L) p.2) :=
      exchange_held_framed_links_in_frame H U (Q L) (freeQ L) z
    have safe : Disjoint (Q L) (pinnedDisagreement N p.1) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨t,e⟩ mv hd
      have atParent : t = 0 := ((Finset.mem_filter.mp hd).2).1
      exact guardQ L e (atParent ▸ mv)
    have covered (j) (hj : j ∈ D I) : pinnedUnmatchedSupport H j ⊆ Q L := by
      obtain ⟨_,⟨x,hx,hxI⟩,_⟩ := Finset.mem_filter.mp hj
      intro v hv
      by_contra off
      have hxL : x ∈ Q L := ordered_pinned_cut_monotone R hik.le hxI
      have hit : j ∈ D L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,hxL⟩,⟨v,hv,off⟩⟩
      exact Finset.disjoint_left.mp (apartQ I L (fun h => hik.ne (congrArg Fin.val h))) hj hit
    simp only [A,T,Qn,dif_pos hi,dif_pos hk,heldFramedMaskAction]
    change pinnedContourLogAction β
      (repaintPairedHistory (U ((joinStationaryShell H).symm y).1)⁻¹ y).1
      (repaintPairedHistory (U ((joinStationaryShell H).symm y).1)⁻¹ y).2 (Q I) = _
    rw [show U ((joinStationaryShell H).symm y).1 = u from exchange_held_framed_links_frame H U (Q L) z,shape]
    exact pinned_contour_action_fixed_by_off_matches_cover β p.1 p.2 H (Q I) (Q L) safe
      (matched z) covered
  have actual (k) (hk : k < M) : Qn k = Q ⟨k,hk⟩ := dif_pos hk
  have loss := wilson_stationary_ordered_odd_read_survival hβ M A T
    (fun k _ => (held_framed_mask_action_bm hβ H U Um (Qn k)).1)
    (fun k _ => exchange_held_framed_links_preserving hβ H U Um (Qn k))
    (fun k hk => exchange_held_framed_links_involutive H U (Qn k) (by rw [actual k hk]; exact freeQ _))
    (fun k hk z => held_framed_mask_density hβ H U (Qn k)
      (by rw [actual k hk]; exact freeQ _) (by rw [actual k hk]; exact guardQ _) z)
    earlier F Fb (fun k hk z => by simp only [T,actual k hk]; exact odd ⟨k,hk⟩ z) cap
  have bound (z : PairedHistory N a n) :
      (∏ k ∈ Finset.range M, |contourOdds (A k z)|) ≤ Real.exp (-((M:ℝ)*Real.exp (-(B z/M)))) := by
    let p := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    let cost (j : PinnedInteraction N a n) :=
      (3*β/2)*(∑ v ∈ pinnedInteractionSupport j,(pinnedOffMatchesChord p.1 p.2 H v)^2)
    let C (k : Fin M) := ∑ j ∈ D k, cost j
    have price (k : Fin M) (_ : k ∈ (Finset.univ : Finset (Fin M))) :
        |heldFramedMaskAction β H U (Q k) z| ≤ C k :=
      held_framed_cut_abs_action_le_paid_interactions hn hβ H (Q k) U (D k)
        (guardQ k) (Finset.Subset.refl _) (fun h => vacuum (sub k h)) z (matched z)
    have pairs : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint D := by
      intro j _ k _ h
      exact apartQ j k h
    have bill : (∑ k : Fin M, C k) ≤ B z := by
      change (∑ k : Fin M, ∑ j ∈ D k, cost j) ≤ ∑ j ∈ J,cost j
      rw [← Finset.sum_biUnion pairs]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => by
          obtain ⟨k,_,h⟩ := Finset.mem_biUnion.mp hj
          exact sub k h)
        (fun i _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have nonempty : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0,M0⟩,Finset.mem_univ _⟩
    have e := abs_contourOdds_product_le Finset.univ nonempty
      (fun k => heldFramedMaskAction β H U (Q k) z) C price
    rw [Finset.abs_prod,Finset.card_univ,Fintype.card_fin] at e
    have comparer := div_le_div_of_nonneg_right bill (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    have compareExp := Real.exp_le_exp.mpr (neg_le_neg comparer)
    have compareBoth :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left compareExp (Nat.cast_nonneg M)))
    rw [← Fin.prod_univ_eq_prod_range (fun k => |contourOdds (A k z)|) M]
    simpa only [A,Qn,dif_pos (Fin.isLt _)] using e.trans compareBoth
  have leftB : BM (fun z : PairedHistory N a n => ∏ k ∈ Finset.range M, |contourOdds (A k z)|) := by
    refine ⟨Finset.measurable_prod _ (fun k _ => (framed_odds_bm hβ H U Um (Qn k)).1),1,?_⟩
    intro z
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ =>
      (abs_abs _).trans_le ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
  have Bb : BM B := bm_finsetSum J _ (fun i _ => (BM.const (3*β/2)).mul
    (bm_finsetSum (pinnedInteractionSupport i) _ (fun v _ => framed_off_tree_member_sq_bm H U Um v)))
  have rightB : BM (fun z => Real.exp (-((M:ℝ)*Real.exp (-(B z/M))))) :=
    ⟨(measurable_const.mul (Bb.1.div_const (M:ℝ)).neg.exp).neg.exp,1,
      fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))⟩
  exact loss.trans (mul_le_mul_of_nonneg_left (integral_mono leftB.int rightB.int bound)
    ((abs_nonneg (F (Classical.arbitrary _))).trans (cap _)))

set_option maxHeartbeats 1400000 in
/-- A lower bound on the paid distance between the actual refined
supports supplies the ordered full-readout exchanges. The final
bound uses the charge of one native plaquette roster. -/
theorem refined_wilson_covariance_le_of_paid_distance
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hfine : 2 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (M0 : 0 < M)
    (J : Finset (PinnedInteraction Nf a nf))
    (vacuum : (Sum.inl () : PinnedInteraction Nf a nf) ∉ J) :
    let H := K.frameSupport
    let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let Fixed := Source ∪ (H ∪ Finset.univ.image (fun e : Tile a nf => ((0 : Fin (Nf+1)),e)))
    (∀ e : Tile a nf, (0,e) ∉ Target) → Disjoint Source Target →
    (∀ d < M, ∀ v ∈ Fixed, ¬ PinnedPaidReach H (Target \ H) J d v) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let B (z : PairedHistory Nf a nf) := ∑ i ∈ J,
      (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
        let q := K.frameHistories z
        (pinnedOffMatchesChord q.1 q.2 H v)^2)
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2 * (∫ z,Real.exp (-((M:ℝ)*Real.exp (-(B z/M)))) ∂μ) := by
  classical
  intro H Target Source Fixed padTarget sep misses μ B
  let U := K.onFrameSupport.frame
  have Um : Measurable U := K.onFrameSupport.continuous_frame.measurable
  obtain ⟨R,_,masks,apart⟩ := pinned_paid_reach_builds_separators H (Target \ H) Fixed J M misses
  have cover (j) := (masks j).1
  have fixed (j) := (masks j).2.1
  have charge (j) := (masks j).2.2
  have free (j) : Disjoint (R j) H := ((Finset.disjoint_union_right.mp
    (Finset.disjoint_union_right.mp (fixed j)).2).1)
  have guard (j e) : (0,e) ∉ R j := fun hm => Finset.disjoint_left.mp (fixed j) hm
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)))
  have matched (z : PairedHistory Nf a nf) (v) (hv : v ∈ H) :=
    K.frameSupport_agrees z v hv
  let F := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have Fb : BM F := refined_wilson_pair_readout_bm sigma m t b s u f g fb gb
  have cap (z : PairedHistory Nf a nf) : |F z| ≤ Df*Dg := by
    dsimp only [F,refinedWilsonPairReadout]
    rw [abs_mul]
    exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
  have odd (j : Fin M) (z : PairedHistory Nf a nf) :
      F (exchangeHeldFramedLinks H U (orderedPinnedCut R j) z) = -F z := by
    obtain ⟨inside,outside⟩ := ordered_pinned_cut_keeps_prescribed_reads R (Target \ H)
      Fixed cover fixed j
    apply refined_wilson_readout_odd_on_native_forest_cut sigma m t b direction nf Nf hn
      s u S D srcChart endChart recordSrc recordEnd f g fLocal gLocal fInv gInv K
      (orderedPinnedCut R j) ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp outside).2).1)
    · intro e hm
      exact Finset.disjoint_left.mp outside hm
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)))
    · exact padTarget
    · exact (Finset.disjoint_union_right.mp outside).1
    · exact inside
  have h := held_framed_ordered_cut_decay_of_paid_roster hfine hβ H U Um M0 R J
    apart charge vacuum free guard matched F Fb cap odd
  have identity := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ z,F z ∂μ) = _ at identity
  change |∫ z,F z ∂μ| ≤ (Df*Dg)*(∫ z,Real.exp (-((M:ℝ)*Real.exp (-(B z/M)))) ∂μ) at h
  rw [identity,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at h
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- Chronological coverage of the actual placed Pisot chart gives a
complete Wilson exchange roster by taking the temporal window.
The charge on that roster remains the original full-coupling
Wilson charge. -/
theorem refined_wilson_covariance_le_of_actual_time_window
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hfine : 2 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (M0 : 0 < M) :
    let H := K.frameSupport
    let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let lo := Source.sup (fun v => v.1.val)
    (∀ v ∈ Target, M ≤ v.1.val) →
    (∀ x ∈ Source, ∀ y ∈ Target, x.1.val+M ≤ y.1.val) →
    let J := pinnedUnmatchedTimeWindow H lo M
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let B (z : PairedHistory Nf a nf) := ∑ i ∈ J,
      (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
        let q := K.frameHistories z
        (pinnedOffMatchesChord q.1 q.2 H v)^2)
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2 * (∫ z,Real.exp (-((M:ℝ)*Real.exp (-(B z/M)))) ∂μ) := by
  classical
  intro H Target Source lo padded separated J μ B
  have early (v) (hv : v ∈ Source) : v.1.val ≤ lo := Finset.le_sup (f := fun v => v.1.val) hv
  have late (v) (hv : v ∈ Target) : lo+M ≤ v.1.val := by
    have cap : lo ≤ v.1.val-M := Finset.sup_le (fun u hu => by
      have h := separated u hu v hv
      omega)
    have valid := padded v hv
    omega
  have noVac : (Sum.inl () : PinnedInteraction Nf a nf) ∉ J := fun h =>
    (Finset.mem_filter.mp h).2
  have pad (e : Tile a nf) : (0,e) ∉ Target := fun h => by
    have ht := late _ h
    change lo+M ≤ 0 at ht
    omega
  have sep : Disjoint Source Target := Finset.disjoint_left.mpr (fun v hs ht => by
    have a := early v hs
    have b := late v ht
    omega)
  refine refined_wilson_covariance_le_of_paid_distance sigma m t b direction nf Nf hn hfine s u S D
    srcChart endChart recordSrc recordEnd f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv
    K hβ M0 J noVac pad sep ?_
  intro d hd v hv path
  have off {d : ℕ} {v : PinnedLink Nf a nf} (h : PinnedPaidReach H (Target \ H) J d v) :
      v ∉ H := by
    cases h with
    | seed hs => exact (Finset.mem_sdiff.mp hs).2
    | cross _ hv _ => exact (Finset.mem_sdiff.mp hv).2
  have before : v.1.val ≤ lo := by
    rcases Finset.mem_union.mp hv with h|h
    · exact early v h
    rcases Finset.mem_union.mp h with h|h
    · exact (off path h).elim
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
      exact Nat.zero_le _
  have bound := pinned_paid_time_window_le_path_cost H (Target \ H) lo M
    (fun v hv => late v (Finset.mem_sdiff.mp hv).1) path
  omega

set_option maxHeartbeats 1200000 in
/-- The native ordered product controls the actual refined Wilson covariance. -/
theorem refined_wilson_covariance_le_native_layer_survival
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (M : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    let B := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    (∀ r ∈ B, M < r.1.val ∧ r.1.val+M < Nf) →
    (∀ l ∈ Source, ∀ r ∈ B, l.1.val+M < r.1.val) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ z,nativeRepairSurvivor β K.frameSupport B K.onFrameSupport.frame
        (fun _ => 1) M z ∂μ) := by
  classical
  intro B Source window sep μ
  let H := K.frameSupport
  let U := K.onFrameSupport.frame
  let A := heldFramedMaskAction β H U
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  let Um : Measurable U := K.onFrameSupport.continuous_frame.measurable
  let E := nativeFreeLayerCut H B
  let F (z : PairedHistory Nf a nf) := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g z
  let T k := exchangeHeldFramedLinks H U (E k)
  have matched (z : PairedHistory Nf a nf) (v) (hv : v ∈ H) :=
    K.frameSupport_agrees z v hv
  have pad (k : ℕ) (hk : k ≤ M) (x : Tile a nf) : (0,x) ∉ pinnedContourLayers B k := by
    intro hx
    obtain ⟨v,hv,_,early⟩ := pinned_contour_layers_time_witness B k (0,x) hx
    have h := (window v hv).1
    simp only [Fin.val_zero,zero_add] at early
    omega
  have eH (k : ℕ) : Disjoint (E k) H := Finset.disjoint_left.mpr
    (fun v hv => (Finset.mem_sdiff.mp hv).2)
  have ef (k : ℕ) (hk : k < M) (x : Tile a nf) : (0,x) ∉ E k := fun h =>
    pad k hk.le x (Finset.mem_sdiff.mp h).1
  have away (k : ℕ) (hk : k ≤ M) : Disjoint (pinnedContourLayers B k) Source := by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨r,hr,_,earlier⟩ := pinned_contour_layers_time_witness B k v hv
    have h := sep v hs r hr
    omega
  have odd (k : ℕ) (hk : k < M) (z : PairedHistory Nf a nf) : F (T k z) = -F z := by
    exact refined_wilson_readout_odd_on_native_forest_cut sigma m t b direction nf Nf hn
      s u S D srcChart endChart recordSrc recordEnd f g fLocal gLocal fInv gInv K
      (E k) (eH k) (ef k hk) (pad 0 (Nat.zero_le M))
      ((away k hk.le).mono_left Finset.sdiff_subset)
      (fun v hv => Finset.mem_sdiff.mpr ⟨pinned_contour_layers_mono B (Nat.zero_le k)
        (Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp hv).2⟩) z
  have osc (z : PairedHistory Nf a nf) : |F z| ≤ Df*Dg := by
    unfold F refinedWilsonPairReadout
    rw [abs_mul]
    exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
  have comparison := wilson_stationary_ordered_odd_read_survival hβ M
    (fun k => A (E k)) T
    (fun k _ => (held_framed_mask_action_bm hβ H U Um (E k)).1)
    (fun k _ => exchange_held_framed_links_preserving hβ H U Um (E k))
    (fun k _ => exchange_held_framed_links_involutive H U (E k) (eH k))
    (fun k hk z => held_framed_mask_density hβ H U (E k) (eH k) (ef k hk) z)
    (fun i k hi hk z => held_framed_layer_action_fixed_by_later_cut H B (E k) U hi
      (subset_refl _) (ef k hk) (eH k) z (matched z))
    F (refined_wilson_pair_readout_bm sigma m t b s u f g fb gb) odd osc
  dsimp only at comparison
  have corr := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g
    fb gb
  change (∫ z,F z ∂μ) = _ at corr
  rw [corr,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at comparison
  simp only [nativeRepairSurvivor,one_mul]
  linarith only [comparison]

set_option maxHeartbeats 1700000 in
open Classical in
/-- Apply the repaired sweep to the actual gauge-invariant refined
readout. The terminal core is exchanged on every layer, the source
core is kept, and each earlier action stays fixed. The remaining
input is a payment for the repaired reference cuts. -/
theorem refined_wilson_covariance_le_paid_native_repair_sweep
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hfine : 2 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (M : ℕ) (C : ℕ → Finset (PinnedLink Nf a nf))
    {β δ : ℝ} (hβ : 0 ≤ β) (δ0 : 0 ≤ δ) (err : ℕ → ℝ) :
    let B := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    (∀ r ∈ B, M < r.1.val ∧ r.1.val+M < Nf) →
    (∀ l ∈ Source, ∀ r ∈ B, l.1.val+M < r.1.val) →
    (∀ k < M, pinnedContourLayers B k ⊆ C k) →
    (∀ k < M, C k ⊆ pinnedContourLayers B (k+1)) →
    let H := K.frameSupport
    let U := K.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let R k := pinnedCutInteractionsOffMatches H (nativeLayerRepair H B C k)
    let Cost (z : PairedHistory Nf a nf) := ∑ i ∈ (Finset.range M).biUnion R,
      (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,
        let q := K.frameHistories z
        (pinnedOffMatchesChord q.1 q.2 H v)^2)
    let A := heldFramedMaskAction β H U
    let W k := nativeRepairSurvivor β H B U (fun _ => 1) k
    (∀ k < M, δ*(∫ z,W k z ∂μ) ≤
      (∫ z,W k z*(1-abs (contourOdds (A (C k \ H) z))) ∂μ)+err k) →
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*((1+(∑ k ∈ Finset.range M,err k)+8*(∫ z,Cost z ∂μ))/(1+δ*(M:ℝ))) := by
  classical
  intro B Source window sep low high H U μ R Cost A W paid
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  let Um : Measurable U := K.onFrameSupport.continuous_frame.measurable
  have pad (k : ℕ) (hk : k ≤ M) (x : Tile a nf) : (0,x) ∉ pinnedContourLayers B k := by
    intro hx
    obtain ⟨v,hv,_,early⟩ := pinned_contour_layers_time_witness B k (0,x) hx
    have h := (window v hv).1
    simp only [Fin.val_zero,zero_add] at early
    omega
  have endPad (x : Tile a nf) : (Fin.last Nf,x) ∉ pinnedContourLayers B M := by
    intro hx
    obtain ⟨v,hv,late,_⟩ := pinned_contour_layers_time_witness B M (Fin.last Nf,x) hx
    have h := (window v hv).2
    simp only [Fin.val_last] at late
    omega
  have matched (z : PairedHistory Nf a nf) (v) (hv : v ∈ H) :=
    K.frameSupport_agrees z v hv
  have mass := native_repaired_layer_survival_le_paid_budget hfine hβ δ0 H B U Um C M low high
    (pad M le_rfl) endPad matched (fun _ => 1) (BM.const 1) (fun _ => zero_le_one)
    (fun _ _ _ => ⟨rfl,rfl⟩) err paid
  have cap : (∫ z,W M z ∂μ) ≤ (1+(∑ k ∈ Finset.range M,err k)+8*(∫ z,Cost z ∂μ))/(1+δ*(M:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 1+δ*(M:ℝ))).mpr
    rw [mul_comm]
    change (1+δ*(M:ℝ))*(∫ z,W M z ∂μ) ≤
      (∫ _z : PairedHistory Nf a nf,(1:ℝ) ∂μ)+(∑ k ∈ Finset.range M,err k)+
        8*(∫ z,1*Cost z ∂μ) at mass
    simpa only [integral_const,probReal_univ,one_smul,one_mul] using mass
  have cov := refined_wilson_covariance_le_native_layer_survival sigma m t b direction nf Nf hn s u S D srcChart endChart recordSrc recordEnd
    f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv K M hβ window sep
  exact cov.trans (mul_le_mul_of_nonneg_left cap (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

set_option maxHeartbeats 1200000 in
/-- The actual continuum readout costs the edited addresses once,
and uses a stationary mean for the reference cuts. Both estimates
use the original fine action. -/
theorem refined_wilson_covariance_le_sparse_native_repair_sweep
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hfine : 2 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (M : ℕ) (C : ℕ → Finset (PinnedLink Nf a nf))
    {β ρ Q T : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ) (Q0 : 0 ≤ Q) (T0 : 0 < T) (E : ℝ) :
    let B := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    (∀ r ∈ B, M < r.1.val ∧ r.1.val+M < Nf) →
    (∀ l ∈ Source, ∀ r ∈ B, l.1.val+M < r.1.val) →
    (∀ k < M, pinnedContourLayers B k ⊆ C k) →
    (∀ k < M, C k ⊆ pinnedContourLayers B (k+1)) →
    let H := K.frameSupport
    let U := K.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let R := nativeLayerRepair H B C
    (∀ k < M, ∀ v ∈ R k, β*(∫ z,(framedMaskChord H (R k) U v z)^2 ∂μ) ≤ Q) →
    (∑ k ∈ Finset.range M, ∫ z,|heldFramedMaskAction β H U (C k \ H) z| ∂μ) ≤ (M:ℝ)*E →
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ (Df*Dg)/2*
      ((1+(Real.exp (-T)/T)*((M:ℝ)*E)+
        4*(((Finset.range M).biUnion R).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*
          (16*(1+ρ⁻¹)*Q+8*ρ*wilsonVacuumLocalThermalConstant a))/
        (1+Real.exp (-T)*(M:ℝ))) := by
  classical
  intro B Source window sep low high H U μ R thermal reference
  have β0 := zero_le_one.trans hβ
  have Um : Measurable U := K.onFrameSupport.continuous_frame.measurable
  have pad (k : ℕ) (hk : k ≤ M) (x : Tile a nf) : (0,x) ∉ pinnedContourLayers B k := by
    intro hx
    obtain ⟨v,hv,_,early⟩ := pinned_contour_layers_time_witness B k (0,x) hx
    have h := (window v hv).1
    simp only [Fin.val_zero,zero_add] at early
    omega
  have endPad (x : Tile a nf) : (Fin.last Nf,x) ∉ pinnedContourLayers B M := by
    intro hx
    obtain ⟨v,hv,late,_⟩ := pinned_contour_layers_time_witness B M (Fin.last Nf,x) hx
    have h := (window v hv).2
    simp only [Fin.val_last] at late
    omega
  have matched (z : PairedHistory Nf a nf) (v) (hv : v ∈ H) :=
    K.frameSupport_agrees z v hv
  have mass := native_repaired_layer_survival_le_sparse_thermal hfine hβ hρ Q0 H B U Um C M
    low high (pad M le_rfl) endPad matched T0 E thermal reference
  have cov := refined_wilson_covariance_le_native_layer_survival sigma m t b direction nf Nf hn s u S D srcChart endChart recordSrc recordEnd
    f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv K M β0 window sep
  refine cov.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))
  refine (le_div_iff₀ (by positivity : 0 < 1+Real.exp (-T)*(M:ℝ))).mpr ?_
  rwa [mul_comm]

/-- Extend a separating cut only through the next layer's links
in the placed rail tube. -/
def railTubeLayerCut (B : Finset (PinnedLink N a n)) (r : ℕ)
    (t c : Cover) (w v : List Axis) (k : ℕ) : Finset (PinnedLink N a n) :=
  pinnedContourLayers B k ∪
    (pinnedContourLayers B (k+1) ∩ nativeRailAddresses a n N t (railTubeLinks a r c w v))

theorem rail_tube_layer_cut_between (B : Finset (PinnedLink N a n)) (r : ℕ)
    (t c : Cover) (w v : List Axis) (k : ℕ) :
    pinnedContourLayers B k ⊆ railTubeLayerCut B r t c w v k ∧
    railTubeLayerCut B r t c w v k ⊆ pinnedContourLayers B (k+1) := by
  exact ⟨Finset.subset_union_left,Finset.union_subset
    (pinned_contour_layers_mono B (Nat.le_succ _)) Finset.inter_subset_left⟩

/-- The paid changes of the entire sweep come from literal
exceptional occurrences of the ordered rail, with the same box
bound at every depth. Head and tail guards play no role in this
count. -/
theorem rail_tube_layer_repair_count (H B : Finset (PinnedLink N a n)) (r : ℕ)
    (t c : Cover) (w v : List Axis) (M : ℕ)
    (retained : nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ H) :
    ((Finset.range M).biUnion (nativeLayerRepair H B (railTubeLayerCut B r t c w v))).card ≤
      (railExceptionalIndices c w v).card*((2*(r+1)+1)^4*4) := by
  classical
  refine (Finset.card_le_card ?_).trans
    (native_rail_tube_exception_card a n N t r c w v)
  intro x hx
  obtain ⟨k,_,on⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨edge,nH⟩ := Finset.mem_sdiff.mp on
  obtain ⟨cut,before⟩ := Finset.mem_sdiff.mp edge
  have h := (Finset.mem_union.mp cut).resolve_left before
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h).2,fun q => nH (retained q)⟩

/-- Transfer the Pisot signed-chain estimate to the roster of
actually changed links, at the Perron time scale. The cut is
constructed by intersecting the actual next layer with the
actual tube. The bound is uniform over history size and shift. -/
theorem pisot_rail_tube_layer_repair_density
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (u v : List Axis) (b : Cover)
    (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab v) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∀ (a : Axis) (n : Side) (N M : ℕ) (t : Cover) (H B : Finset (PinnedLink N a n)),
        nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ H →
        (((Finset.range M).biUnion (nativeLayerRepair H B (railTubeLayerCut B r t c w z))).card:ℝ)/
          lambda^m ≤ ε := by
  let J : ℕ := (2*(r+1)+1)^4*4
  have J0 : 0 < (J:ℝ) := by dsimp [J]; positivity
  intro ε ε0
  obtain ⟨K,hK⟩ := pisot_rail_exception_fraction_small sigma pisot irr lengths u v b balanced
    (ε/J) (div_pos ε0 J0)
  refine ⟨K,fun m hm => ?_⟩
  intro w z c a n N M t H B retained
  have pow0 := pow_pos (zero_lt_one.trans pisot.2.1) m
  let D := (Finset.range M).biUnion (nativeLayerRepair H B (railTubeLayerCut B r t c w z))
  have count : (D.card:ℝ) ≤ ((railExceptionalIndices c w z).card:ℝ)*(J:ℝ) := by
    exact_mod_cast rail_tube_layer_repair_count H B r t c w z M retained
  have small : ((railExceptionalIndices c w z).card:ℝ)/lambda^m ≤ ε/J := hK m hm
  calc
    (D.card:ℝ)/lambda^m ≤ ((railExceptionalIndices c w z).card:ℝ)*(J:ℝ)/lambda^m :=
      div_le_div_of_nonneg_right count pow0.le
    _ = (((railExceptionalIndices c w z).card:ℝ)/lambda^m)*(J:ℝ) := by ring
    _ ≤ (ε/J)*(J:ℝ) := mul_le_mul_of_nonneg_right small J0.le
    _ = ε := div_mul_cancel₀ _ J0.ne'

set_option maxHeartbeats 1800000 in
/-- A single placed rail frame pays the entire moving-cut repair
sweep. The per-link thermal bill and the repair count are obtained
from the actual tube geometry. -/
theorem pisot_rail_tube_layer_charge
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) :
    ∃ K depth : ℕ, ∀ m ≥ depth, ∀ u v : List Axis, ∀ (t c : Cover) (n : Side) (N : ℕ),
      let w := u.flatMap (sigma.iter m)
      N < n.val → 2 ≤ n.val →
      (∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+PisotSpec.Subst.ab w d < n.val) →
      (0 < (t+c) a ∧ (t+c) a+PisotSpec.Subst.ab w a ≤ N) →
      (∀ l ∈ railTubeLinks a r c w v, ∀ d : Axis, 0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val) →
      let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
      (∀ e ∈ R, K+2 ≤ e.1.val ∧ e.1.val+K < N) →
      ∃ F : HeldShellForest R,
        nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ F.frameSupport ∧
        ∀ (B : Finset (PinnedLink N a n)) (M : ℕ) {β : ℝ}, 1 ≤ β →
          (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M) →
          (∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers B M) →
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          let C := railTubeLayerCut B r t c w v
          let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
          let A := heldFramedMaskAction β H U
          let Q := 32*(K:ℝ)^4*wilsonVacuumLocalThermalConstant a
          (∑ k ∈ Finset.range M, ∫ z,nativeRepairSurvivor β H B U (fun _ => 1) k z*
            abs (abs (contourOdds (A (nativeFreeLayerCut H B k) z))-
              abs (contourOdds (A (C k \ H) z))) ∂μ) ≤
            4*((railExceptionalIndices c w v).card:ℝ)*
              (((2*(r+1)+1)^4*4:ℕ):ℝ)*(pinnedIncidentCapacity a:ℝ)*
              (32*Q+8*wilsonVacuumLocalThermalConstant a) := by
  classical
  obtain ⟨K,depth,charge⟩ := pisot_rail_tube_uniform_edit_charge sigma pisot irr lengths a r
  refine ⟨K,depth,fun m hm u v t c n N => ?_⟩
  intro w inside hn chart recorded padding R buffers
  obtain ⟨F,kept,thermal⟩ := charge m hm u v t c n N inside hn chart recorded padding
  refine ⟨F,kept,?_⟩
  intro B M β hβ past future H U C μ A Q
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have Q0 : 0 ≤ Q := by unfold Q; positivity
  have insideTube (k) (e) (he : e ∈ nativeLayerRepair H B C k) : e ∈ R := by
    obtain ⟨edge,_⟩ := Finset.mem_sdiff.mp he
    obtain ⟨cut,before⟩ := Finset.mem_sdiff.mp edge
    exact (Finset.mem_inter.mp ((Finset.mem_union.mp cut).resolve_left before)).2
  have terms (k) (_ : k < M) (e) (he : e ∈ nativeLayerRepair H B C k) :
      β*(∫ z,(framedMaskChord H (nativeLayerRepair H B C k) U e z)^2 ∂μ) ≤ Q := by
    have loc := insideTube k e he
    exact thermal e loc (buffers e loc).1 (buffers e loc).2 _ he hβ
  have actual := native_layer_total_odds_defect_le_sparse_thermal hn hβ zero_lt_one Q0 H B U
    F.onFrameSupport.continuous_frame.measurable C M
    (fun k _ => (rail_tube_layer_cut_between B r t c w v k).1)
    (fun k _ => (rail_tube_layer_cut_between B r t c w v k).2) past future
    (F.frameSupport_agrees) (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ _ => ⟨rfl,rfl⟩) terms
  norm_num at actual
  have count : (((Finset.range M).biUnion (nativeLayerRepair H B C)).card:ℝ) ≤
      ((railExceptionalIndices c w v).card:ℝ)*(((2*(r+1)+1)^4*4:ℕ):ℝ) := by
    exact_mod_cast rail_tube_layer_repair_count H B r t c w v M kept
  have k0 : 0 ≤ 32*Q+8*wilsonVacuumLocalThermalConstant a := by positivity
  have paid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left count (by norm_num : 0 ≤ (4:ℝ)))
    (Nat.cast_nonneg (α := ℝ) (pinnedIncidentCapacity a))) k0
  exact actual.trans (paid.trans_eq (by ring))

set_option maxHeartbeats 2400000 in
/-- The total full-action repair penalty of the placed sweep is
negligible at the Perron clock. Both tube paths are the literal
refinements of the balanced coarse pair. The chart can carry
extra readout vertices with the same translation. -/
theorem pisot_rail_tube_layer_charge_negligible
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ)
    (u v : List Axis) (c : Cover) (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab v) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth, ∀ extra : Finset Cover,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let b := (sigma.mat^m).mulVec c
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), limit ≤ N → N < n.val →
        (∀ x ∈ extra, ∀ d : Axis,
          ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        let R := nativeRailAddresses a n N t (railTubeLinks a r b w z)
        ∃ F : HeldShellForest R,
          nativeRailAddresses a n N t (railReferenceLinks a b w) ⊆ F.frameSupport ∧
          ∀ (B : Finset (PinnedLink N a n)) (M : ℕ) {β : ℝ}, 1 ≤ β →
            (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M) →
            (∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers B M) →
            let H := F.frameSupport
            let U := F.onFrameSupport.frame
            let C := railTubeLayerCut B r t b w z
            let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
            let A := heldFramedMaskAction β H U
            (∑ k ∈ Finset.range M, ∫ x,nativeRepairSurvivor β H B U (fun _ => 1) k x*
              abs (abs (contourOdds (A (nativeFreeLayerCut H B k) x))-
                abs (contourOdds (A (C k \ H) x))) ∂μ)/lambda^m ≤ ε := by
  classical
  obtain ⟨K,d₀,thermal⟩ := pisot_rail_tube_layer_charge sigma pisot irr lengths a r
  let Q := 32*(K:ℝ)^4*wilsonVacuumLocalThermalConstant a
  let C : ℝ := 4*(((2*(r+1)+1)^4*4:ℕ):ℝ)*(pinnedIncidentCapacity a:ℝ)*
    (32*Q+8*wilsonVacuumLocalThermalConstant a)
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have C0 : 0 ≤ C := by dsimp [C,Q]; positivity
  intro ε ε0
  obtain ⟨d₁,decay⟩ := pisot_rail_exception_fraction_small sigma pisot irr lengths u v c balanced
    (ε/(C+1)) (div_pos ε0 (by positivity))
  refine ⟨max d₀ d₁,fun m hm extra => ?_⟩
  intro w z b
  obtain ⟨t,lim,placed⟩ := native_rail_tube_placement a r K b w z extra
  refine ⟨t,max lim 2,fun n N big inside => ?_⟩
  obtain ⟨chart,recorded,pad,buffers,extraChart⟩ := placed n N ((le_max_left _ _).trans big) inside
  refine ⟨extraChart,?_⟩
  have hn : 2 ≤ n.val := ((le_max_right _ _).trans big).trans inside.le
  obtain ⟨F,held,charge⟩ :=
    thermal m ((le_max_left _ _).trans hm) u z t b n N inside hn chart recorded pad buffers
  intro R
  refine ⟨F,held,?_⟩
  intro B M β hβ past future H U C' μ A
  have paid := charge B M hβ past future
  have denom : 0 < lambda^m := pow_pos (zero_lt_one.trans pisot.2.1) m
  have small : ((railExceptionalIndices b w z).card:ℝ)/lambda^m ≤ ε/(C+1) :=
    decay m ((le_max_right _ _).trans hm)
  have factor : (4*((railExceptionalIndices b w z).card:ℝ)*
      (((2*(r+1)+1)^4*4:ℕ):ℝ)*(pinnedIncidentCapacity a:ℝ)*
      (32*Q+8*wilsonVacuumLocalThermalConstant a))/lambda^m =
      (((railExceptionalIndices b w z).card:ℝ)/lambda^m)*C := by
    unfold C
    ring
  refine (div_le_div_of_nonneg_right paid denom.le).trans ?_
  rw [factor]
  calc
    _ ≤ (ε/(C+1))*C := mul_le_mul_of_nonneg_right small C0
    _ ≤ (ε/(C+1))*(C+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_nonneg ε0.le (by positivity))
    _ = ε := div_mul_cancel₀ _ (by positivity)

set_option maxHeartbeats 1000000 in
/-- The actual Pisot chart provides enough separated native layers
at the Perron scale. The layer-repair proof uses the same placed
source and terminal supports, with a buffer for the whole sweep. -/
theorem pisot_refined_layer_repair_guards
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (b : Row a n) (S D : Finset (Tile a n)) :
    ∃ speed offset : ℝ, 0 < speed ∧ 0 ≤ offset ∧ ∀ u : Fin (N+1), ∃ K,
      ∀ m ≥ K, ∀ M : ℕ, (M:ℝ) < ((u.val:ℝ)*speed-offset)*lambda^m →
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        let source := refinedWilsonSliceCoreSupport (N := N) sigma m t b nf Nf 0 S
        let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
        (∀ e ∈ S, let c := refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)
          ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1) ∧
        (∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
          ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1) ∧
        (∀ r ∈ target, M < r.1.val ∧ r.1.val+M < Nf) ∧
        ∀ l ∈ source, ∀ r ∈ target, l.1.val+M < r.1.val := by
  classical
  obtain ⟨speed,offset,hs,ho,geom⟩ :=
    pisot_refined_wilson_core_time_gap_at_scale (N := N) sigma pisot irreducible lengths b S D
  refine ⟨speed,offset,hs,ho,fun u => ?_⟩
  obtain ⟨K,placed⟩ := geom u
  refine ⟨K,fun m hm M hM => ?_⟩
  obtain ⟨t,L,reads⟩ := placed m hm M hM
  refine ⟨t,L+M+1,fun nf Nf nfRoom nRoom => ?_⟩
  intro source target
  obtain ⟨window,_,src,endp,sep⟩ := reads nf L (by omega) le_rfl
  refine ⟨fun e he l hl => (src e he l hl).2.trans (by omega),
    fun e he l hl => (endp e he l hl).trans (by omega),?_,?_⟩
  · intro r hr
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨l,hl,_,_,rfl⟩ := (Finset.mem_filter.mp h).2
    let V := S.image (fun e => ((0 : Fin (N+1)),e)) ∪ D.image (fun e => (u,e))
    obtain ⟨x,_,hp,eq⟩ := refined_wilson_core_read_cover sigma m t b nf V (u,e)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)) l hl
    change M < (l.1 a).val ∧ (l.1 a).val+M < Nf
    rw [eq]
    change M < (exchangeTorusSite nf (t+x.1) a).val ∧
      (exchangeTorusSite nf (t+x.1) a).val+M < Nf
    exact ⟨(window x hp).1,by have := (window x hp).2; omega⟩
  · intro l hl r hr
    obtain ⟨e,he,h₁⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨f,hf,h₂⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨ll,hll,_,_,rfl⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨rr,hrr,_,_,rfl⟩ := (Finset.mem_filter.mp h₂).2
    exact sep e he f hf ll hll rr hrr


/-- A full reference cut can be paid by a single licensed pivot
when the two colorings differ only by whole unmatched components.
This checks parity on the actual plaquettes, keeps the earlier
weight, and uses the undivided centered-pivot action. -/
theorem held_framed_reference_payment_of_centered_pivot_class
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w1 : ∀ z, W z ≤ 1)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (quiet : pinnedCutInteractionsOffMatches H (R ∆ {(j.succ,e)}) = ∅)
    (align : ∀ z : PairedHistory N a n, let u := U ((joinStationaryShell H).symm z).1
      let c := centeredPivotFrame j room e z
      (u e.1)⁻¹*c.2*u (forward a e.1 e.2) = c.1) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,W z ∂μ) ≤ (∫ z,W z*(1-abs (contourOdds (heldFramedMaskAction β H U R z))) ∂μ)+
      480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β := by
  intro μ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let A := heldFramedMaskAction β H U R
  let P := centeredPivotAction β j room e
  let Q (z : PairedHistory N a n) := abs (contourOdds (A z))
  have eq (z : PairedHistory N a n) : A z = P z := by
    let u := U ((joinStationaryShell H).symm z).1
    let q := repaintPairedHistory u⁻¹ z
    have h := pinned_contour_action_eq_of_off_tree_parity β q.1 q.2 H R {(j.succ,e)} (matched z) quiet
    exact h.trans ((framed_singleton_contour_eq_pivot_update hn β0 j room e u z).trans
      (history_pivot_action_eq_centered_of_aligned_staples hn β j room e z _ _ (align z)))
  have ab := (held_framed_mask_action_bm β0 H U Um R)
  have qb : BM Q := by
    refine ⟨(continuous_contourOdds.measurable.comp ab.1).abs,1,fun z => ?_⟩
    unfold Q
    rw [abs_abs]
    exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have lb : BM (fun z => 1-Real.exp (-|P z|)) := by
    have m : Measurable P := by rw [← funext eq]; exact ab.1
    refine ⟨measurable_const.sub m.abs.neg.exp,1,fun z => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))]
    exact sub_le_self _ (Real.exp_nonneg _)
  have compare := integral_mono (μ := μ) (wb.mul qb).int lb.int (fun z => by
    have h : W z*Q z ≤ Q z := mul_le_of_le_one_left (abs_nonneg _) (w1 z)
    exact h.trans (by unfold Q; rw [eq]; exact abs_contourOdds_le _))
  have cap := centered_pivot_undivided_loss_le_inverse_beta hn hβ j room e (fun _ => 1)
    (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ _ => rfl)
  simp only [one_mul] at cap
  have pay := compare.trans cap
  have e : (∫ z,W z*(1-Q z) ∂μ) = (∫ z,W z ∂μ)-(∫ z,W z*Q z ∂μ) := by
    simp_rw [mul_sub,mul_one]
    exact integral_sub wb.int (wb.mul qb).int
  change _ ≤ (∫ z,W z*(1-Q z) ∂μ)+_
  rw [e]
  linarith only [pay]

set_option maxHeartbeats 1500000 in
/-- Complete staple returns pay the change of the full likelihood
at each modified cut. Counting the actual changed addresses once
keeps the total variation in common mass negligible at the Perron clock. -/
theorem pisot_rail_tube_layer_closing_loss_negligible
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ)
    (u v : List Axis) (c : Cover) (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab v) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth, ∀ extra : Finset Cover,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let b := (sigma.mat^m).mulVec c
      ∃ (t : Cover) (lim : ℕ), ∀ (n : Side) (N : ℕ), lim ≤ N → N < n.val →
        (∀ x ∈ extra, ∀ d : Axis, ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        let R := nativeRailAddresses a n N t (railTubeLinks a r b w z)
        ∃ F : HeldShellForest R,
          nativeRailAddresses a n N t (railReferenceLinks a b w) ⊆ F.frameSupport ∧
          ∀ (B : Finset (PinnedLink N a n)) (M : ℕ) {β : ℝ}, 1 ≤ β →
            (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M) →
            let H := F.frameSupport
            let U := F.onFrameSupport.frame
            let C := railTubeLayerCut B r t b w z
            (∑ k ∈ Finset.range M, |heldFramedMaskCommon β H U (nativeFreeLayerCut H B k)-
              heldFramedMaskCommon β H U (C k \ H)|)/lambda^m ≤ ε := by
  classical
  obtain ⟨K,d,placed⟩ := pisot_rail_tube_uniform_staple_charge sigma pisot irr lengths a r
  let Q := 1152*((K+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a
  let H₀ := 2*max (2*Radial.K) 2
  let P := 192*Q+2*H₀+480*(H₀+2)*wilsonVacuumLocalThermalConstant a
  have T0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have P0 : 0 ≤ P := by unfold P Q H₀; positivity
  intro ε ε0
  obtain ⟨d',sparse⟩ := pisot_rail_tube_layer_repair_density sigma pisot irr lengths u v c balanced r
    (ε/(P+1)) (div_pos ε0 (by positivity))
  refine ⟨max d d',fun m hm extra => ?_⟩
  intro w z b
  obtain ⟨t,lim,chart⟩ := placed m ((le_max_left _ _).trans hm) u z b extra
  refine ⟨t,max lim 3,fun n N big inside => ?_⟩
  obtain ⟨extraPlaced,F,kept,staple⟩ := chart n N ((le_max_left _ _).trans big) inside
  refine ⟨extraPlaced,F,kept,fun B M β hβ guard => ?_⟩
  intro H U C
  let β0 := zero_le_one.trans hβ
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let D := nativeLayerRepair H B C
  let E (k : ℕ) := nativeFreeLayerCut H B k
  let G (k : ℕ) := C k \ H
  have hn : 3 ≤ n.val := ((le_max_right _ _).trans big).trans inside.le
  have Um : Measurable U := F.onFrameSupport.continuous_frame.measurable
  have changes (k : ℕ) : E k ∆ G k = D k := by
    exact native_free_layer_diff H B C k (rail_tube_layer_cut_between B r t b w z k).1
  have Dmem (k : ℕ) {v₀ : PinnedLink N a n} (hv : v₀ ∈ D k) :
      v₀ ∈ nativeRailAddresses a n N t (railTubeLinks a r b w z) := by
    have hv' : v₀ ∈ (C k \ pinnedContourLayers B k) \ H := hv
    obtain ⟨on,_⟩ := Finset.mem_sdiff.mp hv'
    obtain ⟨h,no⟩ := Finset.mem_sdiff.mp on
    change v₀ ∈ pinnedContourLayers B k ∪ (pinnedContourLayers B (k+1) ∩
      nativeRailAddresses a n N t (railTubeLinks a r b w z)) at h
    exact (Finset.mem_inter.mp ((Finset.mem_union.mp h).resolve_left no)).2
  have freeE (k : ℕ) : Disjoint (E k) H := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have freeG (k : ℕ) : Disjoint (G k) H := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have safeE (k : ℕ) (hk : k < M) (e : Tile a n) : (0,e) ∉ E k := fun h =>
    guard _ (pinned_contour_layers_mono B hk.le (Finset.mem_sdiff.mp h).1)
  have safeG (k : ℕ) (hk : k < M) (e : Tile a n) : (0,e) ∉ G k := fun h =>
    guard _ (pinned_contour_layers_mono B (Nat.succ_le_of_lt hk)
      ((rail_tube_layer_cut_between B r t b w z k).2 (Finset.mem_sdiff.mp h).1))
  have oneEdit (v₀ : PinnedLink N a n) (hv : v₀ ∈ nativeRailAddresses a n N t (railTubeLinks a r b w z)) :
      1-heldFramedMaskCommon β H U {v₀} ≤ P := by
    obtain ⟨⟨past,future⟩,same,bill⟩ := staple v₀ hv
    let j : Fin N := ⟨v₀.1.val-1,by omega⟩
    have jv : j.succ = v₀.1 := Fin.ext (by change v₀.1.val-1+1 = v₀.1.val; omega)
    have room : j.val+1 < N := by rw [← Fin.val_succ,jv]; omega
    have edit := held_forest_singleton_common_loss_le_native_closing_bill hn hβ (η := 1) one_pos
      F.onFrameSupport inside j room v₀.2 same
    have eq : ((j.succ,v₀.2) : PinnedLink N a n) = v₀ := Prod.ext jv rfl
    have clock : j.val+1 = v₀.1.val := by rw [← Fin.val_succ,jv]
    rw [eq,clock] at edit
    let cost := ∫ x,F.onFrameSupport.nativeStapleClosingBill v₀.1.val v₀.2 x ∂μ
    change 1-heldFramedMaskCommon β H U {v₀} ≤ 96*(1+(1:ℝ)⁻¹)*β*cost+
      2*1*H₀+480*(H₀+2)*wilsonVacuumLocalThermalConstant a/β at edit
    rw [show (96:ℝ)*(1+(1:ℝ)⁻¹) = 192 by norm_num,mul_one] at edit
    have thermal : 192*(β*cost) ≤ 192*Q :=
      mul_le_mul_of_nonneg_left (bill hβ) (by norm_num : (0:ℝ) ≤ 192)
    have small := div_le_self (show 0 ≤ 480*(H₀+2)*wilsonVacuumLocalThermalConstant a by unfold H₀; positivity) hβ
    unfold P
    nlinarith only [edit,thermal,small]
  have estimate (k : ℕ) (hk : k ∈ Finset.range M) :
      |heldFramedMaskCommon β H U (E k)-heldFramedMaskCommon β H U (G k)| ≤ ((D k).card:ℝ)*P := by
    have lt := Finset.mem_range.mp hk
    have bounds := held_framed_mask_loss_le_sum_singletons β0 H U Um (E k ∆ G k)
      ((Finset.disjoint_union_left.mpr ⟨freeE k,freeG k⟩).mono_left Finset.symmDiff_subset_union)
      (fun e h => (Finset.mem_symmDiff.mp h).elim (fun h => safeE k lt e h.1) (fun h => safeG k lt e h.1))
    have sum := Finset.sum_le_sum (s := E k ∆ G k) (f := fun x => 1-heldFramedMaskCommon β H U {x})
      (g := fun _ => P) (fun x hx => oneEdit x (Dmem k (by rw [← changes k]; exact hx)))
    have cards := congrArg (fun T : Finset (PinnedLink N a n) => (T.card:ℝ)) (changes k)
    rw [Finset.sum_const,nsmul_eq_mul,cards] at sum
    have pay := bounds.trans sum
    have fg := held_framed_mask_common_change β0 H U Um (E k) (G k)
      (freeE k) (freeG k) (safeE k lt) (safeG k lt)
    have gf := held_framed_mask_common_change β0 H U Um (G k) (E k)
      (freeG k) (freeE k) (safeG k lt) (safeE k lt)
    rw [symmDiff_comm (G k) (E k)] at gf
    exact abs_le.mpr ⟨by linarith only [gf.trans pay],fg.trans pay⟩
  have high (k : ℕ) (_ : k < M) := (rail_tube_layer_cut_between B r t b w z k).2
  have apart := native_layer_repair_addresses_disjoint H B C M high
  have count : (∑ k ∈ Finset.range M, ((D k).card:ℝ)) = (((Finset.range M).biUnion D).card:ℝ) :=
    by exact_mod_cast (Finset.card_biUnion apart).symm
  have h := Finset.sum_le_sum estimate
  rw [← Finset.sum_mul,count] at h
  have small := sparse m ((le_max_right _ _).trans hm) a n N M t H B kept
  have pos : 0 < lambda^m := pow_pos (zero_lt_one.trans pisot.2.1) _
  refine (div_le_div_of_nonneg_right h pos.le).trans ?_
  change (((((Finset.range M).biUnion D).card:ℝ)*P)/lambda^m) ≤ ε
  have g := mul_le_mul_of_nonneg_left small P0
  rw [show ∀ x : ℝ, (x*P)/lambda^m = P*(x/lambda^m) by intro x; ring]
  refine g.trans ?_
  have ratio := div_mul_cancel₀ ε (show P+1 ≠ 0 by positivity)
  nlinarith only [ratio,div_nonneg ε0.le (show 0 ≤ P+1 by positivity)]

/-- Keep the stages whose reference cut already agrees exactly
with the complete native cut after removing held matches. -/
noncomputable def nativeUneditedLayers (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range M).filter (fun k => nativeLayerRepair H B C k = ∅)

theorem native_unedited_layers_cover (H B : Finset (PinnedLink N a n))
    (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1)) :
    M ≤ (nativeUneditedLayers H B C M).card +
      ((Finset.range M).biUnion (nativeLayerRepair H B C)).card := by
  classical
  let I := Finset.range M
  let D := nativeLayerRepair H B C
  let bad := I.filter (fun k => D k ≠ ∅)
  have size (k : ℕ) (hk : k ∈ I) : (if D k = ∅ then 0 else 1) ≤ (D k).card := by
    by_cases h : D k = ∅
    · simp [h]
    · rw [if_neg h]
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
  have count := Finset.sum_le_sum size
  change (∑ k ∈ I, if D k = ∅ then 0 else 1) ≤ ∑ k ∈ I,(D k).card at count
  rw [← Finset.card_biUnion (native_layer_repair_addresses_disjoint H B C M high)] at count
  have cases (k : ℕ) : (if D k = ∅ then 0 else 1) = if D k ≠ ∅ then 1 else 0 := by
    by_cases h : D k = ∅ <;> simp [h]
  simp_rw [cases] at count
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at count
  have part : (nativeUneditedLayers H B C M).card+bad.card = M := by
    simpa only [nativeUneditedLayers,bad,I,D,Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := I) (fun k => D k = ∅)
  exact part.symm.le.trans (add_le_add le_rfl count)

/-- Discarding edited cuts incurs no additive error. The full
survival product retains every unedited reference payment, even
when each payment is of the order of one physical clock tick. -/
theorem native_repair_survival_le_unedited_reference_product {β : ℝ}
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (low : ∀ k < M, pinnedContourLayers B k ⊆ C k)
    (W₀ : PairedHistory N a n → ℝ) (w0 : ∀ z, 0 ≤ W₀ z) (z : PairedHistory N a n) :
    nativeRepairSurvivor β H B U W₀ M z ≤ W₀ z *
      (∏ k ∈ nativeUneditedLayers H B C M, |contourOdds (heldFramedMaskAction β H U (C k \ H) z)|) := by
  classical
  let q (k : ℕ) := |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B k) z)|
  let I := nativeUneditedLayers H B C M
  have sub : I ⊆ Finset.range M := Finset.filter_subset _ _
  have eq (k : ℕ) (hk : k ∈ I) : nativeFreeLayerCut H B k = C k \ H := by
    obtain ⟨scope,quiet⟩ := Finset.mem_filter.mp hk
    exact Finset.symmDiff_eq_empty.mp ((native_free_layer_diff H B C k
      (low k (Finset.mem_range.mp scope))).trans quiet)
  have shrink := Finset.prod_le_prod_of_subset_of_le_one (f := q) sub (fun _ _ => abs_nonneg _)
    (fun k _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  change W₀ z*(∏ k ∈ Finset.range M,q k) ≤ _
  refine (mul_le_mul_of_nonneg_left shrink (w0 z)).trans_eq (congrArg (W₀ z * ·) ?_)
  exact Finset.prod_congr rfl (fun k hk => by unfold q; rw [eq k hk])

/-- At the genuine Perron clock all but a vanishing fraction of
the placed rail cut stages retain their exact original reference
action. This uses the same admissible chart as the repair count. -/
theorem pisot_rail_tube_layer_unedited_density
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (u v : List Axis) (b : Cover)
    (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab v) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∀ (a : Axis) (n : Side) (N M : ℕ) (t : Cover) (H B : Finset (PinnedLink N a n)),
        nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ H →
        (M:ℝ)/lambda^m-ε ≤
          ((nativeUneditedLayers H B (railTubeLayerCut B r t c w z) M).card:ℝ)/lambda^m := by
  intro ε ε0
  obtain ⟨K,small⟩ := pisot_rail_tube_layer_repair_density sigma pisot irr lengths u v b balanced r ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro w z c a n N M t H B retained
  let C := railTubeLayerCut B r t c w z
  have count := native_unedited_layers_cover H B C M (fun k _ => (rail_tube_layer_cut_between B r t c w z k).2)
  have cast : (M:ℝ) ≤ (nativeUneditedLayers H B C M).card+
      ((Finset.range M).biUnion (nativeLayerRepair H B C)).card := by exact_mod_cast count
  have compared := div_le_div_of_nonneg_right cast (pow_nonneg (zero_lt_one.trans pisot.2.1).le m)
  rw [add_div] at compared
  have losses := small m hm a n N M t H B retained
  change (((Finset.range M).biUnion (nativeLayerRepair H B C)).card:ℝ)/lambda^m ≤ ε at losses
  exact (sub_le_iff_le_add).mpr (compared.trans (add_le_add le_rfl losses))

set_option maxHeartbeats 850000 in
/-- The actual refined covariance uses only unedited complete
reference cuts. Loss of density of the omitted stages is the only
effect of excluding them from the ordered product. -/
theorem refined_wilson_covariance_le_unedited_reference_product
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (M : ℕ) (C : ℕ → Finset (PinnedLink Nf a nf)) {β : ℝ} (hβ : 0 ≤ β) :
    let B := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    (∀ r ∈ B, M < r.1.val ∧ r.1.val+M < Nf) →
    (∀ l ∈ Source, ∀ r ∈ B, l.1.val+M < r.1.val) →
    (∀ k < M, pinnedContourLayers B k ⊆ C k) →
    let H := K.frameSupport
    let U := K.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ z,∏ k ∈ nativeUneditedLayers H B C M,
        |contourOdds (heldFramedMaskAction β H U (C k \ H) z)| ∂μ) := by
  intro B Source window sep low H U μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  have Um : Measurable U := K.onFrameSupport.continuous_frame.measurable
  have cov := refined_wilson_covariance_le_native_layer_survival sigma m t b direction nf Nf hn
    s u S D srcChart endChart recordSrc recordEnd f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv K M hβ window sep
  have bm : BM (nativeRepairSurvivor β H B U (fun _ => 1) M) :=
    native_repair_survivor_bm hβ H B U Um (fun _ => 1) (BM.const 1) M
  have product (k : ℕ) := framed_odds_bm hβ H U Um (C k \ H)
  let I := nativeUneditedLayers H B C M
  have right : BM (fun z : PairedHistory Nf a nf =>
      ∏ k ∈ I, |contourOdds (heldFramedMaskAction β H U (C k \ H) z)|) := by
    refine ⟨Finset.measurable_prod _ (fun k _ => (product k).1),1,fun z => ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
      (abs_abs _).trans_le ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
  have cmp (z : PairedHistory Nf a nf) := native_repair_survival_le_unedited_reference_product
    (β := β) H B U C M low (fun _ => 1) (fun _ => zero_le_one) z
  simp only [one_mul] at cmp
  exact cov.trans (mul_le_mul_of_nonneg_left (integral_mono bm.int right.int cmp)
    (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

set_option maxHeartbeats 1800000 in
/-- Pay the actual whole reference cut in the retained rail frame.
The common section can have a thermally bounded closing phase.
Charge the phase in the native law and discard the weak-staple
tail before applying the common-mass inequality. -/
theorem held_forest_reference_payment_from_closing_phase
    (hn : 3 ≤ n.val) (inside : N < n.val) {β : ℝ} (hβ : 1 ≤ β)
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (R : Finset (PinnedLink N a n))
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (same : F.onFrameSupport.rootVertex e.1 = F.onFrameSupport.rootVertex (forward a e.1 e.2))
    (quiet : pinnedCutInteractionsOffMatches F.frameSupport (R ∆ {(j.succ,e)}) = ∅)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1)
    {η Q : ℝ} (η0 : 0 < η) (Q0 : 0 ≤ Q) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame R
    η ≤ (∫ z,W z ∂μ) →
    480*wilsonVacuumLocalThermalConstant a/β ≤ η/2 →
    β*(∫ z,F.onFrameSupport.nativeStapleClosingBill (j.val+1) e z ∂μ) ≤ Q →
    (η/2)*Real.exp (-(2*(192*Q+3*(2*max (2*Radial.K) 2))/η)) ≤
      ∫ z,W z*(1-|contourOdds (A z)|) ∂μ := by
  classical
  intro μ A signal weakHeat thermal
  let β0 := zero_le_one.trans hβ
  let βp := zero_lt_one.trans_le hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let H := F.frameSupport
  let G := F.onFrameSupport
  let U := G.frame
  let a₀ := centeredPivotAction β j room e
  let L := centeredPivotFast β j room e
  let B := G.nativeStapleClosingBill (j.val+1) e
  let C := 2*max (2*Radial.K) 2
  let P := 192*Q+3*C
  let good := {z : PairedHistory N a n | centeredPivotGood j room e z}
  let retain := good.indicator W
  let reject := goodᶜ.indicator (fun _ => (1:ℝ))
  have goodM := centered_pivot_good_set j room e
  have bb := G.native_staple_closing_bill_bm (j.val+1) e
  have B0 (z) : 0 ≤ B z := sq_nonneg _
  have L0 (z) : 0 ≤ L z := mul_nonneg β0
    (add_nonneg (Orient.link_excess_nonnegative _ _) (Orient.link_excess_nonnegative _ _))
  have lc : Continuous L := by
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    have fc := (Orient.link_excess_continuous l).comp
      (first_history_middle_window_continuous (a := a) (n := n) j room)
    have sw : Continuous (swapPairedHistory (a := a) (n := n) (N := N)) :=
      (continuous_swap.comp continuous_fst).prodMk
        (continuous_pi fun i => continuous_swap.comp ((continuous_apply i).comp continuous_snd))
    exact continuous_const.mul (fc.add (fc.comp sw))
  have li : Integrable L μ := lc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lmean := centered_pivot_fast_retained_mean hn βp j room e (fun _ => 1) (BM.const 1)
    (fun _ => zero_le_one) (fun _ _ _ => rfl)
  have totalFast : (∫ z,L z ∂μ) ≤ C := by
    simpa only [one_mul,integral_const,probReal_univ,one_smul,mul_one] using lmean
  have rejectI : Integrable reject μ := (integrable_const _).indicator goodM.compl
  have rejectMean : (∫ z,reject z ∂μ) ≤ 480*wilsonVacuumLocalThermalConstant a/β :=
    centered_pivot_bad_mass hn hβ j room e
  have re0 (z) : 0 ≤ retain z := by
    unfold retain
    by_cases h : z ∈ good
    · rw [Set.indicator_of_mem h]; exact w0 z
    · rw [Set.indicator_of_notMem h]
  have re1 (z) : retain z ≤ 1 := by
    unfold retain
    by_cases h : z ∈ good
    · rw [Set.indicator_of_mem h]; exact w1 z
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have rb : BM retain := ⟨wb.1.indicator goodM,1,fun z => by rw [abs_of_nonneg (re0 z)]; exact re1 z⟩
  have split (z) : W z ≤ retain z+reject z := by
    unfold retain reject
    by_cases h : z ∈ good
    · rw [Set.indicator_of_mem h,Set.indicator_of_notMem (show z ∉ goodᶜ from fun e => e h),add_zero]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_mem (show z ∈ goodᶜ from h),zero_add]
      exact w1 z
  have retained : η/2 ≤ ∫ z,retain z ∂μ := by
    have h := integral_mono wb.int (rb.int.add rejectI) split
    change _ ≤ ∫ z,retain z+reject z ∂μ at h
    rw [integral_add rb.int rejectI] at h
    linarith only [h,signal,rejectMean.trans weakHeat]
  have action (z : PairedHistory N a n) (gz : centeredPivotGood j room e z) :
      |A z| ≤ 192*(β*B z)+3*L z := by
    let u := U ((joinStationaryShell H).symm z).1
    let c := centeredPivotFrame j room e z
    let d := returnChord ((u e.1)⁻¹*c.2*u (forward a e.1 e.2)) c.1
    let p := pinnedHistoryLink z.1 z.2 (j.succ,e)
    have eq : A z = historyPivotUpdateAction β j room e z
        ((u e.1)⁻¹*p.2*u (forward a e.1 e.2)) (u e.1*p.1*(u (forward a e.1 e.2))⁻¹) := by
      let v := repaintPairedHistory u⁻¹ z
      exact (pinned_contour_action_eq_of_off_tree_parity β v.1 v.2 H R {(j.succ,e)}
        (fun x hx => F.frameSupport_agrees z x hx) quiet).trans
        (framed_singleton_contour_eq_pivot_update hn β0 j room e u z)
    have corr := framed_pivot_action_phase_correction hn β0 (η := 1) one_pos j room e z
      (u e.1) (u (forward a e.1 e.2)) gz
    have cap : (((Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card:ℕ):ℝ) ≤ 6 := by
      exact_mod_cast Orient.wilson_through_card_six ((plane a 1 e.1,e.2.val) : Edge (Site n))
    have phase : d^2 ≤ 16*B z := G.native_pivot_phase_sq_le_closing_bill inside j room e same z gz
    have f := centered_pivot_action_le_fast_of_good hn β0 j room e z gz
    change |historyPivotUpdateAction β j room e z
        ((u e.1)⁻¹*p.2*u (forward a e.1 e.2)) (u e.1*p.1*(u (forward a e.1 e.2))⁻¹)-a₀ z| ≤ _ at corr
    rw [← eq] at corr
    change |A z-a₀ z| ≤ (((Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card:ℕ):ℝ)*
      (1+(1:ℝ)⁻¹)*β*d^2+2*1*L z at corr
    have pay := mul_le_mul_of_nonneg_right cap (show 0 ≤ (1+(1:ℝ)⁻¹)*β*d^2 by positivity)
    have p' := mul_le_mul_of_nonneg_left phase (show 0 ≤ 12*β by positivity)
    have tri : |A z| ≤ |A z-a₀ z|+|a₀ z| := by
      have h := abs_add_le (A z-a₀ z) (a₀ z)
      rwa [sub_add_cancel] at h
    norm_num only [inv_one,one_add_one_eq_two,mul_one] at corr pay
    change |a₀ z| ≤ L z at f
    nlinarith only [corr,pay,p',tri,f]
  have ab := held_framed_mask_action_bm β0 H U G.continuous_frame.measurable R
  obtain ⟨D,hD⟩ := ab.2
  have absB : BM (fun z => |A z|) := ⟨ab.1.abs,D,fun z => by simpa only [abs_abs] using hD z⟩
  have cap (z : PairedHistory N a n) : retain z*|A z| ≤ 192*β*B z+3*L z := by
    by_cases h : z ∈ good
    · have m := mul_le_of_le_one_left (abs_nonneg (A z)) (re1 z)
      exact m.trans ((action z h).trans_eq (by ring))
    · dsimp only [retain]
      rw [Set.indicator_of_notMem h,zero_mul]
      exact add_nonneg (mul_nonneg (by positivity) (B0 z)) (mul_nonneg (by norm_num) (L0 z))
  have mean := integral_mono (rb.mul absB).int ((bb.int.const_mul (192*β)).add (li.const_mul 3)) cap
  change _ ≤ ∫ z,192*β*B z+3*L z ∂μ at mean
  rw [integral_add ((bb.int (μ := μ)).const_mul (192*β)) (li.const_mul 3),integral_const_mul,integral_const_mul] at mean
  have charged : (∫ z,retain z*|A z| ∂μ) ≤ P := by
    unfold P
    linarith only [mean,mul_le_mul_of_nonneg_left thermal (by norm_num : (0:ℝ) ≤ 192),totalFast]
  have P0 : 0 ≤ P := by unfold P C; positivity
  have avg : (∫ z,retain z*|A z| ∂μ) ≤ (2*P/η)*(∫ z,retain z ∂μ) := by
    have h := mul_le_mul_of_nonneg_left retained (show 0 ≤ 2*P/η by positivity)
    have eq : (2*P/η)*(η/2) = P := by field_simp
    rw [eq] at h
    exact charged.trans h
  have gain := contour_paid_mass_from_mean (μ := μ) rb absB re0 avg
  have lossB : BM (fun z => 1-|contourOdds (A z)|) :=
    (BM.const 1).sub (framed_odds_bm β0 H U G.continuous_frame.measurable R)
  have expB : BM (fun z => Real.exp (-|A z|)) := ⟨ab.1.abs.neg.exp,1,fun z => by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
  have final := integral_mono (μ := μ) (rb.mul expB).int (wb.mul lossB).int (fun z => by
    have h : retain z ≤ W z := by
      unfold retain
      by_cases hz : z ∈ good
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]; exact w0 z
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [abs_contourOdds_le (A z)]) (w0 z)))
  change (η/2)*Real.exp (-(2*P/η)) ≤ _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left retained (Real.exp_nonneg _)).trans (gain.trans final)

/-- Carry a witnessed payment through the entire physical recut.
The cost is the action of its symmetric difference. No hypothesis
on the earlier weight's invariance under either cut is needed. -/
theorem held_framed_payment_carries_through_recut {β : ℝ} (hβ : 0 ≤ β)
    (H P R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (pH : Disjoint P H) (rH : Disjoint R H)
    (pf : ∀ e : Tile a n, (0,e) ∉ P) (rf : ∀ e : Tile a n, (0,e) ∉ R)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    (∫ z,W z*(1-|contourOdds (A P z)|) ∂μ) ≤
      (∫ z,W z*(1-|contourOdds (A R z)|) ∂μ)+4*(∫ z,|A (P ∆ R) z| ∂μ) := by
  intro μ A
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let pOdds (z : PairedHistory N a n) := |contourOdds (A P z)|
  let rOdds (z : PairedHistory N a n) := |contourOdds (A R z)|
  let c (z : PairedHistory N a n) := |A (P ∆ R) z|
  let loss (z : PairedHistory N a n) := 1-min 1 (Real.exp (-A (P ∆ R) z))
  have ab : BM pOdds := framed_odds_bm hβ H U Um P
  have bb : BM rOdds := framed_odds_bm hβ H U Um R
  have db := bb.sub ab
  obtain ⟨K,hK⟩ := db.2
  have diffB : BM (fun z => |rOdds z-pOdds z|) := ⟨db.1.abs,K,fun z => by simpa only [abs_abs] using hK z⟩
  have cb := held_framed_mask_action_bm hβ H U Um (P ∆ R)
  obtain ⟨T,hT⟩ := cb.2
  have cB : BM c := ⟨cb.1.abs,T,fun z => by simpa only [c,abs_abs] using hT z⟩
  have loss0 (z) : 0 ≤ loss z := sub_nonneg.mpr (min_le_left _ _)
  have lb : BM loss := ⟨measurable_const.sub (measurable_const.min cb.1.neg.exp),1,fun z => by
    rw [abs_of_nonneg (loss0 z)]
    exact sub_le_self _ (le_min zero_le_one (Real.exp_nonneg _))⟩
  have lossLe (z : PairedHistory N a n) : loss z ≤ c z := by
    unfold loss
    rcases le_total (1:ℝ) (Real.exp (-A (P ∆ R) z)) with h|h
    · rw [min_eq_left h,sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      have e := Real.add_one_le_exp (-A (P ∆ R) z)
      change 1-Real.exp (-A (P ∆ R) z) ≤ |A (P ∆ R) z|
      linarith only [e,le_abs_self (A (P ∆ R) z)]
  have transfer := held_framed_mask_odds_change_le_retained_loss hβ H U Um P R pH rH pf rf
    (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) (fun _ => rfl) (fun _ => rfl)
  dsimp only at transfer
  simp only [one_mul] at transfer
  have cost : (∫ z,|rOdds z-pOdds z| ∂μ) ≤ 4*(∫ z,c z ∂μ) := by
    change (∫ z,|pOdds z-rOdds z| ∂μ) ≤ 4*(∫ z,loss z ∂μ) at transfer
    simp_rw [abs_sub_comm (pOdds _)] at transfer
    exact transfer.trans (mul_le_mul_of_nonneg_left (integral_mono lb.int cB.int lossLe) (by norm_num))
  have point (z : PairedHistory N a n) : W z*(1-pOdds z) ≤ W z*(1-rOdds z)+|rOdds z-pOdds z| := by
    have e := mul_le_mul_of_nonneg_left (le_abs_self (rOdds z-pOdds z)) (w0 z)
    have h := mul_le_of_le_one_left (abs_nonneg (rOdds z-pOdds z)) (w1 z)
    linarith only [e,h]
  have ib := (wb.mul ((BM.const 1).sub bb)).int (μ := μ)
  have compare := integral_mono ((wb.mul ((BM.const 1).sub ab)).int (μ := μ)) (ib.add diffB.int) point
  change _ ≤ ∫ z,W z*(1-rOdds z)+|rOdds z-pOdds z| ∂μ at compare
  rw [integral_add ib diffB.int] at compare
  exact compare.trans (add_le_add le_rfl cost)

set_option maxHeartbeats 1300000 in
/-- In the placed Pisot tube, the child supplied by each free
recorded address has a fixed positive payment at every refinement.
Carry this payment into any complete reference cut and charge its
actual relative action on the original histories. -/
theorem pisot_refined_rail_witness_pays_reference_cut
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) {η : ℝ} (η0 : 0 < η) :
    ∃ (δ βmin : ℝ) (depth : ℕ), 0 < δ ∧ 1 ≤ βmin ∧
      ∀ m ≥ depth, ∀ (u v : List Axis) (c : Cover) (extra : Finset Cover),
        let w := u.flatMap (sigma.iter m)
        ∃ (t : Cover) (lim : ℕ), ∀ (n : Side) (N : ℕ), lim ≤ N → N < n.val →
          let J := nativeRailAddresses a n N t (railTubeLinks a r c w v)
          (∀ x ∈ extra, ∀ d : Axis, ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
          ∃ F : HeldShellForest J,
            nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ F.frameSupport ∧
            ∀ x ∈ J, x ∉ F.frameSupport → ∀ (R : Finset (PinnedLink N a n)),
              Disjoint R F.frameSupport → (∀ e : Tile a n, (0,e) ∉ R) →
              ∀ {β : ℝ}, βmin ≤ β → ∀ W : PairedHistory N a n → ℝ, BM W →
                (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
                let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
                let A := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame
                η ≤ (∫ z,W z ∂μ) →
                δ ≤ (∫ z,W z*(1-|contourOdds (A R z)|) ∂μ)+4*(∫ z,|A ({x} ∆ R) z| ∂μ) := by
  classical
  obtain ⟨K,d,place⟩ := pisot_rail_tube_uniform_staple_charge sigma pisot irr lengths a r
  let T := wilsonVacuumLocalThermalConstant a
  let Q := 1152*((K+2:ℕ):ℝ)^4*T
  let βmin := max 1 (960*T/η)
  let δ := (η/2)*Real.exp (-(2*(192*Q+3*(2*max (2*Radial.K) 2))/η))
  have T0 : 0 ≤ T := by
    unfold T wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine ⟨δ,βmin,d,by unfold δ; positivity,le_max_left _ _,fun m hm u v c extra => ?_⟩
  intro w
  obtain ⟨t,lim,placed⟩ := place m hm u v c extra
  refine ⟨t,max lim 3,fun n N big inside => ?_⟩
  obtain ⟨ports,F,rail,thermal⟩ := placed n N ((le_max_left _ _).trans big) inside
  refine ⟨ports,F,rail,fun x hx free R rH r0 β strong W wb w0 w1 => ?_⟩
  intro μ A signal
  have hn : 3 ≤ n.val := ((le_max_right _ _).trans big).trans inside.le
  have hβ := (le_max_left (1:ℝ) (960*T/η)).trans strong
  have β0 := zero_lt_one.trans_le hβ
  have weak : 480*T/β ≤ η/2 := by
    have h := (div_le_iff₀ η0).mp ((le_max_right (1:ℝ) (960*T/η)).trans strong)
    exact (div_le_iff₀ β0).mpr (by nlinarith only [h])
  obtain ⟨⟨past,future⟩,same,heat⟩ := thermal x hx
  let j : Fin N := ⟨x.1.val-1,by omega⟩
  have jv : j.succ = x.1 := Fin.ext (by change x.1.val-1+1 = x.1.val; omega)
  have room : j.val+1 < N := by rw [← Fin.val_succ,jv]; omega
  have clock : j.val+1 = x.1.val := by rw [← Fin.val_succ,jv]
  have Hx : Disjoint ({x} : Finset (PinnedLink N a n)) F.frameSupport :=
    Finset.disjoint_left.mpr fun y hy hh => free ((Finset.mem_singleton.mp hy) ▸ hh)
  have zero (e : Tile a n) : (0,e) ∉ ({x} : Finset (PinnedLink N a n)) := by
    intro h
    have t := congrArg (fun z : PinnedLink N a n => z.1.val) (Finset.mem_singleton.mp h)
    simp only [Fin.val_zero] at t
    omega
  have address : ((j.succ,x.2) : PinnedLink N a n) = x := Prod.ext jv rfl
  have quiet : pinnedCutInteractionsOffMatches F.frameSupport ({x} ∆ {(j.succ,x.2)}) = ∅ := by
    rw [address,symmDiff_self]
    simp [pinnedCutInteractionsOffMatches]
  have paid := held_forest_reference_payment_from_closing_phase hn inside hβ F {x} j room x.2 same quiet
    W wb w0 w1 η0 (Q := Q) (by unfold Q; positivity) signal weak (by rw [clock]; exact heat hβ)
  have carry := held_framed_payment_carries_through_recut β0.le F.frameSupport {x} R F.onFrameSupport.frame
    F.onFrameSupport.continuous_frame.measurable Hx rH zero r0 W wb w0 w1
  exact paid.trans carry

set_option maxHeartbeats 950000 in
/-- A whole sweep can spend each common witness on the histories
still present at that stage. A finite sum of relative recut prices
is charged once, on the same measure and at the same physical clock. -/
theorem native_survival_lt_of_witnessed_reference_payments {β : ℝ} (hβ : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (C : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (low : ∀ k < M, pinnedContourLayers B k ⊆ C k)
    (I : Finset ℕ) (chosen : I ⊆ nativeUneditedLayers H B C M)
    (err : ℕ → ℝ) {η δ : ℝ} :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W k := nativeRepairSurvivor β H B U (fun _ => 1) k
    let A := heldFramedMaskAction β H U
    (∀ k ∈ I, η ≤ (∫ z,W k z ∂μ) →
      δ ≤ (∫ z,W k z*(1-|contourOdds (A (C k \ H) z)|) ∂μ)+err k) →
    1+∑ k ∈ I,err k < δ*(I.card:ℝ) →
    (∫ z,W M z ∂μ) < η := by
  classical
  intro μ W A pay enough
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let mass (k : ℕ) := ∫ z,W k z ∂μ
  let q (k : ℕ) (z : PairedHistory N a n) := |contourOdds (A (nativeFreeLayerCut H B k) z)|
  have bm (k : ℕ) : BM (W k) := native_repair_survivor_bm hβ H B U Um _ (BM.const 1) k
  have qb (k : ℕ) : BM (q k) := framed_odds_bm hβ H U Um (nativeFreeLayerCut H B k)
  have seq (k : ℕ) (z) : W (k+1) z = W k z*q k z := by
    unfold W nativeRepairSurvivor q A
    rw [Finset.prod_range_succ,mul_assoc]
  have w0 (k : ℕ) (z) : 0 ≤ W k z :=
    (native_repair_survivor_range (β := β) H B U _ (fun _ => zero_le_one) k z).1
  have q1 (k : ℕ) (z) : q k z ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have dec : Antitone mass := by
    apply antitone_nat_of_succ_le
    intro k
    exact integral_mono (bm (k+1)).int (bm k).int (fun z => by
      rw [seq]
      exact mul_le_of_le_one_right (w0 k z) (q1 k z))
  have drop (k : ℕ) : (∫ z,W k z*(1-q k z) ∂μ) = mass k-mass (k+1) := by
    simp_rw [mul_sub,mul_one,← seq]
    exact integral_sub (bm k).int (bm (k+1)).int
  have start : mass 0 = 1 := by simp [mass,W,nativeRepairSurvivor]
  have sub : I ⊆ Finset.range M := chosen.trans (Finset.filter_subset _ _)
  by_contra! stays
  have enough' (k : ℕ) (hk : k ∈ I) : δ ≤ (mass k-mass (k+1))+err k := by
    have hk' := chosen hk
    change k ∈ (Finset.range M).filter (fun j => nativeLayerRepair H B C j = ∅) at hk'
    obtain ⟨scope,quiet⟩ := Finset.mem_filter.mp hk'
    have hkM := Finset.mem_range.mp scope
    have eq : nativeFreeLayerCut H B k = C k \ H := Finset.symmDiff_eq_empty.mp
      ((native_free_layer_diff H B C k (low k hkM)).trans quiet)
    have h := pay k hk (stays.trans (dec hkM.le))
    rw [← eq] at h
    change δ ≤ (∫ z,W k z*(1-q k z) ∂μ)+err k at h
    rwa [drop k] at h
  have sum := Finset.sum_le_sum enough'
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at sum
  have d := Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => sub_nonneg.mpr (dec (Nat.le_succ k)))
  have telescope : (∑ k ∈ Finset.range M,(mass k-mass (k+1))) = mass 0-mass M := by
    have h := congrArg Neg.neg (Finset.sum_range_sub mass M)
    rw [← Finset.sum_neg_distrib] at h
    simpa only [neg_sub] using h
  rw [telescope,start] at d
  have m0 : 0 ≤ mass M := integral_nonneg (w0 M)
  nlinarith only [sum,d,m0,enough]

set_option maxHeartbeats 950000 in
/-- Spend the reference payments on the histories still present in a
full native sweep. Each bill is the signed action of the relative
exchange, integrated after summing its plaquette charges. -/
theorem native_survival_lt_of_paid_relative_recuts {β : ℝ} (hβ : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (M : ℕ) (I : Finset ℕ) (chosen : I ⊆ Finset.range M)
    (P : ℕ → Finset (PinnedLink N a n))
    (pH : ∀ k ∈ I, Disjoint (P k) H)
    (pf : ∀ k ∈ I, ∀ e : Tile a n, (0,e) ∉ P k)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M)
    {η δ : ℝ} :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W k := nativeRepairSurvivor β H B U (fun _ => 1) k
    let A := heldFramedMaskAction β H U
    let L k := nativeFreeLayerCut H B k
    (∀ k ∈ I, η ≤ (∫ z,W k z ∂μ) →
      δ ≤ ∫ z,W k z*(1-|contourOdds (A (P k) z)|) ∂μ) →
    1+4*(∑ k ∈ I, ∫ z,|A (P k ∆ L k) z| ∂μ) < δ*(I.card:ℝ) →
    (∫ z,W M z ∂μ) < η := by
  classical
  intro μ W A L paid enough
  let C := pinnedContourLayers B
  let err k := 4*(∫ z,|A (P k ∆ L k) z| ∂μ)
  have same (k : ℕ) : nativeLayerRepair H B C k = ∅ := by
    simp [C,nativeLayerRepair]
  have retained : I ⊆ nativeUneditedLayers H B C M := fun k hk =>
    Finset.mem_filter.mpr ⟨chosen hk,same k⟩
  refine native_survival_lt_of_witnessed_reference_payments hβ H B U Um C M
    (fun _ _ => Finset.Subset.rfl) I retained err (δ := δ) ?_ ?_
  · intro k hk live
    have before := Finset.mem_range.mp (chosen hk)
    have fixed (e : Tile a n) : (0,e) ∉ L k := fun h =>
      safe e (pinned_contour_layers_mono B before.le (Finset.mem_sdiff.mp h).1)
    have dis : Disjoint (L k) H :=
      Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
    have bw := native_repair_survivor_bm hβ H B U Um (fun _ => 1) (BM.const 1) k
    have nonneg (z) : 0 ≤ W k z :=
      (native_repair_survivor_range (β := β) H B U _ (fun _ => zero_le_one) k z).1
    have unit (z) : W k z ≤ 1 :=
      (native_repair_survivor_range (β := β) H B U _ (fun _ => zero_le_one) k z).2
    exact (paid k hk live).trans
      (held_framed_payment_carries_through_recut hβ H (P k) (L k) U Um
        (pH k hk) dis (pf k hk) fixed (W k) bw nonneg unit)
  · simpa only [err,← Finset.mul_sum] using enough

set_option maxHeartbeats 1050000 in
/-- Spend dated returns in the forest that defines the full sweep.
The native staple gives the reference payment, and the only
transfer cost is the relative exchange on the same histories. -/
theorem native_survival_lt_of_dated_witnesses
    (hn : 3 ≤ n.val) (inside : N < n.val) {β η Q : ℝ}
    (hβ : 1 ≤ β) (η0 : 0 < η) (Q0 : 0 ≤ Q)
    (weak : 480*wilsonVacuumLocalThermalConstant a/β ≤ η/2)
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (B : Finset (PinnedLink N a n)) (M : ℕ) (I : Finset ℕ) (chosen : I ⊆ Finset.range M)
    (witness : ℕ → PinnedLink N a n)
    (dated : ∀ k ∈ I, let v := witness k
      v ∉ F.frameSupport ∧ (0 < v.1.val ∧ v.1.val < N) ∧
      F.onFrameSupport.rootVertex v.2.1 = F.onFrameSupport.rootVertex (forward a v.2.1 v.2.2) ∧
      β*(∫ z,F.onFrameSupport.nativeStapleClosingBill v.1.val v.2 z
        ∂wilsonStationaryPairPathLaw β N) ≤ Q)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers B M) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let A := heldFramedMaskAction β H U
    let δ := (η/2)*Real.exp (-(2*(192*Q+3*(2*max (2*Radial.K) 2))/η))
    1+4*(∑ k ∈ I, ∫ z,|A ({witness k} ∆ nativeFreeLayerCut H B k) z| ∂μ) < δ*(I.card:ℝ) →
    (∫ z,nativeRepairSurvivor β H B U (fun _ => 1) M z ∂μ) < η := by
  classical
  intro μ H U A δ budget
  have hβ0 := zero_le_one.trans hβ
  let Um := F.onFrameSupport.continuous_frame.measurable
  have dis (k : ℕ) (hk : k ∈ I) : Disjoint ({witness k} : Finset _) H :=
    Finset.disjoint_left.mpr fun x hx hh => (dated k hk).1 ((Finset.mem_singleton.mp hx) ▸ hh)
  have parent (k : ℕ) (hk : k ∈ I) (e : Tile a n) :
      (0,e) ∉ ({witness k} : Finset _) := by
    intro h
    have eq := congrArg (fun v : PinnedLink N a n => v.1.val) (Finset.mem_singleton.mp h)
    exact (Nat.ne_of_gt (dated k hk).2.1.1) eq.symm
  refine native_survival_lt_of_paid_relative_recuts hβ0 H B U Um M I chosen
    (fun k => {witness k}) dis parent safe (δ := δ) ?_ budget
  intro k hk live
  obtain ⟨_,⟨past,future⟩,root,thermal⟩ := dated k hk
  let v := witness k
  let j : Fin N := ⟨v.1.val-1,by omega⟩
  have time : j.val+1 = v.1.val := by
    change v.1.val-1+1 = v.1.val
    dsimp only [v]
    omega
  have addr : ((j.succ,v.2) : PinnedLink N a n) = v := Prod.ext (Fin.ext time) rfl
  let W := nativeRepairSurvivor β H B U (fun _ => 1) k
  have wb := native_repair_survivor_bm hβ0 H B U Um (fun _ => 1) (BM.const 1) k
  have nonneg (z) : 0 ≤ W z :=
    (native_repair_survivor_range (β := β) H B U _ (fun _ => zero_le_one) k z).1
  have unit (z) : W z ≤ 1 :=
    (native_repair_survivor_range (β := β) H B U _ (fun _ => zero_le_one) k z).2
  exact held_forest_reference_payment_from_closing_phase hn inside hβ F {v} j
    (by rw [time]; exact future) v.2 root (by rw [addr]; simp [pinnedCutInteractionsOffMatches])
    W wb nonneg unit η0 Q0 live weak (by rw [time]; exact thermal)

set_option maxHeartbeats 950000 in
/-- A surviving physical read supplies a free address itself.
If the entire terminal core is held, its two resolved reads agree
and the original connected covariance vanishes. -/
theorem refined_wilson_nonzero_covariance_has_free_read
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (padEnd : ∀ e : Tile a nf, (0,e) ∉ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D)
    {β : ℝ} (hβ : 0 ≤ β) (signal : refinedWilsonCovariance β sigma m t b nf Nf s u f g ≠ 0) :
    ∃ x ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D, x ∉ K.frameSupport := by
  classical
  let H := K.frameSupport
  let U := K.onFrameSupport.frame
  let Z := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
  let F := refinedWilsonPairReadout (nf := nf) (Nf := Nf) sigma m t b s u f g
  by_contra! all
  have empty : Z \ H ⊆ ∅ := by
    intro x hx
    obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hx
    exact (off (all x on)).elim
  have vanishes (z : PairedHistory Nf a nf) : F z = 0 := by
    have none := refined_wilson_readout_odd_on_native_forest_cut sigma m t b direction nf Nf hn
      s u S D srcChart endChart recordSrc recordEnd f g fLocal gLocal fInv gInv K ∅
      (by simp) (fun _ => Finset.notMem_empty _) padEnd (by simp) empty z
    change F (exchangeHeldFramedLinks H U ∅ z) = -F z at none
    have idem := exchange_held_framed_links_symmDiff H U ∅ ∅ (by simp) (by simp) z
    have inv := exchange_held_framed_links_involutive H U ∅ (by simp) z
    have eq : exchangeHeldFramedLinks H U ∅ z = z := by
      rw [symmDiff_self] at idem
      exact idem.symm.trans inv
    rw [eq] at none
    linarith only [none]
  have cov := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ z,F z ∂wilsonStationaryPairPathLaw β Nf) = _ at cov
  simp_rw [vanishes,integral_zero] at cov
  exact signal (by linarith only [cov])

/-- Each stage in a surviving complete sweep requires a marked
address. Sparse repair marks alone cannot supply a positive density
of stages. This bound uses the action of the original complete cuts. -/
theorem native_marked_cut_count_of_nonzero_odds {β : ℝ}
    {H G : Finset (PinnedLink N a n)} {M : ℕ}
    (U : ShellInteriorField H → Thread SUtwo a n)
    (R P : Fin M → Finset (PinnedLink N a n)) (fit : ∀ k, P k ⊆ G)
    (apart : ∀ j k, j ≠ k → Disjoint (P j) (P k))
    (mono : ∀ k, pinnedCutInteractionsOffMatches (H ∪ P k) (R k) = ∅)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (nonzero : (∫ z,∏ k : Fin M, |contourOdds (heldFramedMaskAction β H U (R k) z)|
      ∂wilsonStationaryPairPathLaw β N) ≠ 0) : M ≤ G.card := by
  classical
  have mark (k : Fin M) : 0 < (P k).card := by
    apply Finset.card_pos.mpr
    by_contra! off
    have no : pinnedCutInteractionsOffMatches H (R k) = ∅ := by
      simpa only [off,Finset.union_empty] using mono k
    have zero (z : PairedHistory N a n) : heldFramedMaskAction β H U (R k) z = 0 := by
      let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      have e := pinned_contour_action_eq_of_off_tree_parity β q.1 q.2 H (R k) ∅
        (matched z) (by
          change pinnedCutInteractionsOffMatches H (R k ∆ ⊥) = ∅
          rwa [symmDiff_bot])
      change heldFramedMaskAction β H U (R k) z = pinnedContourLogAction β q.1 q.2 ∅ at e
      simpa [pinnedContourLogAction,pinnedCutInteractions] using e
    have h (z : PairedHistory N a n) :
        (∏ i : Fin M, |contourOdds (heldFramedMaskAction β H U (R i) z)|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero z,contourOdds])
    exact nonzero (by simp only [h,integral_zero])
  have dis : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint P :=
    fun j _ k _ ne => apart j k ne
  have sub : (Finset.univ : Finset (Fin M)).biUnion P ⊆ G := by
    intro x hx
    obtain ⟨k,_,h⟩ := Finset.mem_biUnion.mp hx
    exact fit k h
  have count : M ≤ ∑ k : Fin M,(P k).card := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (f := fun _ => (1:ℕ)) (g := fun k => (P k).card) (fun k _ => Nat.succ_le_of_lt (mark k))
    simpa using h
  rw [← Finset.card_biUnion dis] at count
  exact count.trans (Finset.card_le_card sub)


set_option maxHeartbeats 1400000 in
/-- The marked first-arrival cuts exchange the actual terminal read
and keep the source. Their original Wilson odds enter the covariance
bound, with a disjoint set of charged addresses for each ambient cut. -/
theorem refined_wilson_covariance_le_marked_arrival_product
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (M : ℕ) (G : Finset (PinnedLink Nf a nf)) {β : ℝ} (hβ : 0 ≤ β) :
    let H := K.frameSupport
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Fixed := Source ∪ H ∪ Finset.univ.image (fun e : Tile a nf => ((0 : Fin (Nf+1)),e)) ∪
      Finset.univ.image (fun e : Tile a nf => (Fin.last Nf,e))
    (∀ e : Tile a nf, (0,e) ∉ Target) →
    (∀ d < 2*M, ∀ x ∈ Fixed, ¬ PinnedMarkedReach H (Target \ H) G d x) →
    ∃ (R P : Fin M → Finset (PinnedLink Nf a nf)),
      (∀ k, Target \ H ⊆ R k ∧ Disjoint (R k) Fixed ∧ P k ⊆ G \ H ∧
        pinnedCutInteractionsOffMatches (H ∪ P k) (R k) = ∅) ∧
      (∀ j k, j ≠ k → Disjoint (P j) (P k)) ∧
      (refinedWilsonCovariance β sigma m t b nf Nf s u f g ≠ 0 → M ≤ (G \ H).card) ∧
      let A := heldFramedMaskAction β H K.onFrameSupport.frame
      let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
      |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
        (Df*Dg)/2*(∫ z,∏ k : Fin M, |contourOdds (A (R k) z)| ∂μ) := by
  classical
  intro H Source Target Fixed padEnd gap
  let U := K.onFrameSupport.frame
  let Um := K.onFrameSupport.continuous_frame.measurable
  obtain ⟨R,P,_,shape,apart,ordered⟩ := pinned_marked_reach_builds_exterior_monochromatic_separators
    H (Target \ H) Fixed G M gap
  let A := heldFramedMaskAction β H K.onFrameSupport.frame
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  refine ⟨R,P,shape,apart,?_⟩
  let B (k : ℕ) := if hk : k < M then R ⟨k,hk⟩ else ∅
  let F := refinedWilsonPairReadout (nf := nf) (Nf := Nf) sigma m t b s u f g
  have Fb := refined_wilson_pair_readout_bm (nf := nf) (Nf := Nf) sigma m t b s u f g fb gb
  have free (k : Fin M) : Disjoint (R k) H := Finset.disjoint_left.mpr fun x hx hH =>
    Finset.disjoint_left.mp (shape k).2.1 hx
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hH)))
  have safe (k : Fin M) (e : Tile a nf) : (0,e) ∉ R k := fun h =>
    Finset.disjoint_left.mp (shape k).2.1 h (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)))
  have keeps (k : Fin M) : Disjoint (R k) Source := Finset.disjoint_left.mpr fun x hx hS =>
    Finset.disjoint_left.mp (shape k).2.1 hx
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hS)))
  have state (k : ℕ) (hk : k < M) : B k = R ⟨k,hk⟩ := dif_pos hk
  have earlier (i k : ℕ) (hi : i < k) (hk : k < M) (z : PairedHistory Nf a nf) :
      A (B i) (exchangeHeldFramedLinks H U (B k) z) = A (B i) z := by
    rw [state i (hi.trans hk),state k hk]
    let I : Fin M := ⟨i,hi.trans hk⟩
    let J : Fin M := ⟨k,hk⟩
    let v := U ((joinStationaryShell H).symm z).1
    let q := repaintPairedHistory v⁻¹ z
    let y := exchangeHeldFramedLinks H U (R J) z
    have gauge : U ((joinStationaryShell H).symm y).1 = v :=
      exchange_held_framed_links_frame H U (R J) z
    have move : repaintPairedHistory v⁻¹ y = (q.1,exchangePinnedHistory (R J) q.2) :=
      exchange_held_framed_links_in_frame H U (R J) (free J) z
    have legit : Disjoint (R J) (pinnedDisagreement Nf q.1) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨j,e⟩ h hd
      have atPin : j = 0 := (Finset.mem_filter.mp hd).2.1
      exact safe J e (atPin ▸ h)
    change pinnedContourLogAction β (repaintPairedHistory (U ((joinStationaryShell H).symm y).1)⁻¹ y).1
      (repaintPairedHistory (U ((joinStationaryShell H).symm y).1)⁻¹ y).2 (R I) = _
    rw [gauge,move]
    exact pinned_contour_action_fixed_by_off_matches_cover β q.1 q.2 H (R I) (R J) legit
      (fun e h => K.frameSupport_agrees z e h) (ordered I J hi)
  have odd (k : ℕ) (hk : k < M) (z : PairedHistory Nf a nf) :
      F (exchangeHeldFramedLinks H U (B k) z) = -F z := by
    rw [state k hk]
    exact refined_wilson_readout_odd_on_native_forest_cut sigma m t b direction nf Nf hn s u S D
      srcChart endChart recordSrc recordEnd f g fLocal gLocal fInv gInv K _ (free ⟨k,hk⟩)
      (safe ⟨k,hk⟩) padEnd (keeps ⟨k,hk⟩) (shape ⟨k,hk⟩).1 z
  have cap (z : PairedHistory Nf a nf) : |F z| ≤ Df*Dg := by
    dsimp only [F,refinedWilsonPairReadout]
    rw [abs_mul]
    exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
  have paid := wilson_stationary_ordered_odd_read_survival hβ M (A ∘ B)
    (fun k => exchangeHeldFramedLinks H U (B k))
    (fun k _ => (held_framed_mask_action_bm hβ H U Um (B k)).1)
    (fun k _ => exchange_held_framed_links_preserving hβ H U Um (B k))
    (fun k hk => exchange_held_framed_links_involutive H U (B k) (by
      rw [state k hk]; exact free ⟨k,hk⟩))
    (fun k hk z => by
      change wilsonHistoryDensity _ _ _ = Real.exp (-A (B k) z)*_
      rw [state k hk]
      exact held_framed_mask_density hβ H U (R ⟨k,hk⟩) (free ⟨k,hk⟩) (safe ⟨k,hk⟩) z)
    earlier F Fb odd cap
  have prod (z : PairedHistory Nf a nf) : (∏ k ∈ Finset.range M,|contourOdds (A (B k) z)|) =
      ∏ k : Fin M, |contourOdds (A (R k) z)| := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => |contourOdds (A (B k) z)|) M]
    exact Finset.prod_congr rfl (fun k _ => by rw [state k k.isLt])
  change |∫ z,F z ∂μ| ≤ _ at paid
  have cov := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ z,F z ∂μ) = _ at cov
  simp only [Function.comp_def,prod] at paid
  rw [cov,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at paid
  have covariance : |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ z,∏ k : Fin M, |contourOdds (A (R k) z)| ∂μ) := by
    linarith only [paid]
  refine ⟨?_,covariance⟩
  intro signal
  apply native_marked_cut_count_of_nonzero_odds U R P (fun k => (shape k).2.2.1) apart
    (fun k => (shape k).2.2.2) (fun z x hx => K.frameSupport_agrees z x hx)
  intro zero
  change (∫ z,∏ k : Fin M, |contourOdds (A (R k) z)| ∂μ) = 0 at zero
  rw [zero,mul_zero,abs_nonpos_iff] at covariance
  exact signal covariance


end
end Foundations.Substitutions.WilsonTick
