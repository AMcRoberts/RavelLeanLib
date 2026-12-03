import Foundations.Substitutions.Dynamics.BlindOverlapGrammar
import Foundations.Substitutions.Dynamics.SubstGuardedGraph

/-!
# The integers needed by a blind overlap test

Every finite endpoint configuration has an order-equivalent integer rank
packet in a known finite range. The packet is enumerated BEFORE selecting
lengths, beta, images, or an incidence matrix. Its mask retains all indexed
overlapping pairs, including those which later become coincidences.

This supplies the missing order/geometry bridge for `BlindOverlapGrammar`.
It is a local generator, not a count of NC sources: global source equations,
closed recurrence, and source ownership must still be imposed on assemblies.
-/

namespace PisotSpec.BlindIntegerOverlap

open Classical
noncomputable section

section Rank
variable {E : Type*} [Fintype E]

def values (f : E → ℝ) : Finset ℝ := Finset.univ.image f
def rank (f : E → ℝ) (i : E) : ℕ := ((values f).filter fun v => v < f i).card

theorem value_mem (f : E → ℝ) (i : E) : f i ∈ values f :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem rank_mono (f : E → ℝ) {i j : E} (h : f i ≤ f j) : rank f i ≤ rank f j := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hv, hi⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hv, hi.trans_le h⟩

theorem rank_strict (f : E → ℝ) {i j : E} (h : f i < f j) : rank f i < rank f j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨hv, hi⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv, hi.trans h⟩
  · intro equal
    have mem : f i ∈ (values f).filter (fun v => v < f j) :=
      Finset.mem_filter.mpr ⟨value_mem f i, h⟩
    rw [← equal] at mem
    exact (lt_irrefl (f i)) (Finset.mem_filter.mp mem).2

theorem rank_lt_iff (f : E → ℝ) (i j : E) : rank f i < rank f j ↔ f i < f j := by
  refine ⟨?_, rank_strict f⟩
  intro h
  by_contra hn
  have := rank_mono f (le_of_not_gt hn)
  omega

theorem rank_eq_iff (f : E → ℝ) (i j : E) : rank f i = rank f j ↔ f i = f j := by
  constructor
  · intro h
    rcases lt_trichotomy (f i) (f j) with hi | hi | hi
    · have := rank_strict f hi; omega
    · exact hi
    · have := rank_strict f hi; omega
  · intro h
    simp only [rank, h]

/-- Equal endpoints share a rank; strict endpoint comparisons are reflected.
Every rank is strictly below the number of indexed endpoints. -/
theorem rank_bound (f : E → ℝ) (i : E) : rank f i < Fintype.card E := by
  have hs : (values f).filter (fun v => v < f i) ⊂ values f := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro equal
    have mem := value_mem f i
    rw [← equal] at mem
    exact (lt_irrefl (f i)) (Finset.mem_filter.mp mem).2
  have hl := Finset.card_lt_card hs
  have hc : (values f).card ≤ Fintype.card E := by
    simpa [values] using Finset.card_image_le (s := Finset.univ) (f := f)
  exact hl.trans_le hc

end Rank

abbrev Endpoints (r s : ℕ) := Fin (r + 1) ⊕ Fin (s + 1)

/-- The complete source-independent domain of integer comparison packets. -/
def allPackets (r s : ℕ) : Finset (Endpoints r s → ℕ) :=
  Fintype.piFinset fun _ => Finset.range ((r + 1) + (s + 1))

theorem ranks_mem_allPackets {r s : ℕ} (f : Endpoints r s → ℝ) :
    rank f ∈ allPackets r s := by
  simp only [allPackets, Fintype.mem_piFinset, Finset.mem_range]
  intro i
  simpa using rank_bound f i

/-- A mask is a set of OCCURRENCE INDEX PAIRS, not a set of target labels.
Distinct occurrences cannot disappear by having the same labelled target. -/
def mask {r s : ℕ} (packet : Endpoints r s → ℕ) : Finset (Fin r × Fin s) :=
  Finset.univ.filter fun jk =>
    packet (.inl jk.1.castSucc) < packet (.inr jk.2.succ) ∧
    packet (.inr jk.2.castSucc) < packet (.inl jk.1.succ)

theorem mem_mask {r s : ℕ} (packet : Endpoints r s → ℕ) (j : Fin r) (k : Fin s) :
    (j,k) ∈ mask packet ↔
      packet (.inl j.castSucc) < packet (.inr k.succ) ∧
      packet (.inr k.castSucc) < packet (.inl j.succ) := by simp [mask]

/-- Exact completeness for every indexed interval pair and arbitrary image
sizes. This theorem is not restricted to binary images. -/
theorem rank_mask_iff {r s : ℕ} (f : Endpoints r s → ℝ) (j : Fin r) (k : Fin s) :
    (j,k) ∈ mask (rank f) ↔
      f (.inl j.castSucc) < f (.inr k.succ) ∧
      f (.inr k.castSucc) < f (.inl j.succ) := by
  rw [mem_mask, rank_lt_iff, rank_lt_iff]

/-- Numeric realization of a packet, for the local endpoint-order problem.
Global repeated-letter length constraints remain additional shared guards. -/
theorem integer_mask_iff {r s : ℕ} (packet : Endpoints r s → ℕ) (j : Fin r) (k : Fin s) :
    (j,k) ∈ mask packet ↔
      (packet (.inl j.castSucc) : ℝ) < (packet (.inr k.succ) : ℝ) ∧
      (packet (.inr k.castSucc) : ℝ) < (packet (.inl j.succ) : ℝ) := by
  rw [mem_mask]
  norm_cast

def Ordered {r s : ℕ} (packet : Endpoints r s → ℕ) : Prop :=
  StrictMono (fun i : Fin (r + 1) => packet (.inl i)) ∧
  StrictMono (fun i : Fin (s + 1) => packet (.inr i))

def WholeOverlap {r s : ℕ} (packet : Endpoints r s → ℕ) : Prop :=
  packet (.inl 0) < packet (.inr (Fin.last s)) ∧
  packet (.inr 0) < packet (.inl (Fin.last r))

def packets (r s : ℕ) : Finset (Endpoints r s → ℕ) :=
  (allPackets r s).filter fun p => Ordered p ∧ WholeOverlap p

theorem ranks_ordered {r s : ℕ} (X : Fin (r + 1) → ℝ) (Y : Fin (s + 1) → ℝ)
    (hX : StrictMono X) (hY : StrictMono Y) : Ordered (rank (Sum.elim X Y)) := by
  constructor
  · intro i j h
    exact (rank_lt_iff _ _ _).mpr (hX h)
  · intro i j h
    exact (rank_lt_iff _ _ _).mpr (hY h)

theorem ranks_mem_packets {r s : ℕ} (X : Fin (r + 1) → ℝ) (Y : Fin (s + 1) → ℝ)
    (hX : StrictMono X) (hY : StrictMono Y)
    (left : X 0 < Y (Fin.last s)) (right : Y 0 < X (Fin.last r)) :
    rank (Sum.elim X Y) ∈ packets r s := by
  refine Finset.mem_filter.mpr ⟨ranks_mem_allPackets _, ranks_ordered X Y hX hY, ?_⟩
  exact ⟨(rank_lt_iff _ _ _).mpr left, (rank_lt_iff _ _ _).mpr right⟩

variable {n : ℕ}

def wordEndpoints (ell : Fin n → ℝ) (u v : List (Fin n)) (offset : ℝ) :
    Endpoints u.length v.length → ℝ :=
  Sum.elim (fun j => Subst.pos ell u j.val) (fun k => offset + Subst.pos ell v k.val)

/-- The actual overlap predicate is exactly the blind integer-mask
predicate. No matrix, characteristic polynomial, or factor test is used. -/
theorem word_overlap_rank_iff (ell : Fin n → ℝ) (u v : List (Fin n)) (offset : ℝ)
    (j : Fin u.length) (k : Fin v.length) :
    Subst.IsOverlap ell (u[j.val], v[k.val], offset + Subst.pos ell v k.val - Subst.pos ell u j.val) ↔
      (j,k) ∈ mask (rank (wordEndpoints ell u v offset)) := by
  rw [rank_mask_iff]
  simp only [wordEndpoints, Sum.elim_inl, Sum.elim_inr, Fin.val_castSucc, Fin.val_succ]
  rw [Subst.pos_succ ell u j.val j.isLt, Subst.pos_succ ell v k.val k.isLt]
  change (_ < ell u[j.val] ∧ -ell v[k.val] < _) ↔ _
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- The complete indexed child relation used by the census is recovered
from the integer packet. Thus a future generator can branch on the packet
and retain the geometric/source constraints, instead of requiring M first. -/
theorem childW_iff_integer_mask (beta : ℝ) (ell : Fin n → ℝ) (o c : Subst.Overlap n)
    (u v : List (Fin n)) :
    SubstGraph.ChildW beta ell o c u v ↔
      ∃ j : Fin u.length, ∃ k : Fin v.length,
        (j,k) ∈ mask (rank (wordEndpoints ell u v (beta * o.2.2))) ∧
        c = (u[j.val], v[k.val], beta * o.2.2 + Subst.pos ell v k.val - Subst.pos ell u j.val) := by
  constructor
  · rintro ⟨j,k,hj,hk,rfl,overlap⟩
    exact ⟨⟨j,hj⟩,⟨k,hk⟩,(word_overlap_rank_iff ell u v _ ⟨j,hj⟩ ⟨k,hk⟩).mp overlap,rfl⟩
  · rintro ⟨j,k,hmask,rfl⟩
    exact ⟨j.val,k.val,j.isLt,k.isLt,rfl,(word_overlap_rank_iff ell u v _ j k).mpr hmask⟩

/-- Every actual nonempty word-overlap is present in the finite packet
generator, and its packet preserves ALL indexed children simultaneously. -/
theorem word_packet_generated (ell : Fin n → ℝ) (positive : ∀ a, 0 < ell a)
    (u v : List (Fin n)) (offset : ℝ)
    (left : 0 < offset + Subst.len ell v) (right : offset < Subst.len ell u) :
    rank (wordEndpoints ell u v offset) ∈ packets u.length v.length := by
  apply ranks_mem_packets
  · intro i j h
    exact Subst.pos_strictMono ell positive u h (by omega)
  · intro i j h
    have hp := Subst.pos_strictMono ell positive v h (by omega)
    dsimp
    linarith
  · simpa [Subst.pos_zero, Subst.pos_length] using left
  · simpa [Subst.pos_zero, Subst.pos_length] using right

/-- The predicate retained by the blind generator until lengths and source
consistency are solved. It is a finite list of comparisons, not a chosen
substitution or matrix. -/
def Realizes {r s : ℕ} (packet : Endpoints r s → ℕ) (f : Endpoints r s → ℝ) : Prop :=
  ∀ i j, packet i < packet j ↔ f i < f j

theorem rank_realizes {r s : ℕ} (f : Endpoints r s → ℝ) : Realizes (rank f) f := rank_lt_iff f

/-- Equality is preserved too: common cuts are never silently turned into
two one-sided cuts by the integer encoding. -/
theorem realizes_eq_iff {r s : ℕ} {packet : Endpoints r s → ℕ} {f : Endpoints r s → ℝ}
    (realizes : Realizes packet f) (i j : Endpoints r s) : packet i = packet j ↔ f i = f j := by
  constructor
  · intro equal
    by_contra different
    rcases lt_or_gt_of_ne different with h | h
    · have hh := (realizes i j).mpr h
      omega
    · have hh := (realizes j i).mpr h
      omega
  · intro equal
    by_contra different
    rcases lt_or_gt_of_ne different with h | h
    · have hh := (realizes i j).mp h
      rw [equal] at hh
      exact (lt_irrefl _) hh
    · have hh := (realizes j i).mp h
      rw [equal] at hh
      exact (lt_irrefl _) hh

theorem integer_realizes {r s : ℕ} (packet : Endpoints r s → ℕ) :
    Realizes packet (fun i => (packet i : ℝ)) := by
  intro i j
  change packet i < packet j ↔ (packet i : ℝ) < (packet j : ℝ)
  norm_cast

/-- Soundness for a packet chosen BEFORE the source. Its order guard is
enough to recover the exact ChildW relation once a source realizes it. -/
theorem childW_iff_guarded_packet (beta : ℝ) (ell : Fin n → ℝ) (o c : Subst.Overlap n)
    (u v : List (Fin n)) (packet : Endpoints u.length v.length → ℕ)
    (realizes : Realizes packet (wordEndpoints ell u v (beta * o.2.2))) :
    SubstGraph.ChildW beta ell o c u v ↔
      ∃ j : Fin u.length, ∃ k : Fin v.length,
        (j,k) ∈ mask packet ∧
        c = (u[j.val], v[k.val], beta * o.2.2 + Subst.pos ell v k.val - Subst.pos ell u j.val) := by
  have same : ∀ j : Fin u.length, ∀ k : Fin v.length,
      (j,k) ∈ mask packet ↔ (j,k) ∈ mask (rank (wordEndpoints ell u v (beta * o.2.2))) := by
    intro j k
    rw [mem_mask, rank_mask_iff, realizes, realizes]
  rw [childW_iff_integer_mask]
  simp_rw [same]

theorem mask_unique_of_realizes {r s : ℕ} (p q : Endpoints r s → ℕ) (f : Endpoints r s → ℝ)
    (hp : Realizes p f) (hq : Realizes q f) : mask p = mask q := by
  ext jk
  rcases jk with ⟨j,k⟩
  rw [mem_mask, mem_mask, hp, hp, hq, hq]

/-- Introducing an existential integer packet does not change a property
of the full child mask. This is the projection required for SOURCE counts:
multiple integer presentations cannot be counted as multiple sources. -/
theorem packet_projection {r s : ℕ} (X : Fin (r + 1) → ℝ) (Y : Fin (s + 1) → ℝ)
    (hX : StrictMono X) (hY : StrictMono Y)
    (left : X 0 < Y (Fin.last s)) (right : Y 0 < X (Fin.last r))
    (P : Finset (Fin r × Fin s) → Prop) :
    (∃ p ∈ packets r s, Realizes p (Sum.elim X Y) ∧ P (mask p)) ↔
      P (mask (rank (Sum.elim X Y))) := by
  constructor
  · rintro ⟨p,_,hp,hP⟩
    rw [mask_unique_of_realizes p _ _ hp (rank_realizes _)] at hP
    exact hP
  · intro hP
    exact ⟨_, ranks_mem_packets X Y hX hY left right, rank_realizes _, hP⟩

/-- Canonical local outcomes are the full indexed masks. Their multiple
integer presentations are retained separately below; these are not counts
of NC sources, source owners, or global realizations. -/
def masks (r s : ℕ) : Finset (Finset (Fin r × Fin s)) := (packets r s).image mask

def presentations {r s : ℕ} (outcome : Finset (Fin r × Fin s)) :
    Finset (Endpoints r s → ℕ) := (packets r s).filter fun p => mask p = outcome

theorem presentation_multiplicity (r s : ℕ) :
    (∑ outcome ∈ masks r s, (presentations outcome).card) = (packets r s).card := by
  simpa [masks, presentations] using BlindOverlapGrammar.discovery_multiplicity_conserved
    (packets r s) (fun p => mask p) (fun _ => 1)

theorem word_mask_generated (ell : Fin n → ℝ) (positive : ∀ a, 0 < ell a)
    (u v : List (Fin n)) (offset : ℝ)
    (left : 0 < offset + Subst.len ell v) (right : offset < Subst.len ell u) :
    mask (rank (wordEndpoints ell u v offset)) ∈ masks u.length v.length :=
  Finset.mem_image.mpr ⟨_, word_packet_generated ell positive u v offset left right, rfl⟩

/-- Generated ordered packets are realizable as positive locally subdivided
intervals. Repeated-letter lengths across different packets are deliberately
not assumed here; they remain shared global constraints. -/
theorem generated_packet_locally_realizable {r s : ℕ} (packet : Endpoints r s → ℕ)
    (member : packet ∈ packets r s) :
    ∃ X : Fin (r + 1) → ℝ, ∃ Y : Fin (s + 1) → ℝ,
      StrictMono X ∧ StrictMono Y ∧ X 0 < Y (Fin.last s) ∧ Y 0 < X (Fin.last r) ∧
      Realizes packet (Sum.elim X Y) := by
  obtain ⟨_, ⟨hX,hY⟩,hleft,hright⟩ := Finset.mem_filter.mp member
  refine ⟨fun i => (packet (.inl i) : ℝ), fun j => (packet (.inr j) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    change (packet (.inl i) : ℝ) < (packet (.inl j) : ℝ)
    have hi : packet (.inl i) < packet (.inl j) := hX h
    exact_mod_cast hi
  · intro i j h
    change (packet (.inr i) : ℝ) < (packet (.inr j) : ℝ)
    have hi : packet (.inr i) < packet (.inr j) := hY h
    exact_mod_cast hi
  · change (packet (.inl 0) : ℝ) < (packet (.inr (Fin.last s)) : ℝ)
    exact_mod_cast hleft
  · change (packet (.inr 0) : ℝ) < (packet (.inl (Fin.last r)) : ℝ)
    exact_mod_cast hright
  · intro i j
    cases i <;> cases j <;> simp

end
end PisotSpec.BlindIntegerOverlap
