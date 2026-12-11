import Foundations.Substitutions.Geometry.AmbientCount
import Foundations.Substitutions.Geometry.ModelSubdivision

/-! # The covering count does not decrease under inflation

Given a `Presentation` (the order of children inside a supertile), every closed prism `(q, b)`
covering the origin of `x = (z, s)` has a child prism `(A q - dq e, letter e)` covering the origin
of `inflate x = (Φ z, λ s)`.  Distinct prisms have distinct children unless `z` lies in the bad set
(where two distinct incoming branches of the same tile overlap).  Hence
`cC x ≤ cC (inflate x)` off the bad set. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling
namespace Presentation
variable {S} (P : S.Presentation)

/-- **Closed child containment**: the child intervals cover the closed inflated parent. -/
theorem exists_child_containing_closed (r : ℝ × B) {t : ℝ} (h0 : S.lam * r.1 ≤ t)
    (h1 : t ≤ S.lam * r.1 + S.lam * S.w r.2) :
    ∃ i, ∃ h : i < (P.word r.2).length, S.lam * r.1 + P.prefixLen r.2 i ≤ t ∧
      t ≤ S.lam * r.1 + P.prefixLen r.2 (i + 1) := by
  rcases lt_or_eq_of_le h1 with hlt | heq
  · obtain ⟨i, h, hmem⟩ := P.exists_child_containing r h0 hlt
    refine ⟨i, h, hmem.1, ?_⟩
    have := hmem.2
    simp only [child] at this
    rw [P.prefixLen_succ r.2 i h]
    linarith
  · have hlen : 0 < (P.word r.2).length := by
      rcases Nat.eq_zero_or_pos (P.word r.2).length with hl | hl
      · exfalso
        have := P.prefixLen_length r.2
        rw [hl, P.prefixLen_zero] at this
        have hw := S.w_pos r.2
        have hlam : 0 < S.lam := by linarith [S.lam_gt]
        nlinarith
      · exact hl
    refine ⟨(P.word r.2).length - 1, by omega, ?_, ?_⟩
    · rw [heq]
      have := P.prefixLen_le_total r.2 ((P.word r.2).length - 1)
      linarith
    · rw [show (P.word r.2).length - 1 + 1 = (P.word r.2).length by omega,
        P.prefixLen_length]
      rw [heq]

include P

/-- The edge chosen for a prism covering the origin. -/
theorem exists_edge (x : T × ℝ) (p : Q × B) (hp : p ∈ S.prismC x) :
    ∃ e : E, S.parent e = p.2 ∧
      S.lam * (x.2 - S.v p.1) + S.v (S.dq e) ≤ 0 ∧
      0 ≤ S.lam * (x.2 - S.v p.1) + S.v (S.dq e) + S.w (S.letter e) := by
  obtain ⟨_, h2, h3⟩ := hp
  have hlam : 0 < S.lam := by linarith [S.lam_gt]
  have h0 : S.lam * ((-S.v p.1 + x.2, p.2) : ℝ × B).1 ≤ 0 := by
    dsimp only; nlinarith
  have h1 : (0 : ℝ) ≤ S.lam * ((-S.v p.1 + x.2, p.2) : ℝ × B).1 +
      S.lam * S.w ((-S.v p.1 + x.2, p.2) : ℝ × B).2 := by
    dsimp only; nlinarith
  obtain ⟨i, hi, hl, hu⟩ := P.exists_child_containing_closed ((-S.v p.1 + x.2, p.2) : ℝ × B) h0 h1
  dsimp only at hi hl hu
  have hd : S.v (S.dq ((P.word p.2)[i])) = P.prefixLen p.2 i := P.digit p.2 i hi
  have hsucc := P.prefixLen_succ p.2 i hi
  refine ⟨(P.word p.2)[i], (P.mem_word p.2 _).1 (List.getElem_mem hi), ?_, ?_⟩
  · rw [hd]; linarith
  · rw [hd]; linarith

/-- Changing the lift of the compact-model point and the prism lift
together preserves the complete occurrence-index predicate. -/
theorem child_occurrence_lattice_translate (x : T × ℝ) (p : Q × B) (q : Q) (e : E) :
    (S.parent e = p.2 ∧ S.lam * (x.2 - S.v p.1) + S.v (S.dq e) ≤ 0 ∧
      0 ≤ S.lam * (x.2 - S.v p.1) + S.v (S.dq e) + S.w (S.letter e)) ↔
    (S.parent e = p.2 ∧ S.lam * ((S.g q + x).2 - S.v (q + p.1)) + S.v (S.dq e) ≤ 0 ∧
      0 ≤ S.lam * ((S.g q + x).2 - S.v (q + p.1)) + S.v (S.dq e) + S.w (S.letter e)) := by
  have h : (S.g q + x).2 - S.v (q + p.1) = x.2 - S.v p.1 := by
    change S.v q + x.2 - S.v (q + p.1) = x.2 - S.v p.1
    rw [map_add]
    abel
  rw [h]

/-- The same reindexing propagates along any particular indexed emission.
This uses the original return action, including the prefix digit. -/
theorem translated_child_return (q r : Q) (e : E) :
    S.A (q + r) - S.dq e = S.A q + (S.A r - S.dq e) := by
  rw [map_add, add_sub_assoc]

open Classical in
/-- The child prism. -/
noncomputable def childPrism (x : T × ℝ) (p : Q × B) : Q × B :=
  if hp : p ∈ S.prismC x then
    (S.A p.1 - S.dq (P.exists_edge x p hp).choose, S.letter (P.exists_edge x p hp).choose)
  else p

theorem childPrism_mem (x : T × ℝ) (p : Q × B) (hp : p ∈ S.prismC x) :
    P.childPrism x p ∈ S.prismC (S.inflate x) := by
  obtain ⟨hpar, hl, hu⟩ := (P.exists_edge x p hp).choose_spec
  set e := (P.exists_edge x p hp).choose with he
  have hc : P.childPrism x p = (S.A p.1 - S.dq e, S.letter e) := by
    simp only [childPrism, dif_pos hp]; rfl
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · apply S.branch_sub e
    refine ⟨x.1 - S.γ p.1, by rw [hpar]; exact hp.1, ?_⟩
    simp only [inflate, map_sub, S.A_γ]
    abel
  · simp only [inflate, map_sub, S.A_v]
    linarith
  · simp only [inflate, map_sub, S.A_v]
    linarith

theorem childPrism_injOn (x : T × ℝ) (hx : x.1 ∉ ⋃ i, S.badSet i) :
    Set.InjOn (P.childPrism x) (S.prismC x) := by
  intro p hp p' hp' hpp
  obtain ⟨hpar, hl, hu⟩ := (P.exists_edge x p hp).choose_spec
  obtain ⟨hpar', hl', hu'⟩ := (P.exists_edge x p' hp').choose_spec
  set e := (P.exists_edge x p hp).choose
  set e' := (P.exists_edge x p' hp').choose
  have hc : P.childPrism x p = (S.A p.1 - S.dq e, S.letter e) := by
    simp only [childPrism, dif_pos hp]; rfl
  have hc' : P.childPrism x p' = (S.A p'.1 - S.dq e', S.letter e') := by
    simp only [childPrism, dif_pos hp']; rfl
  rw [hc, hc'] at hpp
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpp
  by_cases hee : e = e'
  · have hq : S.A p.1 = S.A p'.1 := by
      rw [← hee] at h1; exact sub_left_injective h1
    exact Prod.ext (S.A.injective hq) (by rw [← hpar, ← hpar', hee])
  · exfalso
    apply hx
    refine Set.mem_iUnion.2 ⟨(S.A p.1 - S.dq e, e, e'), ?_⟩
    simp only [badSet]
    rw [if_pos ⟨hee, h2⟩]
    refine ⟨?_, ?_⟩
    · refine ⟨x.1 - S.γ p.1, by rw [hpar]; exact hp.1, ?_⟩
      simp only [map_sub, S.A_γ]
      abel
    · refine ⟨x.1 - S.γ p'.1, by rw [hpar']; exact hp'.1, ?_⟩
      rw [h1]
      simp only [map_sub, S.A_γ]
      abel

/-- **The count does not decrease under inflation** (off the bad set). -/
theorem cC_le_inflate (x : T × ℝ) (hx : x.1 ∉ ⋃ i, S.badSet i) :
    S.cC x ≤ S.cC (S.inflate x) := by
  unfold cC
  exact Set.ncard_le_ncard_of_injOn (P.childPrism x) (fun p hp => P.childPrism_mem x p hp)
    (P.childPrism_injOn x hx) (S.prismC_finite _)

end Presentation

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
