import Foundations.Substitutions.Dynamics.ContactTheory
import Foundations.Substitutions.Dynamics.SwapSeedStrongCoincidence

/-!
# Coincidence is stall-reachability in the contact graph

For any positive eigenweight `W` of `σ` and letters `a ≠ b`: the swap seed `(ab, ba)` reaches a coincidence iff some
`(0, c, c)` lies in the least set of contacts containing the contacts of the seed and closed under the lift.
-/

namespace Foundations.Substitutions.Dynamics.ContactTheory

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.CoincidenceObstruction Foundations.Substitutions.Dynamics.TileAlignment

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The converse position decomposition: a position inside the image of letter `i` of `u` is a position of the image. -/
theorem subst_take_conv (σ : Substitution A) (u : List A) (i s : ℕ) (hi : i < u.length)
    (hs : s < (σ (u[i]'hi)).length) :
    ∃ (k : ℕ) (hk : k < (WordSubstitution.substituteWord σ u).length),
      (WordSubstitution.substituteWord σ u).take k = WordSubstitution.substituteWord σ (u.take i) ++ (σ (u[i]'hi)).take s ∧
      (WordSubstitution.substituteWord σ u)[k]'hk = (σ (u[i]'hi))[s]'hs := by
  set P := WordSubstitution.substituteWord σ (u.take i) with hP
  set R := WordSubstitution.substituteWord σ (u.drop (i + 1)) with hR
  have hu : u = u.take i ++ u[i]'hi :: u.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i u, List.drop_eq_getElem_cons hi]
  have hsub : WordSubstitution.substituteWord σ u = P ++ σ (u[i]'hi) ++ R := by
    calc WordSubstitution.substituteWord σ u = WordSubstitution.substituteWord σ (u.take i ++ u[i]'hi :: u.drop (i + 1)) :=
          congrArg (WordSubstitution.substituteWord σ) hu
      _ = P ++ σ (u[i]'hi) ++ R := by
          rw [WordSubstitution.substituteWord_append]
          simp only [WordSubstitution.substituteWord, List.flatMap_cons, hP, hR, List.append_assoc]
  have hlen : P.length + s < (WordSubstitution.substituteWord σ u).length := by
    rw [hsub]; simp; omega
  refine ⟨P.length + s, hlen, ?_, ?_⟩
  · rw [hsub]
    exact take_block P (σ (u[i]'hi)) R s hs.le
  · have key : ∀ (L : List A) (hL : L = P ++ σ (u[i]'hi) ++ R) (hk : P.length + s < L.length),
        L[P.length + s]'hk = (σ (u[i]'hi))[s]'hs := by
      intro L hL hk
      subst hL
      exact getElem_block P (σ (u[i]'hi)) R s hs hk
    exact key _ hsub hlen

/-- The converse of `contact_subst`: the lift of a contact, when it overlaps, is a contact of the images. -/
theorem contact_subst_conv {σ : Substitution A} (W : Weight σ) {u v : List A} {κ : Vtx A}
    (h : Contact W.Λ u v κ) (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length)
    (hov : ov W.Λ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht)) :
    Contact W.Λ (WordSubstitution.substituteWord σ u) (WordSubstitution.substituteWord σ v)
      (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) := by
  obtain ⟨i, j, hi, hj, hκ, _⟩ := h
  subst hκ
  simp only at hs ht hov ⊢
  obtain ⟨k, hk, h1, h2⟩ := subst_take_conv σ u i s hi hs
  obtain ⟨k', hk', h1', h2'⟩ := subst_take_conv σ v j t hj ht
  refine ⟨k, k', hk, hk', ?_, hov⟩
  have hE : diffE (WordSubstitution.substituteWord σ u) (WordSubstitution.substituteWord σ v) k k' =
      liftE σ (diffE u v i j) (u[i]'hi) (v[j]'hj) s t := by
    unfold diffE liftE
    rw [h1, h1', pv_append, pv_append, pv_subst, pv_subst, Mv_sub]
    abel
  rw [hE, h2, h2']

/-- The least set of contacts containing the contacts of `(u, v)` and closed under the lift. -/
inductive CReach {σ : Substitution A} (W : Weight σ) (u v : List A) : Vtx A → Prop
  | seed {κ : Vtx A} : Contact W.Λ u v κ → CReach W u v κ
  | step {κ : Vtx A} : CReach W u v κ → ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length)
      (ht : t < (σ κ.2.2).length),
      ov W.Λ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) →
      CReach W u v (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht)

/-- Every element of the lift-closure is a contact of the `k`-th iterate pair. -/
theorem creach_contact {σ : Substitution A} (W : Weight σ) {u v : List A} {κ : Vtx A}
    (h : CReach W u v κ) :
    ∃ k : ℕ, Contact W.Λ ((WordSubstitution.substituteWord σ)^[k] u) ((WordSubstitution.substituteWord σ)^[k] v) κ := by
  induction h with
  | seed hc => exact ⟨0, by simpa using hc⟩
  | step _ s t hs ht hov ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact contact_subst_conv W hk s t hs ht hov

/-- A contact `(0, c, c)` of a balanced pair is a coincidence component. -/
theorem coin_of_contact {σ : Substitution A} (W : Weight σ) {U V : List A}
    (hb : ParikhEquivalent U V) {c : A} (h : Contact W.Λ U V ((0 : A → ℤ), c, c)) :
    ([c], [c]) ∈ reducePair U V := by
  obtain ⟨i, j, hi, hj, hκ, _⟩ := h
  have hd : diffE U V i j = 0 := (congrArg Prod.fst hκ).symm
  have hUc : U[i]'hi = c := (congrArg (fun z => z.2.1) hκ).symm
  have hVc : V[j]'hj = c := (congrArg (fun z => z.2.2) hκ).symm
  have hpe : ParikhEquivalent (U.take i) (V.take j) := by
    unfold ParikhEquivalent
    funext x
    have := congrFun hd x
    simp only [diffE, pv, Pi.sub_apply, Pi.zero_apply] at this
    simp only [WordSubstitution.parikh]
    omega
  have hlen : (U.take i).length = (V.take j).length := by
    have : (U.take i).Perm (V.take j) := List.perm_iff_count.mpr (fun a => congrFun hpe a)
    exact this.length_eq
  have hU : U = U.take i ++ c :: U.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i U, List.drop_eq_getElem_cons hi, hUc]
  have hV : V = V.take j ++ c :: V.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j V, List.drop_eq_getElem_cons hj, hVc]
  have := coin_mem (U.take i) (V.take j) (U.drop (i + 1)) (V.drop (j + 1)) c hpe
  rwa [← hU, ← hV] at this

/-- **Characterization.**  For any substitution with a positive eigenweight and letters `a ≠ b`, the swap seed reaches a
coincidence iff a stall `(0, c, c)` is reachable from the seed's contacts under the lift. -/
theorem reaches_iff_stall {σ : Substitution A} (W : Weight σ) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence σ ([a, b], [b, a]) ↔ ∃ c : A, CReach W [a, b] [b, a] ((0 : A → ℤ), c, c) := by
  have hbal : ParikhEquivalent ([a, b] : List A) [b, a] := by
    funext x
    exact ((List.Perm.swap a b []).count_eq x).symm
  constructor
  · intro hR
    by_contra hno
    push_neg at hno
    apply contact_obstruction W {κ | CReach W [a, b] [b, a] κ} ?_ ?_ hbal ?_ hR
    · intro κ hκ s t hs ht hov
      exact CReach.step hκ s t hs ht hov
    · intro c hc
      exact hno c hc
    · intro κ hκ
      exact CReach.seed hκ
  · rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := creach_contact W hc
    have hbk := iterate_balanced σ hbal k
    have hmem := coin_of_contact W hbk hk
    have hdesc := descend_of_irreducible σ [a, b] [b, a] (swap_irreducible hab) k _ hmem
    exact ⟨_, hdesc, c, rfl⟩

end Foundations.Substitutions.Dynamics.ContactTheory

#print axioms Foundations.Substitutions.Dynamics.ContactTheory.reaches_iff_stall
