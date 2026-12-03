import Foundations.Substitutions.Dynamics.ContactUniversal

/-!
Coincidence production in a swap seed, expressed on its cyclic word.
All constructions use the given substitution and finite words only.
-/

namespace Foundations.Substitutions.Dynamics.CyclicWindowCoincidence

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.CoincidenceObstruction
  Foundations.Substitutions.Dynamics.ContactTheory
  Foundations.Substitutions.Dynamics.ContactUniversal

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The cyclic factor of `P ++ Q` of length `P.length`, starting at `m`.
The second copy supplies the wrap across the end of the word. -/
def window (P Q : List A) (m : ℕ) : List A :=
  (((P ++ Q) ++ (P ++ Q)).drop m).take P.length

/-- The window displacement is exactly the prefix displacement of the two strands. -/
theorem window_displacement (P Q : List A) (m : ℕ) (hm : m ≤ (P ++ Q).length) :
    pv P - pv (window P Q m) = diffE (P ++ Q) (Q ++ P) m m := by
  have htake : (((P ++ Q) ++ (P ++ Q)).take (m + P.length)) =
      P ++ (Q ++ P).take m := by
    have hlen : m ≤ (Q ++ P).length := by simp only [List.length_append] at *; omega
    rw [Nat.add_comm m P.length]
    have heq : (P ++ Q) ++ (P ++ Q) = P ++ ((Q ++ P) ++ Q) := by simp [List.append_assoc]
    rw [heq, List.take_append]
    simp only [Nat.le_add_right, List.take_of_length_le, Nat.add_sub_cancel_left]
    rw [List.take_append_of_le_length hlen]
  have hsplit := congrArg pv (List.take_add (l := (P ++ Q) ++ (P ++ Q)) (i := m) (j := P.length))
  rw [htake, pv_append, pv_append, List.take_append_of_le_length hm] at hsplit
  change pv P - pv (window P Q m) = pv ((P ++ Q).take m) - pv ((Q ++ P).take m)
  change pv P + pv ((Q ++ P).take m) =
    pv ((P ++ Q).take m) + pv (window P Q m) at hsplit
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using hsplit)

/-- A descendant contact is already a contact of an explicitly finite iterate
of the original words. This extracts the level by induction on the given path. -/
theorem contact_of_descendant (σ : Substitution A) {u v : List A}
    (hbal : ParikhEquivalent u v) {q : List A × List A}
    (hq : Relation.ReflTransGen (BalancedChild σ) (u, v) q) :
    ParikhEquivalent q.1 q.2 ∧ ∀ κ, ContactT q.1 q.2 κ →
      ∃ k, ContactT ((substituteWord σ)^[k] u) ((substituteWord σ)^[k] v) κ := by
  induction hq with
  | refl => exact ⟨hbal, fun κ hκ => ⟨0, hκ⟩⟩
  | @tail b c hrest hstep ih =>
    obtain ⟨hb, hcontact⟩ := ih
    refine ⟨reducePair_mem_parikhEquivalent _ _ c hstep, ?_⟩
    intro κ hκ
    have hsub := contact_component_T (hb.substituteWord σ) hstep hκ
    obtain ⟨κ0, hκ0, s, t, hs, ht, heq⟩ := contact_subst_T hsub
    obtain ⟨k, hk⟩ := hcontact κ0 hκ0
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    exact contact_subst_conv_T hk s t hs ht

/-- The finite-level meeting criterion, with the level extracted from a
coincidence path rather than obtained by contradiction. -/
theorem reaches_iff_iterated_contact (σ : Substitution A) {u v : List A}
    (hirr : reducePair u v = [(u, v)]) :
    ReachesCoincidence σ (u, v) ↔ ∃ k c,
      ContactT ((substituteWord σ)^[k] u) ((substituteWord σ)^[k] v) (0, c, c) := by
  have hb : ParikhEquivalent u v :=
    reducePair_mem_parikhEquivalent u v (u, v) (by rw [hirr]; simp)
  constructor
  · rintro ⟨q, hq, c, rfl⟩
    obtain ⟨k, hk⟩ := (contact_of_descendant σ hb hq).2 _ (contact_coin_T c)
    exact ⟨k, c, hk⟩
  · rintro ⟨k, c, hc⟩
    exact ⟨_, descend_of_irreducible σ u v hirr k _
      (coin_of_contact_T (iterate_balanced σ hb k) hc), c, rfl⟩

-- Equal integer count vectors give equal natural count vectors.
omit [Fintype A] in
theorem pe_of_pv_eq {u v : List A} (h : pv u = pv v) : ParikhEquivalent u v := by
  funext a
  have ha := congrFun h a
  simp only [pv] at ha
  change u.count a = v.count a
  exact_mod_cast ha

/-- Equal prefix counts force the two position indices to agree. -/
theorem aligned_of_zero {u v : List A} {i j : ℕ}
    (hi : i < u.length) (hj : j < v.length) (h : diffE u v i j = 0) : i = j := by
  have hp : pv (u.take i) = pv (v.take j) := sub_eq_zero.mp h
  have hperm : (u.take i).Perm (v.take j) :=
    List.perm_iff_count.mpr (fun a => congrFun (pe_of_pv_eq hp) a)
  have hlen := hperm.length_eq
  simp only [List.length_take] at hlen
  omega

/-- An exact, finite check of every cyclic window at one substitution level. -/
def windowCheck (P Q : List A) : Bool :=
  decide (∃ m : Fin (P ++ Q).length,
    pv (window P Q m.val) = pv P ∧
    (P ++ Q)[m.val]? = (Q ++ P)[m.val]?)

theorem windowCheck_iff (P Q : List A) :
    windowCheck P Q = true ↔ ∃ c, ContactT (P ++ Q) (Q ++ P) (0, c, c) := by
  simp only [windowCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hw, hletters⟩
    have hj : m.val < (Q ++ P).length := by
      have hm := m.isLt
      simp only [List.length_append] at hm ⊢
      omega
    have hd : diffE (P ++ Q) (Q ++ P) m.val m.val = 0 := by
      rw [← window_displacement P Q m.val m.isLt.le, hw, sub_self]
    have hletter : (P ++ Q)[m.val]'m.isLt = (Q ++ P)[m.val]'hj := by
      simpa only [List.getElem?_eq_getElem m.isLt, List.getElem?_eq_getElem hj,
        Option.some.injEq] using hletters
    refine ⟨(P ++ Q)[m.val]'m.isLt, m.val, m.val, m.isLt, hj, ?_⟩
    simp only [hd, hletter]
  · rintro ⟨c, i, j, hi, hj, heq⟩
    have hd : diffE (P ++ Q) (Q ++ P) i j = 0 := (congrArg Prod.fst heq).symm
    have hij := aligned_of_zero hi hj hd
    subst j
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · have hdiff := window_displacement P Q i hi.le
      rw [hd] at hdiff
      exact (sub_eq_zero.mp hdiff).symm
    · have hleft : (P ++ Q)[i]'hi = c := (congrArg (fun z => z.2.1) heq).symm
      have hright : (Q ++ P)[i]'hj = c := (congrArg (fun z => z.2.2) heq).symm
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hleft, hright]

/-- Universal constructive reduction to a finite window check at a finite level.
There are no spectral, invertibility, primitivity, or weight assumptions. -/
theorem swap_reaches_iff_windowCheck (σ : Substitution A) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence σ ([a, b], [b, a]) ↔
      ∃ k, windowCheck ((substituteWord σ)^[k] [a]) ((substituteWord σ)^[k] [b]) = true := by
  rw [reaches_iff_iterated_contact σ (swap_irreducible hab)]
  have hu : ∀ k, (substituteWord σ)^[k] [a, b] =
      (substituteWord σ)^[k] [a] ++ (substituteWord σ)^[k] [b] :=
    fun k => iterate_append σ k [a] [b]
  have hv : ∀ k, (substituteWord σ)^[k] [b, a] =
      (substituteWord σ)^[k] [b] ++ (substituteWord σ)^[k] [a] :=
    fun k => iterate_append σ k [b] [a]
  simp only [hu, hv, windowCheck_iff]

/-- The full count displacement changes by the outgoing letters of the two
strands. No scalar projection is used. -/
theorem diffE_succ (u v : List A) (m : ℕ) (hu : m < u.length) (hv : m < v.length) :
    diffE u v (m + 1) (m + 1) = diffE u v m m +
      Pi.single (u[m]'hu) 1 - Pi.single (v[m]'hv) 1 := by
  unfold diffE
  rw [List.take_succ_eq_append_getElem hu, List.take_succ_eq_append_getElem hv,
    pv_append, pv_append]
  have hp : ∀ a : A, pv [a] = Pi.single a 1 := by
    intro a
    simpa using pv_cons a []
  rw [hp, hp]
  abel

/-- A balanced position produces a coincidence precisely when the next
position is balanced too. This includes the last letter and the closing cut. -/
theorem adjacent_zero_iff (u v : List A) (m : ℕ) (hu : m < u.length) (hv : m < v.length) :
    (diffE u v m m = 0 ∧ diffE u v (m + 1) (m + 1) = 0) ↔
      (diffE u v m m = 0 ∧ u[m]'hu = v[m]'hv) := by
  rw [diffE_succ u v m hu hv]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h0, zero_add] at h1
    have hsingle := sub_eq_zero.mp h1
    by_cases hab : u[m]'hu = v[m]'hv
    · exact hab
    · have ha := congrFun hsingle (u[m]'hu)
      simp [Ne.symm hab] at ha
  · rintro ⟨h0, hab⟩
    simp [h0, hab]

/-- Two consecutive cyclic windows with the original Parikh vector are
exactly a coincidence position. -/
theorem adjacent_windows_iff (P Q : List A) (m : ℕ) (hm : m < (P ++ Q).length) :
    (pv (window P Q m) = pv P ∧ pv (window P Q (m + 1)) = pv P) ↔
      (pv (window P Q m) = pv P ∧
        (P ++ Q)[m]? = (Q ++ P)[m]?) := by
  have hj : m < (Q ++ P).length := by simp only [List.length_append] at *; omega
  have hzero : ∀ n, n ≤ (P ++ Q).length →
      (diffE (P ++ Q) (Q ++ P) n n = 0 ↔ pv (window P Q n) = pv P) := by
    intro n hn
    rw [← window_displacement P Q n hn, sub_eq_zero, eq_comm]
  have h := adjacent_zero_iff (P ++ Q) (Q ++ P) m hm hj
  rw [hzero m hm.le, hzero (m + 1) (by omega)] at h
  simpa only [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hj,
    Option.some.injEq] using h

theorem windowCheck_iff_adjacentCuts (P Q : List A) :
    windowCheck P Q = true ↔ ∃ m : Fin (P ++ Q).length,
      pv (window P Q m.val) = pv P ∧ pv (window P Q (m.val + 1)) = pv P := by
  simp only [windowCheck, decide_eq_true_eq]
  exact exists_congr (fun m => (adjacent_windows_iff P Q m.val m.isLt).symm)

/-- The general production target: two adjacent balanced cuts at a finite
substitution level. The level and cuts are extracted from the seed path. -/
theorem swap_reaches_iff_adjacentCuts (σ : Substitution A) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence σ ([a, b], [b, a]) ↔
      ∃ k, ∃ m : Fin (((substituteWord σ)^[k] [a]) ++ ((substituteWord σ)^[k] [b])).length,
        pv (window ((substituteWord σ)^[k] [a]) ((substituteWord σ)^[k] [b]) m.val) =
          pv ((substituteWord σ)^[k] [a]) ∧
        pv (window ((substituteWord σ)^[k] [a]) ((substituteWord σ)^[k] [b]) (m.val + 1)) =
          pv ((substituteWord σ)^[k] [a]) := by
  rw [swap_reaches_iff_windowCheck σ hab]
  simp only [windowCheck_iff_adjacentCuts]

/-- One local production step demands an exact integral incidence preimage
of the two occurrence prefixes, together with agreement of the child letters.
The same equation covers singular matrices and every determinant. -/
theorem lift_produces_stall_iff (σ : Substitution A) (κ : Vtx A) (s t : ℕ)
    (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length) (c : A) :
    liftV σ κ s t hs ht = (0, c, c) ↔
      (Mv σ κ.1 = pv ((σ κ.2.2).take t) - pv ((σ κ.2.1).take s) ∧
        (σ κ.2.1)[s]'hs = c ∧ (σ κ.2.2)[t]'ht = c) := by
  have hE : (liftV σ κ s t hs ht).1 = 0 ↔
      Mv σ κ.1 = pv ((σ κ.2.2).take t) - pv ((σ κ.2.1).take s) := by
    rw [liftV_fst]
    unfold edgeVec
    constructor <;> intro h <;> linear_combination h
  change ((liftV σ κ s t hs ht).1, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) =
    (0, c, c) ↔ _
  simp only [Prod.mk.injEq, hE]

/-- Every coincidence newly produced by inflation comes from an actual
parent contact with the exact incidence-preimage equation. Conversely every
such parent contact produces the indicated coincidence. -/
theorem stall_subst_iff_production (σ : Substitution A) (u v : List A) (c : A) :
    ContactT (substituteWord σ u) (substituteWord σ v) (0, c, c) ↔
      ∃ κ : Vtx A, ContactT u v κ ∧
        ∃ s t : ℕ, ∃ hs : s < (σ κ.2.1).length, ∃ ht : t < (σ κ.2.2).length,
          Mv σ κ.1 = pv ((σ κ.2.2).take t) - pv ((σ κ.2.1).take s) ∧
            (σ κ.2.1)[s]'hs = c ∧ (σ κ.2.2)[t]'ht = c := by
  constructor
  · intro h
    obtain ⟨κ, hκ, s, t, hs, ht, heq⟩ := contact_subst_T h
    exact ⟨κ, hκ, s, t, hs, ht, (lift_produces_stall_iff σ κ s t hs ht c).mp heq.symm⟩
  · rintro ⟨κ, hκ, s, t, hs, ht, h⟩
    have heq := (lift_produces_stall_iff σ κ s t hs ht c).mpr h
    rw [← heq]
    exact contact_subst_conv_T hκ s t hs ht

#print axioms swap_reaches_iff_windowCheck
#print axioms adjacent_windows_iff
#print axioms lift_produces_stall_iff
#print axioms swap_reaches_iff_adjacentCuts
#print axioms stall_subst_iff_production

end Foundations.Substitutions.Dynamics.CyclicWindowCoincidence
