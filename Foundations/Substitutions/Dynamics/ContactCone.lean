import Foundations.Substitutions.Dynamics.ContactCharacterization

/-!
# Contact theory on the eventual-positivity cone: no weights, no real numbers

`F ≻ 0` means that `Mⁿ F` is strictly positive in every coordinate for all large `n` (`M` the incidence matrix acting
on `ℤ^A`).  This order is closed under `M` (in both directions), under addition and under adding nonnegative vectors.
Two tiles `(E, a, b)` overlap iff `E + eₐ ≻ 0` and `e_b - E ≻ 0`.  The parent overlap of a lifted contact follows from the
integer identities
  `M(E + eₐ) = (E' + eₐ') + (nonnegative)`,  `M(e_b - E) = (e_b' - E') + (nonnegative)`.
Everything is exact integer arithmetic and holds for every primitive substitution of every degree.
-/

namespace Foundations.Substitutions.Dynamics.ContactCone

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.CoincidenceObstruction Foundations.Substitutions.Dynamics.TileAlignment
  Foundations.Substitutions.Dynamics.ContactTheory

variable {A : Type*} [Fintype A] [DecidableEq A]

def e (a : A) : A → ℤ := Pi.single a 1

/-- The `n`-th power of the incidence matrix applied to an integer vector. -/
def Mn (σ : Substitution A) (n : ℕ) (F : A → ℤ) : A → ℤ := (Mv σ)^[n] F

theorem Mn_succ' (σ : Substitution A) (n : ℕ) (F : A → ℤ) : Mn σ (n + 1) F = Mn σ n (Mv σ F) :=
  Function.iterate_succ_apply _ _ _

theorem Mn_succ (σ : Substitution A) (n : ℕ) (F : A → ℤ) : Mn σ (n + 1) F = Mv σ (Mn σ n F) :=
  Function.iterate_succ_apply' _ _ _

theorem Mn_add (σ : Substitution A) (n : ℕ) : ∀ F G : A → ℤ, Mn σ n (F + G) = Mn σ n F + Mn σ n G := by
  induction n with
  | zero => intro F G; rfl
  | succ n ih => intro F G; rw [Mn_succ', Mn_succ', Mn_succ', Mv_add, ih]

theorem Mv_nonneg (σ : Substitution A) {G : A → ℤ} (h : ∀ x, 0 ≤ G x) : ∀ x, 0 ≤ Mv σ G x := by
  intro x
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (by positivity) (h c))

theorem Mn_nonneg (σ : Substitution A) {G : A → ℤ} (h : ∀ x, 0 ≤ G x) : ∀ n x, 0 ≤ Mn σ n G x := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => rw [Mn_succ]; exact Mv_nonneg σ ih

/-- The eventual-positivity cone. -/
def Pos (σ : Substitution A) (F : A → ℤ) : Prop :=
  ∃ N : ℕ, ∀ n, N ≤ n → ∀ x, 0 < Mn σ n F x

theorem Pos_Mv_iff (σ : Substitution A) (F : A → ℤ) : Pos σ (Mv σ F) ↔ Pos σ F := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N + 1, fun n hn x => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Mn_succ']
    exact h m (by omega) x
  · rintro ⟨N, h⟩
    refine ⟨N, fun n hn x => ?_⟩
    rw [← Mn_succ']
    exact h (n + 1) (by omega) x

theorem Pos_add {σ : Substitution A} {F G : A → ℤ} (hF : Pos σ F) (hG : Pos σ G) : Pos σ (F + G) := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨M', hM⟩ := hG
  refine ⟨max N M', fun n hn x => ?_⟩
  rw [Mn_add]
  simp only [Pi.add_apply]
  have := hN n (le_trans (le_max_left _ _) hn) x
  have := hM n (le_trans (le_max_right _ _) hn) x
  omega

theorem Pos_add_nonneg {σ : Substitution A} {F G : A → ℤ} (hF : Pos σ F) (hG : ∀ x, 0 ≤ G x) :
    Pos σ (F + G) := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨N, fun n hn x => ?_⟩
  rw [Mn_add]
  simp only [Pi.add_apply]
  have := hN n hn x
  have := Mn_nonneg σ hG n x
  omega

/-- Primitivity: every letter occurs in some image, and some power of the incidence matrix is positive. -/
structure Primitive (σ : Substitution A) : Prop where
  occurs : ∀ x, ∃ c, x ∈ σ c
  pos : ∃ n0, ∀ c x, 0 < Mn σ n0 (e c) x

theorem Primitive.Mv_pos {σ : Substitution A} (h : Primitive σ) {v : A → ℤ} (hv : ∀ x, 0 < v x) :
    ∀ x, 0 < Mv σ v x := by
  intro x
  obtain ⟨c0, hc0⟩ := h.occurs x
  have hcount : 1 ≤ (σ c0).count x := List.count_pos_iff.2 hc0
  refine Finset.sum_pos' (fun c _ => mul_nonneg (by positivity) (hv c).le)
    ⟨c0, Finset.mem_univ _, ?_⟩
  exact mul_pos (by exact_mod_cast hcount) (hv c0)

theorem Primitive.pos_e {σ : Substitution A} (h : Primitive σ) (c : A) : Pos σ (e c) := by
  obtain ⟨n0, hn0⟩ := h.pos
  refine ⟨n0, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hn0 c
  | succ n hn ih => rw [Mn_succ]; exact h.Mv_pos ih

/-! ### contacts on the cone -/

/-- Two tiles `(E, a, b)` overlap iff `E + eₐ ≻ 0` and `e_b - E ≻ 0`. -/
def ov (σ : Substitution A) (κ : Vtx A) : Prop :=
  Pos σ (e κ.2.1 + κ.1) ∧ Pos σ (e κ.2.2 - κ.1)

def Contact (σ : Substitution A) (u v : List A) (κ : Vtx A) : Prop :=
  ∃ (i j : ℕ) (hi : i < u.length) (hj : j < v.length),
    κ = (diffE u v i j, u[i]'hi, v[j]'hj) ∧ ov σ κ

theorem pv_nonneg (w : List A) : ∀ x, 0 ≤ pv w x := fun x => by simp [pv]

theorem pv_split (w : List A) (s : ℕ) (hs : s < w.length) :
    pv w = pv (w.take s) + e (w[s]'hs) + pv (w.drop (s + 1)) := by
  have h1 : w = w.take s ++ w.drop s := (List.take_append_drop s w).symm
  have h2 : w.drop s = w[s]'hs :: w.drop (s + 1) := List.drop_eq_getElem_cons hs
  have h3 : pv w = pv (w.take s) + pv (w[s]'hs :: w.drop (s + 1)) := by
    conv_lhs => rw [h1, h2]
    exact pv_append _ _
  rw [h3, pv_cons]
  unfold e
  abel

/-- Overlap of two child tiles forces overlap of their parents, for the
actual digit occurrences. This is independent of any realization as words. -/
theorem ov_of_liftE (σ : Substitution A) (E : A → ℤ) (a b : A) (s t : ℕ)
    (hs : s < (σ a).length) (ht : t < (σ b).length)
    (hov : ov σ (liftE σ E a b s t, (σ a)[s]'hs, (σ b)[t]'ht)) :
    ov σ (E, a, b) := by
  obtain ⟨hl, hr⟩ := hov
  have hsa := pv_split (σ a) s hs
  have htb := pv_split (σ b) t ht
  have hA : Mv σ (e a + E) =
      (e ((σ a)[s]'hs) + liftE σ E a b s t) +
        (pv ((σ b).take t) + pv ((σ a).drop (s + 1))) := by
    have hsp : Mv σ (e a) = pv (σ a) := Mv_single σ a
    rw [Mv_add, hsp]
    unfold liftE
    rw [hsa]
    abel
  have hB : Mv σ (e b - E) =
      (e ((σ b)[t]'ht) - liftE σ E a b s t) +
        (pv ((σ a).take s) + pv ((σ b).drop (t + 1))) := by
    have hsp : Mv σ (e b) = pv (σ b) := Mv_single σ b
    rw [Mv_sub, hsp]
    unfold liftE
    rw [htb]
    abel
  constructor
  · rw [← Pos_Mv_iff, hA]
    exact Pos_add_nonneg hl (fun x => add_nonneg (pv_nonneg _ x) (pv_nonneg _ x))
  · rw [← Pos_Mv_iff, hB]
    exact Pos_add_nonneg hr (fun x => add_nonneg (pv_nonneg _ x) (pv_nonneg _ x))

/-- **The lift on the cone.**  Every contact of `(σ u, σ v)` is the lift of a contact of `(u, v)`. -/
theorem contact_subst {σ : Substitution A} {u v : List A} {κ' : Vtx A}
    (h : Contact σ (substituteWord σ u) (substituteWord σ v) κ') :
    ∃ κ : Vtx A, Contact σ u v κ ∧
      ∃ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
        κ' = (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) := by
  obtain ⟨k, k', hk, hk', hκ', hov'⟩ := h
  obtain ⟨i, s, hi, hs, h1, h2⟩ := subst_take σ u k hk
  obtain ⟨j, t, hj, ht, h1', h2'⟩ := subst_take σ v k' hk'
  set a := u[i]'hi with ha
  set b := v[j]'hj with hb
  have hE : diffE (substituteWord σ u) (substituteWord σ v) k k' =
      liftE σ (diffE u v i j) a b s t := by
    unfold diffE liftE
    rw [h1, h1', pv_append, pv_append, pv_subst, pv_subst, Mv_sub]
    abel
  have hκ'' : κ' = (liftE σ (diffE u v i j) a b s t, (σ a)[s]'hs, (σ b)[t]'ht) := by
    rw [hκ', hE]
    simp only [h2, h2']
    rfl
  refine ⟨(diffE u v i j, a, b), ⟨i, j, hi, hj, rfl, ?_⟩, s, t, hs, ht, hκ''⟩
  exact ov_of_liftE σ (diffE u v i j) a b s t hs ht (by rwa [← hκ''])

/-- A contact of a component of `reducePair U V` is a contact of `(U, V)`. -/
theorem contact_component {σ : Substitution A} {U V : List A} (hb : ParikhEquivalent U V)
    {c : List A × List A} (hc : c ∈ reducePair U V) {κ : Vtx A}
    (h : Contact σ c.1 c.2 κ) : Contact σ U V κ := by
  obtain ⟨x, y, X, Y, hU, hV, hxy⟩ := mem_reducePair_decomp hb hc
  subst hU
  subst hV
  obtain ⟨i, j, hi, hj, hκ, hov⟩ := h
  have hlen : x.length = y.length := by
    have : x.Perm y := List.perm_iff_count.mpr (fun a => congrFun hxy a)
    exact this.length_eq
  have hU' : x.length + i < (x ++ c.1 ++ X).length := by simp; omega
  have hV' : y.length + j < (y ++ c.2 ++ Y).length := by simp; omega
  refine ⟨x.length + i, y.length + j, hU', hV', ?_, hov⟩
  rw [hκ]
  have hd : diffE (x ++ c.1 ++ X) (y ++ c.2 ++ Y) (x.length + i) (y.length + j) = diffE c.1 c.2 i j := by
    unfold diffE
    rw [take_block x c.1 X i hi.le, take_block y c.2 Y j hj.le, pv_append, pv_append,
      pv_eq_of_pe hxy]
    abel
  rw [hd, getElem_block x c.1 X i hi hU', getElem_block y c.2 Y j hj hV']

/-- A coincidence component has the contact `(0, c, c)`. -/
theorem contact_coin {σ : Substitution A} (hP : Primitive σ) (c : A) :
    Contact σ [c] [c] ((0 : A → ℤ), c, c) := by
  refine ⟨0, 0, by simp, by simp, ?_, ?_⟩
  · simp [diffE]
  · simp only [ov]
    constructor
    · simpa using hP.pos_e c
    · simpa using hP.pos_e c

/-- **Contact obstruction on the cone.** -/
theorem contact_obstruction {σ : Substitution A} (hP : Primitive σ) (S : Set (Vtx A))
    (hclosed : ∀ κ ∈ S, ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
      ov σ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) →
      (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) ∈ S)
    (hstall : ∀ c : A, ((0 : A → ℤ), c, c) ∉ S)
    {p0 : List A × List A} (hbal : ParikhEquivalent p0.1 p0.2)
    (hseed : ∀ κ, Contact σ p0.1 p0.2 κ → κ ∈ S) :
    ¬ ReachesCoincidence σ p0 := by
  have key : ∀ q, Relation.ReflTransGen (BalancedChild σ) p0 q →
      ParikhEquivalent q.1 q.2 ∧ ∀ κ, Contact σ q.1 q.2 κ → κ ∈ S := by
    intro q hq
    induction hq with
    | refl => exact ⟨hbal, hseed⟩
    | @tail b c hrest hstep ih =>
      obtain ⟨hb, hS⟩ := ih
      refine ⟨reducePair_mem_parikhEquivalent _ _ c hstep, ?_⟩
      intro κ hκ
      have hbalsub : ParikhEquivalent (substituteWord σ b.1) (substituteWord σ b.2) :=
        hb.substituteWord σ
      have h1 := contact_component hbalsub hstep hκ
      obtain ⟨κ0, hκ0, s, t, hs, ht, heq⟩ := contact_subst h1
      have hS0 := hS κ0 hκ0
      obtain ⟨i, j, hi, hj, hκ', hov⟩ := h1
      have hov2 : ov σ (liftE σ κ0.1 κ0.2.1 κ0.2.2 s t, (σ κ0.2.1)[s]'hs, (σ κ0.2.2)[t]'ht) := by
        rw [← heq]; exact hov
      rw [heq]
      exact hclosed κ0 hS0 s t hs ht hov2
  rintro ⟨q, hq, a, rfl⟩
  obtain ⟨_, hS⟩ := key _ hq
  exact hstall a (hS _ (contact_coin hP a))



/-! ### the characterization on the cone -/

theorem contact_subst_conv {σ : Substitution A} {u v : List A} {κ : Vtx A}
    (h : Contact σ u v κ) (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length)
    (hov : ov σ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht)) :
    Contact σ (substituteWord σ u) (substituteWord σ v)
      (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) := by
  obtain ⟨i, j, hi, hj, hκ, _⟩ := h
  subst hκ
  simp only at hs ht hov ⊢
  obtain ⟨k, hk, h1, h2⟩ := subst_take_conv σ u i s hi hs
  obtain ⟨k', hk', h1', h2'⟩ := subst_take_conv σ v j t hj ht
  refine ⟨k, k', hk, hk', ?_, hov⟩
  have hE : diffE (substituteWord σ u) (substituteWord σ v) k k' =
      liftE σ (diffE u v i j) (u[i]'hi) (v[j]'hj) s t := by
    unfold diffE liftE
    rw [h1, h1', pv_append, pv_append, pv_subst, pv_subst, Mv_sub]
    abel
  rw [hE, h2, h2']

/-- The least set of contacts containing the contacts of `(u, v)` and closed under the lift. -/
inductive CReach (σ : Substitution A) (u v : List A) : Vtx A → Prop
  | seed {κ : Vtx A} : Contact σ u v κ → CReach σ u v κ
  | step {κ : Vtx A} : CReach σ u v κ → ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length)
      (ht : t < (σ κ.2.2).length),
      ov σ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) →
      CReach σ u v (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht)

theorem creach_contact {σ : Substitution A} {u v : List A} {κ : Vtx A} (h : CReach σ u v κ) :
    ∃ k : ℕ, Contact σ ((substituteWord σ)^[k] u) ((substituteWord σ)^[k] v) κ := by
  induction h with
  | seed hc => exact ⟨0, by simpa using hc⟩
  | step _ s t hs ht hov ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact contact_subst_conv hk s t hs ht hov

theorem coin_of_contact {σ : Substitution A} {U V : List A} (hb : ParikhEquivalent U V) {c : A}
    (h : Contact σ U V ((0 : A → ℤ), c, c)) : ([c], [c]) ∈ reducePair U V := by
  obtain ⟨i, j, hi, hj, hκ, _⟩ := h
  have hd : diffE U V i j = 0 := (congrArg Prod.fst hκ).symm
  have hUc : U[i]'hi = c := (congrArg (fun z => z.2.1) hκ).symm
  have hVc : V[j]'hj = c := (congrArg (fun z => z.2.2) hκ).symm
  have hpe : ParikhEquivalent (U.take i) (V.take j) := by
    unfold ParikhEquivalent
    funext x
    have := congrFun hd x
    simp only [diffE, pv, Pi.sub_apply, Pi.zero_apply] at this
    simp only [parikh]
    omega
  have hU : U = U.take i ++ c :: U.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i U, List.drop_eq_getElem_cons hi, hUc]
  have hV : V = V.take j ++ c :: V.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j V, List.drop_eq_getElem_cons hj, hVc]
  have := coin_mem (U.take i) (V.take j) (U.drop (i + 1)) (V.drop (j + 1)) c hpe
  rwa [← hU, ← hV] at this

/-- **The characterization of coincidence, for every primitive substitution of every degree.**  The swap seed `(ab, ba)`
reaches a coincidence iff a stall `(0, c, c)` lies in the lift-closure of the seed's contacts.  All data are integer vectors
and the order is eventual positivity under the incidence matrix: no weights, no real numbers. -/
theorem reaches_iff_stall {σ : Substitution A} (hP : Primitive σ) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence σ ([a, b], [b, a]) ↔ ∃ c : A, CReach σ [a, b] [b, a] ((0 : A → ℤ), c, c) := by
  have hbal : ParikhEquivalent ([a, b] : List A) [b, a] := by
    funext x
    exact ((List.Perm.swap a b []).count_eq x).symm
  constructor
  · intro hR
    by_contra hno
    push_neg at hno
    apply contact_obstruction hP {κ | CReach σ [a, b] [b, a] κ} ?_ ?_ hbal ?_ hR
    · intro κ hκ s t hs ht hov
      exact CReach.step hκ s t hs ht hov
    · intro c hc
      exact hno c hc
    · intro κ hκ
      exact CReach.seed hκ
  · rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := creach_contact hc
    have hbk := iterate_balanced σ hbal k
    have hmem := coin_of_contact hbk hk
    have hdesc := descend_of_irreducible σ [a, b] [b, a] (swap_irreducible hab) k _ hmem
    exact ⟨_, hdesc, c, rfl⟩

end Foundations.Substitutions.Dynamics.ContactCone

#print axioms Foundations.Substitutions.Dynamics.ContactCone.reaches_iff_stall
