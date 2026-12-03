import Foundations.Substitutions.Dynamics.ContactCone

/-!
# Coincidence is a graph-directed radix expansion of `0`: the theorem for ALL substitutions

No weight, no overlap relation, no primitivity.  For every substitution `σ : A → List A` and every irreducible balanced
pair `(u, v)` (in particular every swap seed `([a,b],[b,a])`, `a ≠ b`):

`ReachesCoincidence σ (u, v)` iff there are positions `i, j`, digits `(s₁,t₁), …, (s_k,t_k)` and a letter `c` such that,
starting from `(E₀, uᵢ, v_j)` with `E₀ = (letter counts before i in u) - (letter counts before j in v)`, each digit
`(s,t)` replaces the current `(E, a, b)` by `(M E + (counts of the first s letters of σ a) - (counts of the first t letters of
σ b), σ a [s], σ b [t])`, and the final vector is `0` with both letters equal to `c`.

Unrolled: `M^k E₀ + Σ_m M^{k-m} c_m = 0` along a path of letter pairs ending in `(c, c)`.
-/

namespace Foundations.Substitutions.Dynamics.ContactUniversal

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.CoincidenceObstruction Foundations.Substitutions.Dynamics.TileAlignment
  Foundations.Substitutions.Dynamics.ContactTheory

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- All pairs of positions of `(u, v)`, recorded as `(letter-count difference, letter, letter)`. -/
def ContactT (u v : List A) (κ : Vtx A) : Prop :=
  ∃ (i j : ℕ) (hi : i < u.length) (hj : j < v.length), κ = (diffE u v i j, u[i]'hi, v[j]'hj)

/-- One lift step at digit `(s, t)`. -/
def liftV (σ : Substitution A) (κ : Vtx A) (s t : ℕ) (hs : s < (σ κ.2.1).length)
    (ht : t < (σ κ.2.2).length) : Vtx A :=
  (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht)

theorem contact_subst_T {σ : Substitution A} {u v : List A} {κ' : Vtx A}
    (h : ContactT (substituteWord σ u) (substituteWord σ v) κ') :
    ∃ κ : Vtx A, ContactT u v κ ∧
      ∃ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
        κ' = liftV σ κ s t hs ht := by
  obtain ⟨k, k', hk, hk', hκ'⟩ := h
  obtain ⟨i, s, hi, hs, h1, h2⟩ := subst_take σ u k hk
  obtain ⟨j, t, hj, ht, h1', h2'⟩ := subst_take σ v k' hk'
  refine ⟨(diffE u v i j, u[i]'hi, v[j]'hj), ⟨i, j, hi, hj, rfl⟩, s, t, hs, ht, ?_⟩
  have hE : diffE (substituteWord σ u) (substituteWord σ v) k k' =
      liftE σ (diffE u v i j) (u[i]'hi) (v[j]'hj) s t := by
    unfold diffE liftE
    rw [h1, h1', pv_append, pv_append, pv_subst, pv_subst, Mv_sub]
    abel
  rw [hκ', hE]
  simp only [liftV, h2, h2']

theorem contact_component_T {U V : List A} (hb : ParikhEquivalent U V)
    {c : List A × List A} (hc : c ∈ reducePair U V) {κ : Vtx A}
    (h : ContactT c.1 c.2 κ) : ContactT U V κ := by
  obtain ⟨x, y, X, Y, hU, hV, hxy⟩ := mem_reducePair_decomp hb hc
  subst hU
  subst hV
  obtain ⟨i, j, hi, hj, hκ⟩ := h
  have hlen : x.length = y.length := by
    have : x.Perm y := List.perm_iff_count.mpr (fun a => congrFun hxy a)
    exact this.length_eq
  have hU' : x.length + i < (x ++ c.1 ++ X).length := by simp; omega
  have hV' : y.length + j < (y ++ c.2 ++ Y).length := by simp; omega
  refine ⟨x.length + i, y.length + j, hU', hV', ?_⟩
  rw [hκ]
  have hd : diffE (x ++ c.1 ++ X) (y ++ c.2 ++ Y) (x.length + i) (y.length + j) = diffE c.1 c.2 i j := by
    unfold diffE
    rw [take_block x c.1 X i hi.le, take_block y c.2 Y j hj.le, pv_append, pv_append,
      pv_eq_of_pe hxy]
    abel
  rw [hd, getElem_block x c.1 X i hi hU', getElem_block y c.2 Y j hj hV']

theorem contact_coin_T (c : A) : ContactT [c] [c] ((0 : A → ℤ), c, c) :=
  ⟨0, 0, by simp, by simp, by simp [diffE]⟩

/-- **Obstruction (universal).**  A set of vertices closed under every lift step, containing the contacts of a balanced pair
and no `(0, c, c)`, forbids any coincidence among its descendants. -/
theorem contact_obstruction_T {σ : Substitution A} (S : Set (Vtx A))
    (hclosed : ∀ κ ∈ S, ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
      liftV σ κ s t hs ht ∈ S)
    (hstall : ∀ c : A, ((0 : A → ℤ), c, c) ∉ S)
    {p0 : List A × List A} (hbal : ParikhEquivalent p0.1 p0.2)
    (hseed : ∀ κ, ContactT p0.1 p0.2 κ → κ ∈ S) :
    ¬ ReachesCoincidence σ p0 := by
  have key : ∀ q, Relation.ReflTransGen (BalancedChild σ) p0 q →
      ParikhEquivalent q.1 q.2 ∧ ∀ κ, ContactT q.1 q.2 κ → κ ∈ S := by
    intro q hq
    induction hq with
    | refl => exact ⟨hbal, hseed⟩
    | @tail b c hrest hstep ih =>
      obtain ⟨hb, hS⟩ := ih
      refine ⟨reducePair_mem_parikhEquivalent _ _ c hstep, ?_⟩
      intro κ hκ
      have hbalsub : ParikhEquivalent (substituteWord σ b.1) (substituteWord σ b.2) :=
        hb.substituteWord σ
      have h1 := contact_component_T hbalsub hstep hκ
      obtain ⟨κ0, hκ0, s, t, hs, ht, heq⟩ := contact_subst_T h1
      rw [heq]
      exact hclosed κ0 (hS κ0 hκ0) s t hs ht
  rintro ⟨q, hq, a, rfl⟩
  obtain ⟨_, hS⟩ := key _ hq
  exact hstall a (hS _ (contact_coin_T a))

theorem contact_subst_conv_T {σ : Substitution A} {u v : List A} {κ : Vtx A} (h : ContactT u v κ)
    (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length) :
    ContactT (substituteWord σ u) (substituteWord σ v) (liftV σ κ s t hs ht) := by
  obtain ⟨i, j, hi, hj, hκ⟩ := h
  subst hκ
  simp only at hs ht
  obtain ⟨k, hk, h1, h2⟩ := subst_take_conv σ u i s hi hs
  obtain ⟨k', hk', h1', h2'⟩ := subst_take_conv σ v j t hj ht
  refine ⟨k, k', hk, hk', ?_⟩
  have hE : diffE (substituteWord σ u) (substituteWord σ v) k k' =
      liftE σ (diffE u v i j) (u[i]'hi) (v[j]'hj) s t := by
    unfold diffE liftE
    rw [h1, h1', pv_append, pv_append, pv_subst, pv_subst, Mv_sub]
    abel
  simp only [liftV, hE, h2, h2']

theorem coin_of_contact_T {U V : List A} (hb : ParikhEquivalent U V) {c : A}
    (h : ContactT U V ((0 : A → ℤ), c, c)) : ([c], [c]) ∈ reducePair U V := by
  obtain ⟨i, j, hi, hj, hκ⟩ := h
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

/-- Finite digit sequences applied to a vertex. -/
def liftSeq (σ : Substitution A) : Vtx A → List (ℕ × ℕ) → Option (Vtx A)
  | κ, [] => some κ
  | κ, (s, t) :: ds =>
      if h : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length then
        liftSeq σ (liftV σ κ s t h.1 h.2) ds
      else none

theorem liftSeq_append (σ : Substitution A) (ds : List (ℕ × ℕ)) (d : ℕ × ℕ) :
    ∀ κ : Vtx A, liftSeq σ κ (ds ++ [d]) =
      (liftSeq σ κ ds).bind (fun κ' => liftSeq σ κ' [d]) := by
  induction ds with
  | nil => intro κ; simp [liftSeq]
  | cons x ds ih =>
    intro κ
    obtain ⟨s, t⟩ := x
    simp only [List.cons_append, liftSeq]
    by_cases h : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · simp only [h, and_self, dite_true]
      exact ih _
    · simp [h]

/-- The vertex of the pair of positions `(i, j)`. -/
def seedV (u v : List A) (i j : ℕ) (hi : i < u.length) (hj : j < v.length) : Vtx A :=
  (diffE u v i j, u[i]'hi, v[j]'hj)

/-- The lift-closure of the contacts of `(u, v)`, as an inductive predicate. -/
inductive CReachT (σ : Substitution A) (u v : List A) : Vtx A → Prop
  | seed {κ : Vtx A} : ContactT u v κ → CReachT σ u v κ
  | step {κ : Vtx A} : CReachT σ u v κ → ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length)
      (ht : t < (σ κ.2.2).length), CReachT σ u v (liftV σ κ s t hs ht)

theorem creachT_contact {σ : Substitution A} {u v : List A} {κ : Vtx A} (h : CReachT σ u v κ) :
    ∃ k : ℕ, ContactT ((substituteWord σ)^[k] u) ((substituteWord σ)^[k] v) κ := by
  induction h with
  | seed hc => exact ⟨0, by simpa using hc⟩
  | step _ s t hs ht ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact contact_subst_conv_T hk s t hs ht

theorem creachT_of_seq {σ : Substitution A} {u v : List A} :
    ∀ (ds : List (ℕ × ℕ)) (κ0 κ : Vtx A), CReachT σ u v κ0 → liftSeq σ κ0 ds = some κ →
      CReachT σ u v κ := by
  intro ds
  induction ds with
  | nil => intro κ0 κ h h2; simp [liftSeq] at h2; subst h2; exact h
  | cons x ds ih =>
    intro κ0 κ h h2
    obtain ⟨s, t⟩ := x
    simp only [liftSeq] at h2
    by_cases hst : s < (σ κ0.2.1).length ∧ t < (σ κ0.2.2).length
    · rw [dif_pos hst] at h2
      exact ih _ _ (CReachT.step h s t hst.1 hst.2) h2
    · rw [dif_neg hst] at h2; simp at h2

theorem seq_of_creachT {σ : Substitution A} {u v : List A} {κ : Vtx A} (h : CReachT σ u v κ) :
    ∃ (i j : ℕ) (hi : i < u.length) (hj : j < v.length) (ds : List (ℕ × ℕ)),
      liftSeq σ (seedV u v i j hi hj) ds = some κ := by
  induction h with
  | seed hc =>
    obtain ⟨i, j, hi, hj, rfl⟩ := hc
    exact ⟨i, j, hi, hj, [], rfl⟩
  | @step κ _ s t hs ht ih =>
    obtain ⟨i, j, hi, hj, ds, hds⟩ := ih
    refine ⟨i, j, hi, hj, ds ++ [(s, t)], ?_⟩
    rw [liftSeq_append, hds]
    simp [liftSeq, hs, ht]

/-- **Coincidence is stall-reachability in the lift-closure: universal form.** -/
theorem reaches_iff_stall_T (σ : Substitution A) {u v : List A} (hirr : reducePair u v = [(u, v)]) :
    ReachesCoincidence σ (u, v) ↔ ∃ c : A, CReachT σ u v ((0 : A → ℤ), c, c) := by
  have hbal : ParikhEquivalent u v :=
    reducePair_mem_parikhEquivalent u v (u, v) (by rw [hirr]; simp)
  constructor
  · intro hR
    by_contra hno
    push_neg at hno
    exact contact_obstruction_T (σ := σ) {κ | CReachT σ u v κ}
      (fun κ hκ s t hs ht => CReachT.step hκ s t hs ht) (fun c hc => hno c hc) hbal
      (fun κ hκ => CReachT.seed hκ) hR
  · rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := creachT_contact hc
    have hbk := iterate_balanced σ hbal k
    have hmem := coin_of_contact_T hbk hk
    have hdesc := descend_of_irreducible σ u v hirr k _ hmem
    exact ⟨_, hdesc, c, rfl⟩

/-- **The universal theorem: coincidence is a finite graph-directed radix expansion of `0`.**  For every substitution and every
irreducible balanced pair, the pair reaches a coincidence iff some pair of positions and some finite sequence of digits
`(s, t)` carries the vertex `(E₀, uᵢ, v_j)` to `(0, c, c)` under `(E, a, b) ↦ (M E + c(a, b, s, t), σ a [s], σ b [t])`. -/
theorem reaches_iff_expansion (σ : Substitution A) {u v : List A} (hirr : reducePair u v = [(u, v)]) :
    ReachesCoincidence σ (u, v) ↔
      ∃ (c : A) (i j : ℕ) (hi : i < u.length) (hj : j < v.length) (ds : List (ℕ × ℕ)),
        liftSeq σ (seedV u v i j hi hj) ds = some ((0 : A → ℤ), c, c) := by
  rw [reaches_iff_stall_T σ hirr]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨i, j, hi, hj, ds, hds⟩ := seq_of_creachT hc
    exact ⟨c, i, j, hi, hj, ds, hds⟩
  · rintro ⟨c, i, j, hi, hj, ds, hds⟩
    exact ⟨c, creachT_of_seq ds _ _ (CReachT.seed ⟨i, j, hi, hj, rfl⟩) hds⟩

/-- The swap seeds. -/
theorem swap_reaches_iff_expansion (σ : Substitution A) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence σ ([a, b], [b, a]) ↔
      ∃ (c : A) (i j : ℕ) (hi : i < ([a, b] : List A).length) (hj : j < ([b, a] : List A).length)
        (ds : List (ℕ × ℕ)), liftSeq σ (seedV [a, b] [b, a] i j hi hj) ds = some ((0 : A → ℤ), c, c) :=
  reaches_iff_expansion σ (swap_irreducible hab)



/-! ### The closure presented -/

section closure

open Foundations.Substitutions.Dynamics.ContactCone (Mn Mn_succ Mn_add)

/-- The translation applied by one digit: `liftV` adds this to the image of the vector under `M`. -/
def edgeVec (σ : Substitution A) (κ : Vtx A) (s t : ℕ) : A → ℤ :=
  pv ((σ κ.2.1).take s) - pv ((σ κ.2.2).take t)

theorem liftV_fst (σ : Substitution A) (κ : Vtx A) (s t : ℕ) (hs : s < (σ κ.2.1).length)
    (ht : t < (σ κ.2.2).length) : (liftV σ κ s t hs ht).1 = Mv σ κ.1 + edgeVec σ κ s t := by
  simp only [liftV, liftE, edgeVec]
  abel

/-- The translation at step `m` of a digit path from `κ`. -/
def stepVec (σ : Substitution A) (κ : Vtx A) (ds : List (ℕ × ℕ)) (m : ℕ) : A → ℤ :=
  match liftSeq σ κ (ds.take m) with
  | some κm => edgeVec σ κm (ds.getD m (0, 0)).1 (ds.getD m (0, 0)).2
  | none => 0

theorem Mv_sum (σ : Substitution A) (S : Finset ℕ) (f : ℕ → A → ℤ) :
    Mv σ (∑ m ∈ S, f m) = ∑ m ∈ S, Mv σ (f m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Mv_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Mv_add, ih]

/-- **The explicit form of a digit path (numeration-system form).**  After `k` digits the vector is
`M^k E₀ + Σ_{m<k} M^{k-1-m} c_m`, `c_m` the translation of step `m`. -/
theorem liftSeq_unroll (σ : Substitution A) (κ : Vtx A) :
    ∀ (ds : List (ℕ × ℕ)) (κ' : Vtx A), liftSeq σ κ ds = some κ' →
      κ'.1 = Mn σ ds.length κ.1 +
        ∑ m ∈ Finset.range ds.length, Mn σ (ds.length - 1 - m) (stepVec σ κ ds m) := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => intro κ' h; simp [liftSeq] at h; subst h; simp [Mn]
  | append_singleton ds d ih =>
    intro κ' h
    rw [liftSeq_append] at h
    cases hds : liftSeq σ κ ds with
    | none => rw [hds] at h; simp at h
    | some κ0 =>
      rw [hds] at h
      obtain ⟨s, t⟩ := d
      simp only [Option.bind_some, liftSeq] at h
      by_cases hst : s < (σ κ0.2.1).length ∧ t < (σ κ0.2.2).length
      · rw [dif_pos hst] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [liftV_fst]
        have hih := ih κ0 hds
        set n := ds.length with hn
        have hlen : (ds ++ [(s, t)]).length = n + 1 := by simp [hn]
        rw [hlen]
        have hlast : stepVec σ κ (ds ++ [(s, t)]) n = edgeVec σ κ0 s t := by
          simp [stepVec, hds, hn]
        have hcongr : ∀ m ∈ Finset.range n,
            stepVec σ κ (ds ++ [(s, t)]) m = stepVec σ κ ds m := by
          intro m hm
          have hm' : m < n := Finset.mem_range.1 hm
          simp [stepVec, List.take_append_of_le_length (by omega : m ≤ ds.length),
            List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : m < ds.length)]
        have hsum : ∑ m ∈ Finset.range (n + 1), Mn σ (n + 1 - 1 - m) (stepVec σ κ (ds ++ [(s, t)]) m) =
            Mv σ (∑ m ∈ Finset.range n, Mn σ (n - 1 - m) (stepVec σ κ ds m)) + edgeVec σ κ0 s t := by
          rw [Finset.sum_range_succ, hlast, Mv_sum]
          have hmid : ∑ m ∈ Finset.range n, Mn σ (n + 1 - 1 - m) (stepVec σ κ (ds ++ [(s, t)]) m) =
              ∑ m ∈ Finset.range n, Mv σ (Mn σ (n - 1 - m) (stepVec σ κ ds m)) := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            have hm' : m < n := Finset.mem_range.1 hm
            rw [hcongr m hm]
            have : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
            rw [this, Mn_succ]
          rw [hmid]
          simp [Mn]
        rw [hsum, hih, Mv_add, ← Mn_succ]
        abel
      · rw [dif_neg hst] at h; simp at h

/-- **The closure, as the least solution of a fibre system.**  `κ = (E, a, b)` is in the closure iff it is a contact of the
seed or the image of a closure element under a digit; equivalently iff a finite digit path from a contact of the seed
ends at `κ`. -/
theorem closure_iff_path (σ : Substitution A) (u v : List A) (κ : Vtx A) :
    CReachT σ u v κ ↔ ∃ (i j : ℕ) (hi : i < u.length) (hj : j < v.length) (ds : List (ℕ × ℕ)),
      liftSeq σ (seedV u v i j hi hj) ds = some κ := by
  constructor
  · exact seq_of_creachT
  · rintro ⟨i, j, hi, hj, ds, hds⟩
    exact creachT_of_seq ds _ _ (CReachT.seed ⟨i, j, hi, hj, rfl⟩) hds

end closure



/-! ### Pumping: the affine-orbit identity -/

section pumping

open Foundations.Substitutions.Dynamics.ContactCone (Mn Mn_succ Mn_succ' Mn_add)

theorem liftSeq_append_list (σ : Substitution A) (ds es : List (ℕ × ℕ)) :
    ∀ κ : Vtx A, liftSeq σ κ (ds ++ es) = (liftSeq σ κ ds).bind (fun κ' => liftSeq σ κ' es) := by
  induction ds with
  | nil => intro κ; simp [liftSeq]
  | cons x ds ih =>
    intro κ
    obtain ⟨s, t⟩ := x
    simp only [List.cons_append, liftSeq]
    by_cases h : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · simp only [h, and_self, dite_true]
      exact ih _
    · simp [h]

theorem Mn_sum (σ : Substitution A) (n : ℕ) (S : Finset ℕ) (f : ℕ → A → ℤ) :
    Mn σ n (∑ m ∈ S, f m) = ∑ m ∈ S, Mn σ n (f m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction n with
    | zero => rfl
    | succ n ih => rw [Mn_succ, ih, Mv_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Mn_add, ih]

theorem Mn_sub (σ : Substitution A) (n : ℕ) (F G : A → ℤ) : Mn σ n (F - G) = Mn σ n F - Mn σ n G := by
  have h := Mn_add σ n (F - G) G
  rw [sub_add_cancel] at h
  rw [h]; abel

/-- **Translation invariance of the digit action**: two vertices with the same letters follow the same digit path, and
their vectors stay apart by `M^k` of their initial difference. -/
theorem liftSeq_shift (σ : Substitution A) :
    ∀ (ds : List (ℕ × ℕ)) (κ κ'' κ' : Vtx A), κ.2 = κ''.2 → liftSeq σ κ ds = some κ' →
      ∃ κ''' : Vtx A, liftSeq σ κ'' ds = some κ''' ∧ κ'''.2 = κ'.2 ∧
        κ'''.1 = κ'.1 + Mn σ ds.length (κ''.1 - κ.1) := by
  intro ds
  induction ds with
  | nil =>
    intro κ κ'' κ' hl h
    simp [liftSeq] at h
    subst h
    exact ⟨κ'', by simp [liftSeq], hl.symm, by simp [Mn]⟩
  | cons x ds ih =>
    intro κ κ'' κ' hl h
    obtain ⟨s, t⟩ := x
    simp only [liftSeq] at h
    have hv : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length := by
      by_contra hn; rw [dif_neg hn] at h; simp at h
    rw [dif_pos hv] at h
    have hv'' : s < (σ κ''.2.1).length ∧ t < (σ κ''.2.2).length := by rw [← hl]; exact hv
    have hl1 : (liftV σ κ s t hv.1 hv.2).2 = (liftV σ κ'' s t hv''.1 hv''.2).2 := by
      simp [liftV, hl]
    obtain ⟨κ3, h3, hl3, hE3⟩ := ih _ _ _ hl1 h
    refine ⟨κ3, ?_, hl3, ?_⟩
    · simp only [liftSeq]; rw [dif_pos hv'']; exact h3
    · rw [hE3]
      have hE : (liftV σ κ'' s t hv''.1 hv''.2).1 - (liftV σ κ s t hv.1 hv.2).1 =
          Mv σ (κ''.1 - κ.1) := by
        rw [liftV_fst, liftV_fst, Mv_sub]
        have : edgeVec σ κ'' s t = edgeVec σ κ s t := by
          simp [edgeVec, hl]
        rw [this]; abel
      rw [hE, List.length_cons, ← Mn_succ']

/-- Repeat a digit block `n` times. -/
def repeatDigits (w : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => repeatDigits w n ++ w

/-- **The pumping identity.**  If the digit block `w` carries `κ₀` to a vertex `κ₁` with the same letters, then repeating `w`
`n` times is always defined, returns to the same letters, and the vector is
`E_n = Lⁿ E₀ + Σ_{j<n} Lʲ t`, with `L = M^{|w|}` and `t = E₁ - L E₀` the translation of the block. -/
theorem pumping (σ : Substitution A) (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ))
    (h1 : liftSeq σ κ0 w = some κ1) (hl : κ1.2 = κ0.2) :
    ∀ n : ℕ, ∃ κn : Vtx A, liftSeq σ κ0 (repeatDigits w n) = some κn ∧ κn.2 = κ0.2 ∧
      κn.1 = Mn σ (w.length * n) κ0.1 +
        ∑ j ∈ Finset.range n, Mn σ (w.length * j) (κ1.1 - Mn σ w.length κ0.1) := by
  intro n
  induction n with
  | zero => exact ⟨κ0, by simp [repeatDigits, liftSeq], rfl, by simp [Mn]⟩
  | succ n ih =>
    obtain ⟨κn, hn, hln, hEn⟩ := ih
    obtain ⟨κ3, h3, hl3, hE3⟩ := liftSeq_shift σ w κ0 κn κ1 hln.symm h1
    refine ⟨κ3, ?_, by rw [hl3, hl], ?_⟩
    · simp only [repeatDigits]
      rw [liftSeq_append_list, hn]
      simpa using h3
    · have hcomp : ∀ a b (F : A → ℤ), Mn σ a (Mn σ b F) = Mn σ (a + b) F := by
        intro a b F
        exact (Function.iterate_add_apply (Mv σ) a b F).symm
      set t := κ1.1 - Mn σ w.length κ0.1 with ht
      have hdec : κ1.1 = t + Mn σ w.length κ0.1 := by rw [ht]; abel
      have e1 : Mn σ w.length (Mn σ (w.length * n) κ0.1) = Mn σ (w.length * (n + 1)) κ0.1 := by
        rw [hcomp]; congr 1; ring
      have e2 : ∀ j, Mn σ w.length (Mn σ (w.length * j) t) = Mn σ (w.length * (j + 1)) t := by
        intro j; rw [hcomp]; congr 1; ring
      rw [hE3, hEn, Finset.sum_range_succ', Mn_sub, Mn_add, Mn_sum, e1]
      simp only [e2, Nat.mul_zero]
      rw [hdec]
      have h0 : Mn σ 0 t = t := rfl
      rw [h0]
      abel


theorem Mn_comp (σ : Substitution A) (a b : ℕ) (F : A → ℤ) : Mn σ a (Mn σ b F) = Mn σ (a + b) F :=
  (Function.iterate_add_apply (Mv σ) a b F).symm

/-- **The orbit form.**  If the cycle translation is `t = E* - L E*` (the affine map `E ↦ L E + t` has the fixed point `E*`),
then the pumped vectors are the linear orbit of `L = M^{|w|}` around `E*`: `E_n - E* = Lⁿ (E₀ - E*)`. -/
theorem pumping_orbit (σ : Substitution A) (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ))
    (h1 : liftSeq σ κ0 w = some κ1) (hl : κ1.2 = κ0.2) (Es : A → ℤ)
    (hE : κ1.1 - Mn σ w.length κ0.1 = Es - Mn σ w.length Es) (n : ℕ) :
    ∃ κn : Vtx A, liftSeq σ κ0 (repeatDigits w n) = some κn ∧ κn.2 = κ0.2 ∧
      κn.1 - Es = Mn σ (w.length * n) (κ0.1 - Es) := by
  obtain ⟨κn, hn, hln, hEn⟩ := pumping σ κ0 κ1 w h1 hl n
  refine ⟨κn, hn, hln, ?_⟩
  rw [hEn, hE, Mn_sub]
  have htel : ∑ j ∈ Finset.range n, Mn σ (w.length * j) (Es - Mn σ w.length Es) =
      Es - Mn σ (w.length * n) Es := by
    have hstep : ∀ j, Mn σ (w.length * j) (Es - Mn σ w.length Es) =
        Mn σ (w.length * j) Es - Mn σ (w.length * (j + 1)) Es := by
      intro j
      rw [Mn_sub, Mn_comp]
      rfl
    rw [Finset.sum_congr rfl (fun j _ => hstep j)]
    have := Finset.sum_range_sub' (fun j => Mn σ (w.length * j) Es) n
    have h0 : Mn σ 0 Es = Es := rfl
    simpa [h0] using this
  rw [htel]
  abel

/-- **The ray form.**  If `L` fixes both the start vector and the cycle translation, the pumped vectors form a ray. -/
theorem pumping_ray (σ : Substitution A) (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ))
    (h1 : liftSeq σ κ0 w = some κ1) (hl : κ1.2 = κ0.2)
    (hfix0 : Mn σ w.length κ0.1 = κ0.1) (hfixt : Mn σ w.length (κ1.1 - κ0.1) = κ1.1 - κ0.1) (n : ℕ) :
    ∃ κn : Vtx A, liftSeq σ κ0 (repeatDigits w n) = some κn ∧ κn.2 = κ0.2 ∧
      κn.1 = κ0.1 + n • (κ1.1 - κ0.1) := by
  obtain ⟨κn, hn, hln, hEn⟩ := pumping σ κ0 κ1 w h1 hl n
  refine ⟨κn, hn, hln, ?_⟩
  have ht : κ1.1 - Mn σ w.length κ0.1 = κ1.1 - κ0.1 := by rw [hfix0]
  have hpow : ∀ j, Mn σ (w.length * j) (κ1.1 - κ0.1) = κ1.1 - κ0.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show w.length * (j + 1) = w.length + w.length * j by ring, ← Mn_comp, ih, hfixt]
  have hpow0 : ∀ j, Mn σ (w.length * j) κ0.1 = κ0.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show w.length * (j + 1) = w.length + w.length * j by ring, ← Mn_comp, ih]
      exact hfix0
  rw [hEn, ht, hpow0 n]
  simp only [hpow, Finset.sum_const, Finset.card_range]

/-- A cycle with nonzero translation fixed by `L` produces infinitely many distinct closure vectors. -/
theorem pumping_injective (σ : Substitution A) (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ))
    (h1 : liftSeq σ κ0 w = some κ1) (hl : κ1.2 = κ0.2)
    (hfix0 : Mn σ w.length κ0.1 = κ0.1) (hfixt : Mn σ w.length (κ1.1 - κ0.1) = κ1.1 - κ0.1)
    (hne : κ1.1 - κ0.1 ≠ 0) (n m : ℕ) (κn κm : Vtx A)
    (hn : liftSeq σ κ0 (repeatDigits w n) = some κn) (hm : liftSeq σ κ0 (repeatDigits w m) = some κm)
    (hnm : κn.1 = κm.1) : n = m := by
  obtain ⟨κn', hn', _, hEn⟩ := pumping_ray σ κ0 κ1 w h1 hl hfix0 hfixt n
  obtain ⟨κm', hm', _, hEm⟩ := pumping_ray σ κ0 κ1 w h1 hl hfix0 hfixt m
  rw [hn] at hn'; rw [hm] at hm'
  simp only [Option.some.injEq] at hn' hm'
  subst hn'; subst hm'
  rw [hEn, hEm] at hnm
  set δ := κ1.1 - κ0.1 with hδ
  have hcancel : n • δ = m • δ := add_left_cancel hnm
  obtain ⟨x, hx⟩ : ∃ x, δ x ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  have h2 : (n : ℤ) * δ x = (m : ℤ) * δ x := by
    have := congrFun hcancel x
    simpa [Pi.smul_apply, nsmul_eq_mul] using this
  have h3 : (n : ℤ) = m := mul_right_cancel₀ hx h2
  exact_mod_cast h3

end pumping

end Foundations.Substitutions.Dynamics.ContactUniversal

#print axioms Foundations.Substitutions.Dynamics.ContactUniversal.pumping
#print axioms Foundations.Substitutions.Dynamics.ContactUniversal.pumping_orbit
#print axioms Foundations.Substitutions.Dynamics.ContactUniversal.pumping_ray
#print axioms Foundations.Substitutions.Dynamics.ContactUniversal.pumping_injective
