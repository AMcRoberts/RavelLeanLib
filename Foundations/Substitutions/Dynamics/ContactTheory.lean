import Foundations.Substitutions.Dynamics.CoincidenceObstruction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Contact theory for a substitution with a positive real eigenweight

Let `Λ : A → ℝ` be positive with `Λ(σ c) = θ · Λ c` (the weights of the images of `c` add up to `θ` times the weight
of `c`, `θ > 0`).  Lay a pair of words `(u, v)` out in `Λ`-time.  A *contact* of `(u, v)` is a pair of overlapping
tiles, recorded as `(E, a, b)`: `E` is the integer vector of letter-count differences of the two prefixes before the
tiles, `a, b` the letters.  Overlap depends on `(E, a, b)` only, through `d = Σ Λ x · E x`: the tiles overlap iff
`-Λ a < d < Λ b`.

* `contact_subst`: every contact of `(σ u, σ v)` is the *lift* `(M E + c, σ a [s], σ b [t])` of a contact of `(u, v)`.
* `contact_component`: every contact of a component of `reducePair U V` is a contact of `(U, V)`.
* a coincidence component `([c], [c])` has the contact `(0, c, c)`.

Only lists, letter counts and real-number inequalities enter the proofs.  The weight is a *structure*
(`Weight σ`); the checkable rational certificate that produces one is in `WeightCertificate`.
-/

namespace Foundations.Substitutions.Dynamics.ContactTheory

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.CoincidenceObstruction Foundations.Substitutions.Dynamics.TileAlignment

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ### letter-count vectors -/

/-- Letter counts of a word as an integer vector. -/
def pv (w : List A) : A → ℤ := fun x => (w.count x : ℤ)

@[simp] theorem pv_nil : pv ([] : List A) = 0 := by
  funext x; simp [pv]

theorem pv_append (u v : List A) : pv (u ++ v) = pv u + pv v := by
  funext x; simp [pv]

theorem pv_cons (a : A) (w : List A) : pv (a :: w) = Pi.single a 1 + pv w := by
  funext x
  by_cases h : a = x
  · subst h; simp [pv, List.count_cons, add_comm]
  · simp [pv, List.count_cons, h, Pi.single_apply, Ne.symm h]

/-- The incidence matrix of `σ` acting on integer vectors. -/
def Mv (σ : Substitution A) (E : A → ℤ) : A → ℤ := fun x => ∑ c, ((σ c).count x : ℤ) * E c

theorem Mv_add (σ : Substitution A) (E F : A → ℤ) : Mv σ (E + F) = Mv σ E + Mv σ F := by
  funext x; simp [Mv, mul_add, Finset.sum_add_distrib]

theorem Mv_sub (σ : Substitution A) (E F : A → ℤ) : Mv σ (E - F) = Mv σ E - Mv σ F := by
  funext x; simp [Mv, mul_sub, Finset.sum_sub_distrib]

theorem Mv_zero (σ : Substitution A) : Mv σ 0 = 0 := by
  funext x; simp [Mv]

theorem Mv_single (σ : Substitution A) (a : A) : Mv σ (Pi.single a 1) = pv (σ a) := by
  funext x
  simp [Mv, pv, Pi.single_apply]

theorem Mv_nsmul (σ : Substitution A) (n : ℕ) (E : A → ℤ) : Mv σ (n • E) = n • Mv σ E := by
  funext x
  simp [Mv, Finset.mul_sum, mul_left_comm]

/-- The letter counts of the image of a word are the incidence matrix applied to its letter counts. -/
theorem pv_subst (σ : Substitution A) (w : List A) : pv (WordSubstitution.substituteWord σ w) = Mv σ (pv w) := by
  induction w with
  | nil => simp [WordSubstitution.substituteWord, Mv_zero]
  | cons a w ih =>
    have : WordSubstitution.substituteWord σ (a :: w) = σ a ++ WordSubstitution.substituteWord σ w := by simp [WordSubstitution.substituteWord]
    rw [this, pv_append, ih, pv_cons, Mv_add, Mv_single]

/-! ### real weights -/

/-- `Λ`-length of a word. -/
def wt (Λ : A → ℝ) (w : List A) : ℝ := (w.map Λ).sum

theorem wt_append (Λ : A → ℝ) (u v : List A) : wt Λ (u ++ v) = wt Λ u + wt Λ v := by
  simp [wt, List.sum_append]

theorem wt_nonneg {Λ : A → ℝ} (h : ∀ a, 0 ≤ Λ a) (w : List A) : 0 ≤ wt Λ w := by
  unfold wt
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact h b)

/-- Weighted sum of an integer vector. -/
def lamE (Λ : A → ℝ) (E : A → ℤ) : ℝ := ∑ x, Λ x * (E x : ℝ)

theorem lamE_add (Λ : A → ℝ) (E F : A → ℤ) : lamE Λ (E + F) = lamE Λ E + lamE Λ F := by
  simp [lamE, mul_add, Finset.sum_add_distrib]

theorem lamE_sub (Λ : A → ℝ) (E F : A → ℤ) : lamE Λ (E - F) = lamE Λ E - lamE Λ F := by
  simp [lamE, mul_sub, Finset.sum_sub_distrib]

theorem lamE_nsmul (Λ : A → ℝ) (n : ℕ) (E : A → ℤ) : lamE Λ (n • E) = n • lamE Λ E := by
  simp [lamE, Finset.mul_sum, mul_left_comm]

theorem lamE_single (Λ : A → ℝ) (a : A) : lamE Λ (Pi.single a 1) = Λ a := by
  simp [lamE, Pi.single_apply]

theorem lamE_pv (Λ : A → ℝ) (w : List A) : lamE Λ (pv w) = wt Λ w := by
  induction w with
  | nil => simp [lamE, wt]
  | cons a w ih =>
    rw [pv_cons, lamE_add, lamE_single, ih]
    simp [wt]

/-- A positive real eigenweight: `Λ(σ c) = θ Λ c`. -/
structure Weight (σ : Substitution A) where
  Λ : A → ℝ
  θ : ℝ
  pos : ∀ a, 0 < Λ a
  θ_pos : 0 < θ
  hθ : ∀ c, wt Λ (σ c) = θ * Λ c

theorem wt_subst {σ : Substitution A} (W : Weight σ) (w : List A) :
    wt W.Λ (WordSubstitution.substituteWord σ w) = W.θ * wt W.Λ w := by
  induction w with
  | nil => simp [WordSubstitution.substituteWord, wt]
  | cons a w ih =>
    have : WordSubstitution.substituteWord σ (a :: w) = σ a ++ WordSubstitution.substituteWord σ w := by simp [WordSubstitution.substituteWord]
    rw [this, wt_append, ih, W.hθ]
    simp [wt, mul_add]

theorem lamE_Mv {σ : Substitution A} (W : Weight σ) (E : A → ℤ) :
    lamE W.Λ (Mv σ E) = W.θ * lamE W.Λ E := by
  have key : ∀ c, ∑ x, W.Λ x * (((σ c).count x : ℤ) : ℝ) = W.θ * W.Λ c := by
    intro c
    have h := W.hθ c
    have h2 := lamE_pv W.Λ (σ c)
    simp only [lamE, pv] at h2
    rw [← h, ← h2]
  calc lamE W.Λ (Mv σ E) = ∑ x, W.Λ x * (((∑ c, ((σ c).count x : ℤ) * E c : ℤ) : ℝ)) := rfl
    _ = ∑ c, (∑ x, W.Λ x * (((σ c).count x : ℤ) : ℝ)) * (E c : ℝ) := by
        simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring
    _ = ∑ c, (W.θ * W.Λ c) * (E c : ℝ) := by simp only [key]
    _ = W.θ * lamE W.Λ E := by
        simp only [lamE, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        ring

/-! ### a position of the image lies in the image of one letter -/

theorem subst_take (σ : Substitution A) :
    ∀ (u : List A) (k : ℕ) (hk : k < (WordSubstitution.substituteWord σ u).length),
      ∃ (i s : ℕ) (hi : i < u.length) (hs : s < (σ (u[i]'hi)).length),
        (WordSubstitution.substituteWord σ u).take k = WordSubstitution.substituteWord σ (u.take i) ++ (σ (u[i]'hi)).take s ∧
        (WordSubstitution.substituteWord σ u)[k]'hk = (σ (u[i]'hi))[s]'hs := by
  intro u
  induction u with
  | nil => intro k hk; simp [WordSubstitution.substituteWord] at hk
  | cons a u ih =>
    intro k hk
    have hsub : WordSubstitution.substituteWord σ (a :: u) = σ a ++ WordSubstitution.substituteWord σ u := by simp [WordSubstitution.substituteWord]
    by_cases hka : k < (σ a).length
    · refine ⟨0, k, by simp, by simpa using hka, ?_, ?_⟩
      · rw [hsub, List.take_append_of_le_length hka.le]; simp [WordSubstitution.substituteWord]
      · simp only [hsub, List.getElem_append_left hka]
        simp
    · push_neg at hka
      have hk' : k - (σ a).length < (WordSubstitution.substituteWord σ u).length := by
        rw [hsub, List.length_append] at hk; omega
      obtain ⟨i, s, hi, hs, h1, h2⟩ := ih (k - (σ a).length) hk'
      refine ⟨i + 1, s, by simpa using hi, by simpa using hs, ?_, ?_⟩
      · rw [hsub, List.take_append, List.take_of_length_le hka, h1]
        simp [WordSubstitution.substituteWord, List.take_succ_cons]
      · have hk2 : (σ a).length ≤ k := hka
        simp only [hsub]
        rw [List.getElem_append_right hk2]
        simpa using h2

theorem wt_take_add {Λ : A → ℝ} (hΛ : ∀ a, 0 ≤ Λ a) (w : List A) (s : ℕ) (hs : s < w.length) :
    wt Λ (w.take s) + Λ (w[s]'hs) ≤ wt Λ w := by
  have h1 : w = w.take s ++ w.drop s := (List.take_append_drop s w).symm
  have h2 : w.drop s = w[s]'hs :: w.drop (s + 1) := List.drop_eq_getElem_cons hs
  have h3 : wt Λ w = wt Λ (w.take s) + wt Λ (w[s]'hs :: w.drop (s + 1)) := by
    conv_lhs => rw [h1, h2]
    exact wt_append Λ _ _
  have h4 : wt Λ (w[s]'hs :: w.drop (s + 1)) = Λ (w[s]'hs) + wt Λ (w.drop (s + 1)) := by
    simp only [wt, List.map_cons, List.sum_cons]
  have h5 := wt_nonneg hΛ (w.drop (s + 1))
  linarith

/-! ### contacts and the lift -/

/-- A contact record: letter-count difference and the two letters. -/
abbrev Vtx (A : Type*) := (A → ℤ) × A × A

/-- Two tiles of weights `Λ a`, `Λ b` whose start times differ by `d = lamE E` overlap iff `-Λ a < d < Λ b`. -/
def ov (Λ : A → ℝ) (κ : Vtx A) : Prop :=
  -(Λ κ.2.1) < lamE Λ κ.1 ∧ lamE Λ κ.1 < Λ κ.2.2

def diffE (u v : List A) (i j : ℕ) : A → ℤ := pv (u.take i) - pv (v.take j)

/-- The contacts of a pair of words: overlapping tile pairs, recorded by their letter-count difference. -/
def Contact (Λ : A → ℝ) (u v : List A) (κ : Vtx A) : Prop :=
  ∃ (i j : ℕ) (hi : i < u.length) (hj : j < v.length),
    κ = (diffE u v i j, u[i]'hi, v[j]'hj) ∧ ov Λ κ

/-- The lift of a contact `(E, a, b)` to the pair of children at offsets `s` in `σ a`, `t` in `σ b`. -/
def liftE (σ : Substitution A) (E : A → ℤ) (a b : A) (s t : ℕ) : A → ℤ :=
  Mv σ E + pv ((σ a).take s) - pv ((σ b).take t)

/-- **The lift.**  Every contact of `(σ u, σ v)` is the lift of a contact of `(u, v)`. -/
theorem contact_subst {σ : Substitution A} (W : Weight σ) {u v : List A} {κ' : Vtx A}
    (h : Contact W.Λ (WordSubstitution.substituteWord σ u) (WordSubstitution.substituteWord σ v) κ') :
    ∃ κ : Vtx A, Contact W.Λ u v κ ∧
      ∃ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
        κ' = (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) := by
  obtain ⟨k, k', hk, hk', hκ', hov'⟩ := h
  obtain ⟨i, s, hi, hs, h1, h2⟩ := subst_take σ u k hk
  obtain ⟨j, t, hj, ht, h1', h2'⟩ := subst_take σ v k' hk'
  set a := u[i]'hi with ha
  set b := v[j]'hj with hb
  have hE : diffE (WordSubstitution.substituteWord σ u) (WordSubstitution.substituteWord σ v) k k' =
      liftE σ (diffE u v i j) a b s t := by
    unfold diffE liftE
    rw [h1, h1', pv_append, pv_append, pv_subst, pv_subst, Mv_sub]
    abel
  have hκ'' : κ' = (liftE σ (diffE u v i j) a b s t, (σ a)[s]'hs, (σ b)[t]'ht) := by
    rw [hκ', hE]
    simp only [h2, h2']
    rfl
  refine ⟨(diffE u v i j, a, b), ⟨i, j, hi, hj, rfl, ?_⟩, s, t, hs, ht, hκ''⟩
  have hov2 := hov'
  rw [hκ''] at hov2
  simp only [ov] at hov2 ⊢
  obtain ⟨hl, hr⟩ := hov2
  have hlam : lamE W.Λ (liftE σ (diffE u v i j) a b s t) =
      W.θ * lamE W.Λ (diffE u v i j) + wt W.Λ ((σ a).take s) - wt W.Λ ((σ b).take t) := by
    unfold liftE
    rw [lamE_sub, lamE_add, lamE_Mv, lamE_pv, lamE_pv]
  rw [hlam] at hl hr
  have hnn : ∀ x, 0 ≤ W.Λ x := fun x => (W.pos x).le
  have hsa := wt_take_add hnn (σ a) s hs
  have htb := wt_take_add hnn (σ b) t ht
  rw [W.hθ a] at hsa
  rw [W.hθ b] at htb
  have h0s := wt_nonneg hnn ((σ a).take s)
  have h0t := wt_nonneg hnn ((σ b).take t)
  have hpa := W.pos a
  have hpb := W.pos b
  have hpa' := W.pos ((σ a)[s]'hs)
  have hpb' := W.pos ((σ b)[t]'ht)
  have hθ := W.θ_pos
  set d := lamE W.Λ (diffE u v i j) with hdd
  constructor
  · by_contra hcon
    push_neg at hcon
    have : W.θ * d ≤ W.θ * (-(W.Λ a)) := mul_le_mul_of_nonneg_left hcon hθ.le
    nlinarith
  · by_contra hcon
    push_neg at hcon
    have : W.θ * (W.Λ b) ≤ W.θ * d := mul_le_mul_of_nonneg_left hcon hθ.le
    nlinarith

/-! ### components of `reducePair` -/

theorem pe_append {a b c d : List A} (h1 : ParikhEquivalent a c) (h2 : ParikhEquivalent b d) :
    ParikhEquivalent (a ++ b) (c ++ d) := by
  unfold ParikhEquivalent at *
  funext x
  have e1 := congrFun h1 x
  have e2 := congrFun h2 x
  simp only [WordSubstitution.parikh_append] at *
  omega

theorem pe_flatten (L : List (List A × List A)) (h : ∀ p ∈ L, ParikhEquivalent p.1 p.2) :
    ParikhEquivalent (L.map Prod.fst).flatten (L.map Prod.snd).flatten := by
  induction L with
  | nil => unfold ParikhEquivalent; rfl
  | cons p L ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact pe_append (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem pv_eq_of_pe {x y : List A} (h : ParikhEquivalent x y) : pv x = pv y := by
  funext a
  have := congrFun h a
  simpa [pv, WordSubstitution.parikh] using this

theorem mem_reducePair_decomp {U V : List A} (hb : ParikhEquivalent U V) {c : List A × List A}
    (hc : c ∈ reducePair U V) :
    ∃ x y X Y : List A, U = x ++ c.1 ++ X ∧ V = y ++ c.2 ++ Y ∧ ParikhEquivalent x y := by
  obtain ⟨h1, h2, h3⟩ := reducePair_spec U V hb
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem hc
  rw [hL] at h1 h2 h3
  refine ⟨(L1.map Prod.fst).flatten, (L1.map Prod.snd).flatten, (L2.map Prod.fst).flatten,
    (L2.map Prod.snd).flatten, ?_, ?_, ?_⟩
  · rw [← h1]; simp
  · rw [← h2]; simp
  · exact pe_flatten L1 (fun p hp => h3 p (by simp [hp]))

theorem take_block (x w X : List A) (i : ℕ) (hi : i ≤ w.length) :
    (x ++ w ++ X).take (x.length + i) = x ++ w.take i := by
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.take_append_of_le_length hi]

theorem getElem_block (x w X : List A) (i : ℕ) (hi : i < w.length)
    (h : x.length + i < (x ++ w ++ X).length) :
    (x ++ w ++ X)[x.length + i]'h = w[i]'hi := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

/-- A contact of a component of `reducePair U V` is a contact of `(U, V)`. -/
theorem contact_component {Λ : A → ℝ} {U V : List A} (hb : ParikhEquivalent U V)
    {c : List A × List A} (hc : c ∈ reducePair U V) {κ : Vtx A}
    (h : Contact Λ c.1 c.2 κ) : Contact Λ U V κ := by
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
theorem contact_coin {Λ : A → ℝ} (hΛ : ∀ a, 0 < Λ a) (c : A) :
    Contact Λ [c] [c] ((0 : A → ℤ), c, c) := by
  refine ⟨0, 0, by simp, by simp, ?_, ?_⟩
  · simp [diffE]
  · have := hΛ c
    simp only [ov, lamE]
    simp
    linarith

/-! ### the obstruction theorem -/

/-- **Contact obstruction.**  A set of contacts that contains the contacts of the seed, is closed under the lift, and
contains no `(0, c, c)` forces the seed never to reach a coincidence. -/
theorem contact_obstruction {σ : Substitution A} (W : Weight σ) (S : Set (Vtx A))
    (hclosed : ∀ κ ∈ S, ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
      ov W.Λ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) →
      (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) ∈ S)
    (hstall : ∀ c : A, ((0 : A → ℤ), c, c) ∉ S)
    {p0 : List A × List A} (hbal : ParikhEquivalent p0.1 p0.2)
    (hseed : ∀ κ, Contact W.Λ p0.1 p0.2 κ → κ ∈ S) :
    ¬ ReachesCoincidence σ p0 := by
  have key : ∀ q, Relation.ReflTransGen (BalancedChild σ) p0 q →
      ParikhEquivalent q.1 q.2 ∧ ∀ κ, Contact W.Λ q.1 q.2 κ → κ ∈ S := by
    intro q hq
    induction hq with
    | refl => exact ⟨hbal, hseed⟩
    | @tail b c hrest hstep ih =>
      obtain ⟨hb, hS⟩ := ih
      refine ⟨reducePair_mem_parikhEquivalent _ _ c hstep, ?_⟩
      intro κ hκ
      have hbalsub : ParikhEquivalent (WordSubstitution.substituteWord σ b.1) (WordSubstitution.substituteWord σ b.2) :=
        hb.substituteWord σ
      have h1 := contact_component hbalsub hstep hκ
      obtain ⟨κ0, hκ0, s, t, hs, ht, heq⟩ := contact_subst W h1
      have hS0 := hS κ0 hκ0
      obtain ⟨i, j, hi, hj, hκ', hov⟩ := h1
      have hov2 : ov W.Λ (liftE σ κ0.1 κ0.2.1 κ0.2.2 s t, (σ κ0.2.1)[s]'hs, (σ κ0.2.2)[t]'ht) := by
        rw [← heq]; exact hov
      rw [heq]
      exact hclosed κ0 hS0 s t hs ht hov2
  rintro ⟨q, hq, a, rfl⟩
  obtain ⟨_, hS⟩ := key _ hq
  exact hstall a (hS _ (contact_coin W.pos a))



/-! ### Certificates by finite unions of rays

A *piece* is the set `{(B + n • δ, a, b) : n ∈ ℕ}` of contacts.  `δ = 0` gives single contacts (finite windows);
`δ ≠ 0` with `Λ δ = 0` gives a drift tower.  The checks are decidable and use only integer data and a decidable
over-approximation `ovA` of the overlap relation. -/

structure Piece (A : Type*) where
  B : A → ℤ
  δ : A → ℤ
  a : A
  b : A

def PieceSet (pcs : List (Piece A)) : Set (Vtx A) :=
  {κ | ∃ p ∈ pcs, ∃ n : ℕ, κ = (p.B + n • p.δ, p.a, p.b)}

/-- Closure of the pieces under the lift (decidable, given the decidable over-approximation `ovA` of overlap). -/
def closureOK (σ : Substitution A) (ovA : Vtx A → Bool) (pcs : List (Piece A)) : Bool :=
  pcs.all fun p =>
    (List.range (σ p.a).length).all fun s => (List.range (σ p.b).length).all fun t =>
      let E0 := liftE σ p.B p.a p.b s t
      let a' := (σ p.a).getD s p.a
      let b' := (σ p.b).getD t p.b
      !(ovA (E0, a', b')) ||
        pcs.any fun q => decide (q.a = a' ∧ q.b = b' ∧ q.δ = Mv σ p.δ ∧
          ∃ n, n < 64 ∧ E0 = q.B + n • q.δ)

/-- No piece contains a stall `(0, c, c)`.  Per piece: the letters differ, or `δ = 0` and `B ≠ 0`, or two coordinates
`x, y` with `δ y * B x ≠ δ x * B y` (the functional `δ y e_x - δ x e_y` kills the direction and does not vanish on `B`). -/
def stallOK (pcs : List (Piece A)) : Bool :=
  pcs.all fun p => decide (p.a ≠ p.b) ||
    decide ((∃ x : A, p.B x ≠ 0) ∧ ∀ x : A, p.δ x = 0) ||
    decide (∃ x y : A, p.δ y * p.B x ≠ p.δ x * p.B y)

def inPieces (pcs : List (Piece A)) (κ : Vtx A) : Bool :=
  pcs.any fun p => decide (p.a = κ.2.1 ∧ p.b = κ.2.2 ∧ ∃ n, n < 64 ∧ κ.1 = p.B + n • p.δ)

/-- All pairs of positions whose over-approximated overlap holds. -/
def contactList (ovA : Vtx A → Bool) (u v : List A) : List (Vtx A) :=
  (List.range u.length).flatMap fun i => (List.range v.length).flatMap fun j =>
    if h : i < u.length ∧ j < v.length then
      (if ovA (diffE u v i j, u[i]'h.1, v[j]'h.2) then [(diffE u v i j, u[i]'h.1, v[j]'h.2)] else [])
    else []

theorem contact_mem_list {Λ : A → ℝ} {ovA : Vtx A → Bool} (hovA : ∀ κ, ov Λ κ → ovA κ = true)
    {u v : List A} {κ : Vtx A} (h : Contact Λ u v κ) : κ ∈ contactList ovA u v := by
  obtain ⟨i, j, hi, hj, hκ, hov⟩ := h
  subst hκ
  simp only [contactList, List.mem_flatMap, List.mem_range]
  refine ⟨i, hi, j, hj, ?_⟩
  simp [hi, hj, hovA _ hov]

def seedOK (ovA : Vtx A → Bool) (pcs : List (Piece A)) (u v : List A) : Bool :=
  (contactList ovA u v).all fun κ => inPieces pcs κ

theorem pieceSet_closed {σ : Substitution A} (W : Weight σ) {ovA : Vtx A → Bool}
    (hovA : ∀ κ, ov W.Λ κ → ovA κ = true) (pcs : List (Piece A))
    (hker : ∀ p ∈ pcs, lamE W.Λ p.δ = 0) (h : closureOK σ ovA pcs = true) :
    ∀ κ ∈ PieceSet pcs, ∀ (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length),
      ov W.Λ (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) →
      (liftE σ κ.1 κ.2.1 κ.2.2 s t, (σ κ.2.1)[s]'hs, (σ κ.2.2)[t]'ht) ∈ PieceSet pcs := by
  rintro κ ⟨p, hp, n, rfl⟩ s t hs ht hov
  simp only at hs ht hov ⊢
  have hc := List.all_eq_true.1 h p hp
  have hs' : s ∈ List.range (σ p.a).length := List.mem_range.2 hs
  have ht' : t ∈ List.range (σ p.b).length := List.mem_range.2 ht
  have hc3 := List.all_eq_true.1 (List.all_eq_true.1 hc s hs') t ht'
  have hgs : (σ p.a).getD s p.a = (σ p.a)[s]'hs := by simp [List.getD_eq_getElem?_getD, hs]
  have hgt : (σ p.b).getD t p.b = (σ p.b)[t]'ht := by simp [List.getD_eq_getElem?_getD, ht]
  rw [hgs, hgt] at hc3
  have hlift : liftE σ (p.B + n • p.δ) p.a p.b s t = liftE σ p.B p.a p.b s t + n • Mv σ p.δ := by
    unfold liftE
    rw [Mv_add, Mv_nsmul]
    abel
  have hlamlift : lamE W.Λ (liftE σ (p.B + n • p.δ) p.a p.b s t) = lamE W.Λ (liftE σ p.B p.a p.b s t) := by
    rw [hlift, lamE_add, lamE_nsmul, lamE_Mv, hker p hp]
    simp
  have hov0 : ov W.Λ (liftE σ p.B p.a p.b s t, (σ p.a)[s]'hs, (σ p.b)[t]'ht) := by
    simp only [ov] at hov ⊢
    rw [← hlamlift]; exact hov
  have hovA0 := hovA _ hov0
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hc3
  rcases hc3 with hnot | ⟨q, hq, hqa, hqb, hqδ, m, hm, hE⟩
  · rw [hovA0] at hnot; exact absurd hnot (by simp)
  · refine ⟨q, hq, m + n, ?_⟩
    rw [hlift, hE, ← hqδ, add_nsmul, hqa, hqb]
    simp only [Prod.mk.injEq, and_true]
    rw [hqδ] at *
    abel

theorem inPieces_mem {pcs : List (Piece A)} {κ : Vtx A} (h : inPieces pcs κ = true) :
    κ ∈ PieceSet pcs := by
  simp only [inPieces, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ha, hb, n, _, hn⟩ := h
  rcases κ with ⟨E, a, b⟩
  simp only at ha hb hn
  subst ha
  subst hb
  exact ⟨p, hp, n, by rw [hn]⟩

theorem pieceSet_no_stall (pcs : List (Piece A)) (h : stallOK pcs = true) (c : A) :
    ((0 : A → ℤ), c, c) ∉ PieceSet pcs := by
  rintro ⟨p, hp, n, hκ⟩
  have h0 : (0 : A → ℤ) = p.B + n • p.δ := congrArg Prod.fst hκ
  have hca : c = p.a := congrArg (fun z => z.2.1) hκ
  have hcb : c = p.b := congrArg (fun z => z.2.2) hκ
  have hc := List.all_eq_true.1 h p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  have hcoord : ∀ x, (0 : ℤ) = p.B x + n * p.δ x := by
    intro x
    have := congrFun h0 x
    simpa [Pi.smul_apply, nsmul_eq_mul] using this
  rcases hc with (hne | ⟨⟨x, hx⟩, hδ⟩) | ⟨x, y, hxy⟩
  · exact hne (by rw [← hca, ← hcb])
  · have := hcoord x
    rw [hδ x] at this
    simp at this
    exact hx (by omega)
  · have h1 := hcoord x
    have h2 := hcoord y
    apply hxy
    have e1 : p.B x = -(n * p.δ x) := by omega
    have e2 : p.B y = -(n * p.δ y) := by omega
    rw [e1, e2]
    ring

/-- **Obstruction by a finite union of rays.**  If the pieces are closed under the lift, contain no stall and contain
the (over-approximated) contacts of the seed, the seed never reaches a coincidence. -/
theorem pieces_obstruction {σ : Substitution A} (W : Weight σ) {ovA : Vtx A → Bool}
    (hovA : ∀ κ, ov W.Λ κ → ovA κ = true) (pcs : List (Piece A))
    (hker : ∀ p ∈ pcs, lamE W.Λ p.δ = 0)
    (hcl : closureOK σ ovA pcs = true) (hst : stallOK pcs = true)
    {p0 : List A × List A} (hbal : ParikhEquivalent p0.1 p0.2)
    (hseed : seedOK ovA pcs p0.1 p0.2 = true) : ¬ ReachesCoincidence σ p0 := by
  refine contact_obstruction W (PieceSet pcs) (pieceSet_closed W hovA pcs hker hcl)
    (pieceSet_no_stall pcs hst) hbal ?_
  intro κ hκ
  have hm := contact_mem_list hovA hκ
  have := List.all_eq_true.1 hseed κ hm
  exact inPieces_mem this



/-! ### The closed form of the weight: a row of `adj(βI - M)` -/

/-- The incidence matrix of `σ` over `ℝ`: entry `(x, c)` is the number of `x` in `σ c`. -/
def incMat (σ : Substitution A) : Matrix A A ℝ := fun x c => (((σ c).count x : ℕ) : ℝ)

/-- **Closed-form weight.**  For every root `β` of the characteristic polynomial of the incidence matrix, any row `r`
of `adj(βI - M)` is a left eigenvector: `Σ_x Λ_x M_{x,c} = β Λ_c`.  No existence theorem is used. -/
theorem adjugate_row_eigen (σ : Substitution A) (β : ℝ) (hβ : (incMat σ).charpoly.eval β = 0) (r c : A) :
    ∑ x, (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r x * incMat σ x c =
      β * (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r c := by
  have hdet : (Matrix.scalar A β - incMat σ).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hβ
  have h := congrFun (congrFun (Matrix.adjugate_mul (Matrix.scalar A β - incMat σ)) r) c
  rw [hdet] at h
  simp only [Matrix.mul_apply, zero_smul, Matrix.zero_apply] at h
  have h2 : ∑ x, (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r x *
      (Matrix.scalar A β - incMat σ) x c =
      β * (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r c -
      ∑ x, (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r x * incMat σ x c := by
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    simp [mul_ite, mul_comm]
  linarith

/-- The weight of a word, in closed form, is the weighted letter count against the incidence matrix. -/
theorem wt_eq_sum (Λ : A → ℝ) (w : List A) : wt Λ w = ∑ x, Λ x * ((w.count x : ℕ) : ℝ) := by
  have := lamE_pv Λ w
  simp only [lamE, pv] at this
  rw [← this]
  simp

/-- A weight from the closed form: `Λ_c = adj(βI - M)_{r,c}` with `β` a positive root of the characteristic
polynomial, once its entries are positive. -/
def Weight.ofAdjugate (σ : Substitution A) (β : ℝ) (hβpos : 0 < β)
    (hβ : (incMat σ).charpoly.eval β = 0) (r : A)
    (hpos : ∀ c, 0 < (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r c) : Weight σ where
  Λ := fun c => (Matrix.adjugate (Matrix.scalar A β - incMat σ)) r c
  θ := β
  pos := hpos
  θ_pos := hβpos
  hθ := by
    intro c
    rw [wt_eq_sum]
    have := adjugate_row_eigen σ β hβ r c
    simpa [incMat] using this

end Foundations.Substitutions.Dynamics.ContactTheory

#print axioms Foundations.Substitutions.Dynamics.ContactTheory.adjugate_row_eigen
#print axioms Foundations.Substitutions.Dynamics.ContactTheory.Weight.ofAdjugate
