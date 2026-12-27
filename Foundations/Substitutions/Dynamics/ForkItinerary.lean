import Foundations.Substitutions.Dynamics.ForkPersistence

/-! Finite right-hand context of the anchored fork.

Four literal words of a fixed physical length, with the exact displacement,
determine the next split, the arm that splits, both emitted words and the next
four truncated words. So the chain of forks on the actual return pair is
eventually periodic, and one lap replays at every later level. -/

namespace PisotSpec.ForkItinerary

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence

variable {n : ℕ}

theorem len_nil (ell : Fin n → ℝ) : len ell [] = 0 := by simp [len]
theorem len_cons (ell : Fin n → ℝ) (a : Fin n) (w : List (Fin n)) : len ell (a::w) = ell a + len ell w := by
  simp [len]
theorem len_append (ell : Fin n → ℝ) (u w : List (Fin n)) : len ell (u++w) = len ell u + len ell w := by
  simp [len]
theorem len_nonneg {ell : Fin n → ℝ} (pos : ∀ a, 0 < ell a) (w : List (Fin n)) : 0 ≤ len ell w := by
  induction w with
  | nil => rw [len_nil]
  | cons a w ih => rw [len_cons]; linarith [pos a]

/-- Shortest prefix of physical length at least `B`. -/
noncomputable def capw (ell : Fin n → ℝ) : ℝ → List (Fin n) → List (Fin n)
  | _, [] => []
  | B, a::w => open Classical in if B ≤ 0 then [] else a :: capw ell (B - ell a) w

theorem capw_prefix (ell : Fin n → ℝ) (B : ℝ) (w : List (Fin n)) : capw ell B w <+: w := by
  induction w generalizing B with
  | nil => simp [capw]
  | cons a w ih =>
    unfold capw
    split_ifs
    · exact List.nil_prefix
    · exact (List.prefix_cons_inj a).mpr (ih _)

theorem capw_len {ell : Fin n → ℝ} {B : ℝ} {w : List (Fin n)}
    (h : B ≤ len ell w) : B ≤ len ell (capw ell B w) := by
  induction w generalizing B with
  | nil => simpa [capw] using h
  | cons a w ih =>
    unfold capw
    split_ifs with z
    · rw [len_nil]; exact z
    · rw [len_cons] at h ⊢
      have := ih (B := B - ell a) (by linarith)
      linarith

theorem capw_eq {ell : Fin n → ℝ} {B : ℝ} {u w : List (Fin n)} (p : u <+: w)
    (h : B ≤ len ell u) : capw ell B w = capw ell B u := by
  induction w generalizing B u with
  | nil => rw [List.prefix_nil.mp p]
  | cons a w ih =>
    cases u with
    | nil =>
      rw [len_nil] at h
      simp [capw, h]
    | cons b u =>
      obtain ⟨rfl,p'⟩ := List.cons_prefix_cons.mp p
      unfold capw
      split_ifs
      · rfl
      · rw [ih p' (by rw [len_cons] at h; linarith)]

theorem capw_length {ell : Fin n → ℝ} {μ : ℝ} (least : ∀ a, μ ≤ ell a) (N : ℕ) {B : ℝ}
    (h : B ≤ N*μ) (w : List (Fin n)) : (capw ell B w).length ≤ N := by
  induction w generalizing B N with
  | nil => simp [capw]
  | cons a w ih =>
    unfold capw
    split_ifs with z
    · simp
    · cases N with
      | zero => simp at h; exact absurd h z
      | succ N =>
        rw [List.length_cons]
        have := ih (N := N) (B := B - ell a) (by push_cast at h; linarith [least a])
        omega

theorem prefix_of_len {ell : Fin n → ℝ} (pos : ∀ a, 0 < ell a) {A W Z : List (Fin n)}
    (a : A <+: Z) (w : W <+: Z) (h : len ell A ≤ len ell W) : A <+: W := by
  rcases List.prefix_or_prefix_of_prefix a w with p | ⟨t,rfl⟩
  · exact p
  · cases t with
    | nil => simp
    | cons x t =>
      exfalso
      rw [len_append, len_cons] at h
      linarith [pos x, len_nonneg pos t]

/-- Two prefixes of one word: the shorter one is followed inside the longer. -/
theorem longer {Z U V : List (Fin n)} {a b : Fin n} (u : U ++ [a] <+: Z) (v : V ++ [b] <+: Z)
    (h : U.length < V.length) : U ++ [a] <+: V := by
  refine List.prefix_of_prefix_length_le u ((List.prefix_append V [b]).trans v) ?_
  simp; omega

theorem last_eq {Z U : List (Fin n)} {a b : Fin n} (u : U ++ [a] <+: Z) (v : U ++ [b] <+: Z) : a = b := by
  have := List.prefix_of_prefix_length_le u v (by simp)
  have e := this.eq_of_length (by simp)
  simpa using e

/-- The split on the first pair of words, with the cover of the second. -/
structure Cut (ell : Fin n → ℝ) (E : ℝ) (Z Z' Y Y' U U' : List (Fin n)) (a a' b : Fin n) : Prop where
  z : U ++ [a] <+: Z
  z' : U ++ [a'] <+: Z'
  ne : a ≠ a'
  y : U' ++ [b] <+: Y
  y' : U' ++ [b] <+: Y'
  lo : E + len ell U' < len ell U
  hi : len ell U < E + len ell U' + ell b

theorem cut_unique {ell : Fin n → ℝ} (pos : ∀ a, 0 < ell a) {E : ℝ} {Z Z' Y Y' U U' V V' : List (Fin n)}
    {a a' b α α' β : Fin n} (c : Cut ell E Z Z' Y Y' U U' a a' b) (d : Cut ell E Z Z' Y Y' V V' α α' β) :
    U = V ∧ U' = V' ∧ a = α ∧ a' = α' ∧ b = β := by
  have le (p q : List (Fin n)) (x : Fin n) (h : p ++ [x] <+: q) : len ell p + ell x ≤ len ell q := by
    obtain ⟨t,rfl⟩ := h
    rw [len_append, len_append, len_cons, len_nil]
    linarith [len_nonneg pos t]
  have hU : U = V := by
    rcases lt_trichotomy U.length V.length with h | h | h
    · exact absurd (last_eq ((longer c.z d.z h).trans ((List.prefix_append V [α']).trans d.z')) c.z') c.ne
    · exact (List.prefix_of_prefix_length_le ((List.prefix_append U [a]).trans c.z)
        ((List.prefix_append V [α]).trans d.z) h.le).eq_of_length h
    · exact absurd (last_eq ((longer d.z c.z h).trans ((List.prefix_append U [a']).trans c.z')) d.z') d.ne
  subst hU
  have hU' : U' = V' := by
    rcases lt_trichotomy U'.length V'.length with h | h | h
    · have := le _ _ _ (longer c.y d.y h)
      linarith [c.hi, d.lo]
    · exact (List.prefix_of_prefix_length_le ((List.prefix_append U' [b]).trans c.y)
        ((List.prefix_append V' [β]).trans d.y) h.le).eq_of_length h
    · have := le _ _ _ (longer d.y c.y h)
      linarith [d.hi, c.lo]
  subst hU'
  exact ⟨rfl,rfl,last_eq c.z d.z,last_eq c.z' d.z',last_eq c.y d.y⟩

/-- The two arms cannot both be the first to split. -/
theorem cut_exclusive {ell : Fin n → ℝ} (pos : ∀ a, 0 < ell a) {E : ℝ} {Z Z' Y Y' U U' V V' : List (Fin n)}
    {a a' b α α' β : Fin n} (c : Cut ell E Z Z' Y Y' U U' a a' b)
    (d : Cut ell (-E) Y Y' Z Z' V' V α α' β) : False := by
  have le (p q : List (Fin n)) (x : Fin n) (h : p ++ [x] <+: q) : len ell p + ell x ≤ len ell q := by
    obtain ⟨t,rfl⟩ := h
    rw [len_append, len_append, len_cons, len_nil]
    linarith [len_nonneg pos t]
  have h₁ : V.length < U.length := by
    by_contra! h
    rcases eq_or_lt_of_le h with h | h
    · have e : U = V := (List.prefix_of_prefix_length_le ((List.prefix_append U [a]).trans c.z)
        ((List.prefix_append V [β]).trans d.y) h.le).eq_of_length h
      subst e
      exact c.ne ((last_eq c.z d.y).trans (last_eq c.z' d.y').symm)
    · exact c.ne (last_eq ((longer c.z d.y h).trans ((List.prefix_append V [β]).trans d.y')) c.z')
  have h₂ : U'.length < V'.length := by
    by_contra! h
    rcases eq_or_lt_of_le h with h | h
    · have e : V' = U' := (List.prefix_of_prefix_length_le ((List.prefix_append V' [α]).trans d.z)
        ((List.prefix_append U' [b]).trans c.y) h.le).eq_of_length h
      subst e
      exact d.ne ((last_eq d.z c.y).trans (last_eq d.z' c.y').symm)
    · exact d.ne (last_eq ((longer d.z c.y h).trans ((List.prefix_append U' [b]).trans c.y')) d.z')
  have x₁ := le _ _ _ (longer d.y c.z h₁)
  have x₂ := le _ _ _ (longer c.y d.z h₂)
  linarith [c.hi, d.hi]

/-- Link with its two emitted words. -/
def LinkW (sigma : Subst n) (k : ℕ) (r r₁ : Rec n) (U U' : List (Fin n)) : Prop :=
  r₁.v = (sigma.mat^k) *ᵥ r.v ∧ r₁.x = (sigma.mat^k) *ᵥ r.x + ab U ∧
    r₁.y = (sigma.mat^k) *ᵥ r.y + ab U' ∧
    r.τ.flatMap (sigma.iter k) = U ++ r₁.τ ∧ r.τ'.flatMap (sigma.iter k) = U ++ r₁.τ' ∧
    r.υ.flatMap (sigma.iter k) = U' ++ r₁.υ ∧ r.υ'.flatMap (sigma.iter k) = U' ++ r₁.υ'

theorem LinkW.swap {sigma : Subst n} {k : ℕ} {r r₁ : Rec n} {U U' : List (Fin n)}
    (h : LinkW sigma k r r₁ U U') : LinkW sigma k r.swap r₁.swap U' U := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨a,c,b,f,g,d,e⟩

theorem linkW_refl (sigma : Subst n) (r : Rec n) : LinkW sigma 0 r r [] [] := by
  have one (w : List (Fin n)) : w.flatMap (sigma.iter 0) = w := by simp [Subst.iter]
  exact ⟨by simp,by simp [ab_nil],by simp [ab_nil],by rw [one]; rfl,by rw [one]; rfl,
    by rw [one]; rfl,by rw [one]; rfl⟩

theorem LinkW.trans {sigma : Subst n} {k l : ℕ} {r r₁ r₂ : Rec n} {U U' Z Z' : List (Fin n)}
    (h : LinkW sigma k r r₁ U U') (g : LinkW sigma l r₁ r₂ Z Z') :
    LinkW sigma (k+l) r r₂ (U.flatMap (sigma.iter l) ++ Z) (U'.flatMap (sigma.iter l) ++ Z') := by
  obtain ⟨a,b,c,d,e,f,i⟩ := h
  obtain ⟨a',b',c',d',e',f',i'⟩ := g
  have pw (D : Fin n → ℤ) : (sigma.mat^(k+l)) *ᵥ D = (sigma.mat^l) *ᵥ ((sigma.mat^k) *ᵥ D) := by
    rw [Matrix.mulVec_mulVec, ← pow_add, add_comm]
  have word (w : List (Fin n)) : w.flatMap (sigma.iter (k+l)) = (w.flatMap (sigma.iter k)).flatMap (sigma.iter l) := by
    rw [List.flatMap_assoc]
    congr 1
    funext a
    exact sigma.iter_add k l a
  refine ⟨by rw [a', a, pw],?_,?_,?_,?_,?_,?_⟩
  · rw [b', b, pw, Matrix.mulVec_add, ab_append, ab_flatMap_iter, add_assoc]
  · rw [c', c, pw, Matrix.mulVec_add, ab_append, ab_flatMap_iter, add_assoc]
  · rw [word, d, List.flatMap_append, d', List.append_assoc]
  · rw [word, e, List.flatMap_append, e', List.append_assoc]
  · rw [word, f, List.flatMap_append, f', List.append_assoc]
  · rw [word, i, List.flatMap_append, i', List.append_assoc]

/-- The split data of a fork, without its placement. -/
def Split (ell : Fin n → ℝ) (r : Rec n) : Prop :=
  ∃ a s a' s' b u u', r.τ = a::s ∧ r.τ' = a'::s' ∧ a ≠ a' ∧ r.υ = b::u ∧ r.υ' = b::u' ∧
    observedLength ell r.y < observedLength ell r.x ∧
    observedLength ell r.x < observedLength ell r.y + ell b

theorem adv_split {sigma : Subst n} {ell : Fin n → ℝ} {m : ℕ} {X Y X' Y' : Tile n} {r : Rec n}
    (A : Adv sigma ell m X Y X' Y' r) : Split ell r := A.2.2.2.2

/-- Retained context: four words of physical length `B`, and the displacement. -/
def SameCollar (ell : Fin n → ℝ) (B : ℝ) (r q : Rec n) : Prop :=
  capw ell B r.τ = capw ell B q.τ ∧ capw ell B r.τ' = capw ell B q.τ' ∧
    capw ell B r.υ = capw ell B q.υ ∧ capw ell B r.υ' = capw ell B q.υ' ∧ r.y - r.x = q.y - q.x

theorem SameCollar.swap {ell : Fin n → ℝ} {B : ℝ} {r q : Rec n} (h : SameCollar ell B r q) :
    SameCollar ell B r.swap q.swap := by
  obtain ⟨a,b,c,d,e⟩ := h
  refine ⟨c,d,a,b,?_⟩
  have := congrArg Neg.neg e
  simpa [Rec.swap] using this

/-- Every remaining word covers the retained length. -/
def Covers (ell : Fin n → ℝ) (B : ℝ) (r : Rec n) : Prop :=
  B ≤ len ell r.τ ∧ B ≤ len ell r.τ' ∧ B ≤ len ell r.υ ∧ B ≤ len ell r.υ'

theorem Covers.swap {ell : Fin n → ℝ} {B : ℝ} {r : Rec n} (h : Covers ell B r) : Covers ell B r.swap :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

section Determined

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem len_image (lengths : sigma.LengthVec beta ell) (k : ℕ) (w : List (Fin n)) :
    len ell (w.flatMap (sigma.iter k)) = beta^k * len ell w := by
  rw [len_ab, ab_flatMap_iter, length_pow lengths, ← len_ab]

/-- One track: an emitted prefix and the next letter are visible in the collar
image, and the next collar is too. This is where `βB ≥ B + C + roof` is used. -/
theorem track (lengths : sigma.LengthVec beta ell) {B C roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (hb : 0 < beta) (B0 : 0 ≤ B) (room : B + C + roof ≤ beta*B)
    {t q U t₁ : List (Fin n)} (same : capw ell B t = capw ell B q) (ct : B ≤ len ell t)
    (e : t.flatMap (sigma.iter 1) = U ++ t₁) (short : len ell U ≤ C) :
    (∀ a s, t₁ = a::s → U ++ [a] <+: q.flatMap (sigma.iter 1)) ∧
      ∀ q₁, q.flatMap (sigma.iter 1) = U ++ q₁ → capw ell B t₁ = capw ell B q₁ := by
  have pos := lengths.1
  obtain ⟨W,hW⟩ : ∃ W, (capw ell B t).flatMap (sigma.iter 1) = W := ⟨_,rfl⟩
  have wt : W <+: t.flatMap (sigma.iter 1) := by
    obtain ⟨x,hx⟩ := capw_prefix ell B t
    exact ⟨x.flatMap (sigma.iter 1),by rw [← hW, ← List.flatMap_append, hx]⟩
  have wq : W <+: q.flatMap (sigma.iter 1) := by
    obtain ⟨x,hx⟩ := capw_prefix ell B q
    exact ⟨x.flatMap (sigma.iter 1),by rw [← hW, same, ← List.flatMap_append, hx]⟩
  have lW : B + C + roof ≤ len ell W := by
    rw [← hW, len_image lengths, pow_one]
    exact room.trans (mul_le_mul_of_nonneg_left (capw_len ct) hb.le)
  have uW : U <+: W := by
    by_cases r0 : 0 ≤ roof
    · exact prefix_of_len pos ⟨t₁,e.symm⟩ wt (by linarith)
    · rw [not_le] at r0
      cases U with
      | nil => exact List.nil_prefix
      | cons a _ => linarith [pos a, cap a]
  constructor
  · intro a s h
    have up : U ++ [a] <+: t.flatMap (sigma.iter 1) := ⟨s,by rw [e, h]; simp⟩
    exact (prefix_of_len pos up wt (by rw [len_append, len_cons, len_nil]; linarith [cap a])).trans wq
  · intro q₁ hq
    obtain ⟨W₁,rfl⟩ := uW
    rw [e] at wt
    rw [hq] at wq
    have p₁ := (List.prefix_append_right_inj U).mp wt
    have p₂ := (List.prefix_append_right_inj U).mp wq
    have l₁ : B ≤ len ell W₁ := by
      rw [len_append] at lW
      by_cases r0 : 0 ≤ roof
      · linarith
      · rw [not_le] at r0
        cases W₁ with
        | nil =>
          cases U with
          | nil => simp [len_nil] at lW; cases t with
            | nil => rw [len_nil] at ct; rw [len_nil]; exact ct
            | cons a _ => linarith [pos a, cap a]
          | cons a _ => linarith [pos a, cap a]
        | cons a _ => linarith [pos a, cap a]
    rw [capw_eq p₁ l₁, capw_eq p₂ l₁]

/-- Finite sufficient context. Equal collars and equal displacement give the
same emitted words, the same splitting arm, and equal collars one level deeper.
The two forks may lie in different rows. -/
theorem context (lengths : sigma.LengthVec beta ell) {B C roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (hb : 0 < beta) (B0 : 0 ≤ B) (room : B + C + roof ≤ beta*B)
    {r q r₁ q₁ : Rec n} {U U' V V' : List (Fin n)} (same : SameCollar ell B r q)
    (cr : Covers ell B r) (lr : LinkW sigma 1 r r₁ U U') (lq : LinkW sigma 1 q q₁ V V')
    (sr : Split ell r₁ ∨ Split ell r₁.swap) (sq : Split ell q₁ ∨ Split ell q₁.swap)
    (hU : len ell U ≤ C) (hU' : len ell U' ≤ C) :
    U = V ∧ U' = V' ∧ SameCollar ell B r₁ q₁ := by
  -- a split of the child, in prefix form over a chosen parent image
  have cutOf (r r₁ : Rec n) (U U' : List (Fin n)) (l : LinkW sigma 1 r r₁ U U') (E : ℝ)
      (hE : E = beta * observedLength ell (r.y-r.x)) (Z Z' Y Y' : List (Fin n))
      (p₁ : ∀ a s, r₁.τ = a::s → U ++ [a] <+: Z) (p₂ : ∀ a s, r₁.τ' = a::s → U ++ [a] <+: Z')
      (p₃ : ∀ a s, r₁.υ = a::s → U' ++ [a] <+: Y) (p₄ : ∀ a s, r₁.υ' = a::s → U' ++ [a] <+: Y')
      (s : Split ell r₁) : ∃ a a' b, Cut ell E Z Z' Y Y' U U' a a' b := by
    obtain ⟨a,s,a',s',b,u,u',h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := s
    obtain ⟨_,lx,ly,_⟩ := l
    rw [lx, ly, length_add, length_add, length_pow lengths, length_pow lengths, ← len_ab, ← len_ab, pow_one] at h₆ h₇
    rw [length_sub] at hE
    exact ⟨a,a',b,p₁ a s h₁,p₂ a' s' h₂,h₃,p₃ b u h₄,p₄ b u' h₅,by rw [hE]; linarith,by rw [hE]; linarith⟩
  have own (w t U : List (Fin n)) (e : w = U ++ t) : ∀ a s, t = a::s → U ++ [a] <+: w := by
    intro a s h
    exact ⟨s,by rw [e, h]; simp⟩
  obtain ⟨c₁,c₂,c₃,c₄,dd⟩ := same
  obtain ⟨b₁,b₂,b₃,b₄⟩ := cr
  obtain ⟨t₁,k₁⟩ := track lengths cap hb B0 room c₁ b₁ lr.2.2.2.1 hU
  obtain ⟨t₂,k₂⟩ := track lengths cap hb B0 room c₂ b₂ lr.2.2.2.2.1 hU
  obtain ⟨t₃,k₃⟩ := track lengths cap hb B0 room c₃ b₃ lr.2.2.2.2.2.1 hU'
  obtain ⟨t₄,k₄⟩ := track lengths cap hb B0 room c₄ b₄ lr.2.2.2.2.2.2 hU'
  obtain ⟨E,hE⟩ : ∃ E, E = beta * observedLength ell (r.y-r.x) := ⟨_,rfl⟩
  have hEq : E = beta * observedLength ell (q.y-q.x) := by rw [hE, dd]
  have hE' : -E = beta * observedLength ell (r.swap.y-r.swap.x) := by
    simp only [Rec.swap, hE, length_sub]; ring
  have hEq' : -E = beta * observedLength ell (q.swap.y-q.swap.x) := by
    simp only [Rec.swap, hEq, length_sub]; ring
  have qx := own _ _ _ lq.2.2.2.1
  have qx' := own _ _ _ lq.2.2.2.2.1
  have qy := own _ _ _ lq.2.2.2.2.2.1
  have qy' := own _ _ _ lq.2.2.2.2.2.2
  have words : U = V ∧ U' = V' := by
    rcases sr with sr | sr <;> rcases sq with sq | sq
    · obtain ⟨_,_,_,c⟩ := cutOf r r₁ U U' lr E hE _ _ _ _ t₁ t₂ t₃ t₄ sr
      obtain ⟨_,_,_,d⟩ := cutOf q q₁ V V' lq E hEq _ _ _ _ qx qx' qy qy' sq
      obtain ⟨x,y,_⟩ := cut_unique lengths.1 c d
      exact ⟨x,y⟩
    · obtain ⟨_,_,_,c⟩ := cutOf r r₁ U U' lr E hE _ _ _ _ t₁ t₂ t₃ t₄ sr
      obtain ⟨_,_,_,d⟩ := cutOf q.swap q₁.swap V' V lq.swap (-E) hEq' _ _ _ _ qy qy' qx qx' sq
      exact (cut_exclusive lengths.1 c d).elim
    · obtain ⟨_,_,_,c⟩ := cutOf r.swap r₁.swap U' U lr.swap (-E) hE' _ _ _ _ t₃ t₄ t₁ t₂ sr
      obtain ⟨_,_,_,d⟩ := cutOf q q₁ V V' lq E hEq _ _ _ _ qx qx' qy qy' sq
      exact (cut_exclusive lengths.1 d c).elim
    · obtain ⟨_,_,_,c⟩ := cutOf r.swap r₁.swap U' U lr.swap (-E) hE' _ _ _ _ t₃ t₄ t₁ t₂ sr
      obtain ⟨_,_,_,d⟩ := cutOf q.swap q₁.swap V' V lq.swap (-E) hEq' _ _ _ _ qy qy' qx qx' sq
      obtain ⟨x,y,_⟩ := cut_unique lengths.1 c d
      exact ⟨y,x⟩
  obtain ⟨rfl,rfl⟩ := words
  refine ⟨rfl,rfl,k₁ _ lq.2.2.2.1,k₂ _ lq.2.2.2.2.1,k₃ _ lq.2.2.2.2.2.1,k₄ _ lq.2.2.2.2.2.2,?_⟩
  rw [lr.2.1, lr.2.2.1, lq.2.1, lq.2.2.1]
  have e : (sigma.mat^1) *ᵥ (r.y-r.x) = (sigma.mat^1) *ᵥ (q.y-q.x) := by rw [dd]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub] at e
  have f (a b c d : Fin n → ℤ) : a + c - (b + d) = (a-b) + (c-d) := by abel
  rw [f, e, f]

end Determined

/-- Word emitted along `j` steps from step `a`. -/
def acc (sigma : Subst n) (u : ℕ → List (Fin n)) (a : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | j+1 => (acc sigma u a j).flatMap (sigma.iter 1) ++ u (a+j)

/-- Word emitted along `N` laps with lap word `W`. -/
def laps (sigma : Subst n) (k : ℕ) (W : List (Fin n)) : ℕ → List (Fin n)
  | 0 => []
  | N+1 => (laps sigma k W N).flatMap (sigma.iter k) ++ W

theorem acc_congr (sigma : Subst n) (u : ℕ → List (Fin n)) (a b j : ℕ)
    (h : ∀ i, i < j → u (a+i) = u (b+i)) : acc sigma u a j = acc sigma u b j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [acc]; rw [ih fun i hi => h i (by omega), h j (by omega)]

theorem acc_len {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (hb : 0 < beta) {u : ℕ → List (Fin n)} {C : ℝ} (h : ∀ i, len ell (u i) ≤ C) (a j : ℕ) :
    (beta-1) * len ell (acc sigma u a j) ≤ (beta^j-1) * C ∨ beta ≤ 1 := by
  by_cases b1 : beta ≤ 1
  · exact Or.inr b1
  · left
    induction j with
    | zero => simp [acc, len_nil]
    | succ j ih =>
      simp only [acc]
      rw [len_append, len_image lengths, pow_one, pow_succ]
      have t1 := mul_le_mul_of_nonneg_left ih hb.le
      have t2 := mul_le_mul_of_nonneg_left (h (a+j)) (show 0 ≤ beta-1 by linarith)
      linear_combination t1 + t2

theorem acc_link {sigma : Subst n} {f : ℕ → Rec n} {u u' : ℕ → List (Fin n)}
    (h : ∀ k, LinkW sigma 1 (f k) (f (k+1)) (u k) (u' k)) (a j : ℕ) :
    LinkW sigma j (f a) (f (a+j)) (acc sigma u a j) (acc sigma u' a j) := by
  induction j with
  | zero => exact linkW_refl sigma _
  | succ j ih => exact ih.trans (h (a+j))

theorem laps_link {sigma : Subst n} {g : ℕ → Rec n} {k : ℕ} {U U' : List (Fin n)}
    (h : ∀ N, LinkW sigma k (g N) (g (N+1)) U U') (N : ℕ) :
    LinkW sigma (N*k) (g 0) (g N) (laps sigma k U N) (laps sigma k U' N) := by
  induction N with
  | zero => rw [zero_mul]; exact linkW_refl sigma _
  | succ N ih => rw [add_mul, one_mul]; exact ih.trans (h N)

theorem laps_len {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (k : ℕ) (W : List (Fin n)) (N : ℕ) :
    (beta^k-1) * len ell (laps sigma k W N) = (beta^(N*k)-1) * len ell W := by
  induction N with
  | zero => simp [laps, len_nil]
  | succ N ih =>
    simp only [laps]
    rw [len_append, len_image lengths, add_mul, one_mul, pow_add]
    linear_combination beta^k * ih

/-- Both occurrences of the reset keep physical room `B` inside the free window. -/
def Room (beta : ℝ) (ell : Fin n → ℝ) (lo hi B : ℝ) (m : ℕ) (r : Rec n) : Prop :=
  beta^m*lo < observedLength ell r.x ∧ beta^m*lo < observedLength ell r.x + observedLength ell r.v ∧
    observedLength ell r.x + B ≤ beta^m*hi ∧
    observedLength ell r.x + observedLength ell r.v + B ≤ beta^m*hi

section Replay

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem covers_of_adv (lengths : sigma.LengthVec beta ell) {lo hi ρ B : ℝ} {S : Finset (Tile n)}
    (hb : 0 < beta)
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) {m : ℕ} {X Y X' Y' : Tile n}
    (hX : X ∈ S) (hY : Y ∈ S) (hX' : X' ∈ S) (hY' : Y' ∈ S) {r : Rec n}
    (A : Adv sigma ell m X Y X' Y' r) (Bρ : B ≤ ρ)
    (top : observedLength ell r.x + ρ ≤ beta^m*hi)
    (top' : observedLength ell r.x + observedLength ell r.v + ρ ≤ beta^m*hi) : Covers ell B r := by
  have lt := A.lt
  obtain ⟨s₁,s₂,s₃,s₄,_⟩ := A
  have e₁ := s₁.end_pos lengths
  have e₂ := s₂.end_pos lengths
  have e₃ := s₃.end_pos lengths
  have e₄ := s₄.end_pos lengths
  rw [length_add] at e₃ e₄
  have pb := (pow_pos hb m).le
  have r₁ := mul_le_mul_of_nonneg_left (F.inside X hX).2 pb
  have r₂ := mul_le_mul_of_nonneg_left (F.inside Y hY).2 pb
  have r₃ := mul_le_mul_of_nonneg_left (F.inside X' hX').2 pb
  have r₄ := mul_le_mul_of_nonneg_left (F.inside Y' hY').2 pb
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Emitted words before the fork never meet, in any suffixes. -/
theorem past_free (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) {m k : ℕ} {X Y X' Y' : Tile n}
    (hX : X ∈ S) (hY : Y ∈ S) (ne : X ≠ Y) {r r₁ : Rec n} {U U' : List (Fin n)}
    (A : Adv sigma ell m X Y X' Y' r) (A₁ : Adv sigma ell (m+k) X Y X' Y' r₁)
    (l : LinkW sigma k r r₁ U U') (low : beta^m*lo < observedLength ell r.x)
    (top : observedLength ell r₁.x < beta^(m+k)*hi) (Z Z' : List (Fin n))
    (hZ : Z <:+ U) (hZ' : Z' <:+ U') : ab Z' - ab Z ≠ r₁.y - r₁.x := by
  intro e
  obtain ⟨h,rfl⟩ := hZ
  obtain ⟨h',rfl⟩ := hZ'
  obtain ⟨sx,sy,_,_,a,s,_,_,b,u,_,eτ,_,_,eυ,_⟩ := A₁
  obtain ⟨_,lx,ly,w₁,_,w₃,_⟩ := l
  have rx := A.1.refine k
  have ry := A.2.1.refine k
  rw [w₁, List.append_assoc] at rx
  rw [w₃, List.append_assoc] at ry
  have px := rx.move
  have py := ry.move
  rw [ab_append] at lx ly
  have tx : ∃ c, Below sigma (m+k) X (c, (sigma.mat^k) *ᵥ r.x + ab h) := by
    cases Z with
    | nil => rw [eτ] at px; exact ⟨a,px.tile⟩
    | cons c Z => exact ⟨c,px.tile⟩
  have ty : ∃ c, Below sigma (m+k) Y (c, (sigma.mat^k) *ᵥ r.y + ab h') := by
    cases Z' with
    | nil => rw [eυ] at py; exact ⟨b,py.tile⟩
    | cons c Z' => exact ⟨c,py.tile⟩
  obtain ⟨c,tx⟩ := tx
  obtain ⟨c',ty⟩ := ty
  have eq : (sigma.mat^k) *ᵥ r.x + ab h = (sigma.mat^k) *ᵥ r.y + ab h' := by
    rw [lx, ly] at e
    have := congrArg (fun D => D + (sigma.mat^k) *ᵥ r.x + ab h + ab Z - ab Z') e
    have e₁ : ab Z' - ab Z + (sigma.mat^k) *ᵥ r.x + ab h + ab Z - ab Z' = (sigma.mat^k) *ᵥ r.x + ab h := by abel
    have e₂ : (sigma.mat^k) *ᵥ r.y + (ab h' + ab Z') - ((sigma.mat^k) *ᵥ r.x + (ab h + ab Z)) +
        (sigma.mat^k) *ᵥ r.x + ab h + ab Z - ab Z' = (sigma.mat^k) *ᵥ r.y + ab h' := by abel
    rw [e₁, e₂] at this
    exact this
  have pos : lft ell (c, (sigma.mat^k) *ᵥ r.x + ab h) = beta^k * observedLength ell r.x + len ell h := by
    simp only [lft, length_add, length_pow lengths, ← len_ab]
  have end₁ : observedLength ell r₁.x = beta^k * observedLength ell r.x + (len ell h + len ell Z) := by
    rw [lx, length_add, length_add, length_pow lengths, ← len_ab, ← len_ab]
  have pk := pow_pos hb k
  have h₁ := mul_lt_mul_of_pos_left low pk
  refine F.free X hX Y hY ne (m+k) _ _ tx ty ?_ ?_ eq trivial
  · rw [pos, pow_add]
    have := len_nonneg lengths.1 h
    linear_combination h₁ + this
  · rw [pos]
    have := len_nonneg lengths.1 Z
    linarith

set_option maxHeartbeats 4000000 in
/-- A genuinely repeating itinerary on the original return pair. At every lap the
same four truncated words, the same displacement `D` and the same arms return,
and the same two words `U,U'` are emitted. `D` is an exact integer read from the
emitted words at every power, so every congruence below is licensed. No suffix of
the advancing arm's past meets a suffix of the retained arm's past. -/
theorem replay (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta) (split : ImageSplit sigma)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) (B₀ : ℝ) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n) (B lo hi : ℝ),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧ B₀ ≤ B ∧ P ≠ Q ∧
      Family sigma beta ell (fun _ _ => True) lo hi (open Classical in {P,Q}) ∧
      ∀ D₀, ∃ (m k : ℕ) (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        len ell U < len ell U' ∧ len ell U' < (beta^k-1)*B ∧
        (sigma.mat^k) *ᵥ ((g 0).y-(g 0).x) - ((g 0).y-(g 0).x) = ab U - ab U' ∧
        ∀ N, Adv sigma ell (m+N*k) X Y X' Y' (g N) ∧ Covers ell B (g N) ∧ Room beta ell lo hi B (m+N*k) (g N) ∧
          SameCollar ell B (g 0) (g N) ∧ LinkW sigma k (g N) (g (N+1)) U U' ∧
          LinkW sigma (N*k) (g 0) (g N) (laps sigma k U N) (laps sigma k U' N) ∧
          (g 0).y-(g 0).x = (sigma.mat^(N*k)) *ᵥ ((g 0).y-(g 0).x) +
            (ab (laps sigma k U' N) - ab (laps sigma k U N)) ∧
          ∀ Z Z', Z <:+ laps sigma k U N → Z' <:+ laps sigma k U' N →
            ab Z' - ab Z ≠ (g 0).y-(g 0).x := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ := contracted_data sigma o.1 pisot lengths
  obtain ⟨C,d,root,i,j,r,s,P,Q,lo,hi,C0,same,hP,hQ,F,chain⟩ :=
    fork_chain hn pisot irr split lengths trap noSeam o ho real
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 o.1).trans_le (cap _)
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell ⟨o.1,Finset.mem_univ _⟩
  have μ0 := lengths.1 a₀
  let C₂ := C + beta*roof
  let B := max B₀ ((C₂+roof)/(beta-1))
  have b1 : 0 < beta-1 := by linarith
  have room : B + C₂ + roof ≤ beta*B := by
    have := (div_le_iff₀ b1).mp (le_max_right B₀ ((C₂+roof)/(beta-1)))
    linarith
  have Bp : 0 < B := by
    have : 0 < (C₂+roof)/(beta-1) := div_pos (by simp only [C₂]; positivity) b1
    exact this.trans_le (le_max_right _ _)
  have PQ : P ≠ Q := by
    obtain ⟨_,X,Y,_,_,_,_,_,_,_,XY,h,_⟩ := chain 0 0
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact XY
    · exact XY.symm
  refine ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,le_max_left _ _,PQ,F,fun D₀ => ?_⟩
  obtain ⟨M₁,small₁⟩ := decay P.2
  obtain ⟨M₂,small₂⟩ := decay Q.2
  obtain ⟨m,X,Y,X',Y',ρ,f,hm,Bρ,ρ0,XY,hXY,hXY',run⟩ := chain (max D₀ (max M₁ M₂)) B
  have small (Z : Tile n) (hZ : Z = P ∨ Z = Q) (k : ℕ) : ‖H ((sigma.mat^(m+k)) *ᵥ Z.2)‖ ≤ 1 := by
    rcases hZ with rfl | rfl
    · exact small₁ _ (by omega)
    · exact small₂ _ (by omega)
  have memX : X = P ∨ X = Q := by rcases hXY with h | h <;> simp [h.1]
  have memY : Y = P ∨ Y = Q := by rcases hXY with h | h <;> simp [h.2]
  have memX' : X' = P ∨ X' = Q := by rcases hXY' with h | h <;> simp [h.1]
  have memY' : Y' = P ∨ Y' = Q := by rcases hXY' with h | h <;> simp [h.2]
  have inS (Z : Tile n) (h : Z = P ∨ Z = Q) : Z ∈ ({P,Q} : Finset (Tile n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact h
  have size (Z : Tile n) (hZ : Z = P ∨ Z = Q) (k : ℕ) (x w) (S : Strand sigma (m+k) Z x w) : ‖H x‖ ≤ 1+Bc := by
    obtain ⟨i,_,rfl,_⟩ := S
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (small Z hZ k) (cutB _ _ _))
  let E : Set (Fin n → ℤ) := {D | |observedLength ell D| ≤ roof ∧ ‖H D‖ ≤ 2*(1+Bc)}
  have : Finite E := (fin roof (2*(1+Bc))).to_subtype
  have bound (k : ℕ) : (f k).y - (f k).x ∈ E := by
    have core (A : Rec n) (X Y X' Y') (hX : X = P ∨ X = Q) (hY : Y = P ∨ Y = Q)
        (a : Adv sigma ell (m+k) X Y X' Y' A) : A.y - A.x ∈ E := by
      obtain ⟨S₁,S₂,_,_,_,_,_,_,b,_,_,_,_,_,_,_,l₁,l₂⟩ := a
      have n₁ := size X hX k _ _ S₁
      have n₂ := size Y hY k _ _ S₂
      refine ⟨?_,?_⟩
      · rw [length_sub, abs_le]
        constructor <;> linarith [cap b]
      · rw [map_sub]
        linarith [norm_sub_le (H A.y) (H A.x)]
    rcases (run k).1.1 with h | h
    · exact core _ _ _ _ _ memX memY h
    · obtain ⟨p,q⟩ := core _ _ _ _ _ memY memX h
      have e : (f k).y - (f k).x = -((f k).swap.y - (f k).swap.x) := by simp [Rec.swap]
      refine ⟨?_,?_⟩
      · rw [e, show -((f k).swap.y - (f k).swap.x) = (f k).swap.x - (f k).swap.y by abel, length_sub, abs_sub_comm, ← length_sub]
        exact p
      · rw [e, map_neg, norm_neg]; exact q
  have covers (k : ℕ) : Covers ell B (f k) := by
    obtain ⟨side,_,t₁,t₂,_⟩ := (run k).1
    rcases side with h | h
    · have er : ev ell (f k) = observedLength ell (f k).x := max_eq_left h.lt.le
      rw [er] at t₁ t₂
      exact covers_of_adv lengths hb F (inS X memX) (inS Y memY) (inS X' memX') (inS Y' memY') h Bρ t₁ t₂
    · have er : ev ell (f k) = observedLength ell (f k).y := max_eq_right h.lt.le
      rw [er] at t₁ t₂
      exact (covers_of_adv lengths hb F (inS Y memY) (inS X memX) (inS Y' memY') (inS X' memX') h Bρ t₁ t₂).swap
  have splitf (k : ℕ) : Split ell (f k) ∨ Split ell (f k).swap := (run k).1.1.imp adv_split adv_split
  have words (k : ℕ) : ∃ u u', LinkW sigma 1 (f k) (f (k+1)) u u' := by
    obtain ⟨a,u,u',b⟩ := (run k).2.1
    exact ⟨u,u',a,b⟩
  choose u u' hu using words
  have near (k : ℕ) : ev ell (f k) ≤ observedLength ell (f k).x + roof ∧
      ev ell (f k) ≤ observedLength ell (f k).y + roof := by
    rcases splitf k with ⟨_,_,_,_,b,_,_,_,_,_,_,_,l₁,l₂⟩ | ⟨_,_,_,_,b,_,_,_,_,_,_,_,l₁,l₂⟩
    · have er : ev ell (f k) = observedLength ell (f k).x := max_eq_left l₁.le
      rw [er]; exact ⟨by linarith,by linarith [cap b]⟩
    · have er : ev ell (f k) = observedLength ell (f k).y := max_eq_right l₁.le
      have l₂ : observedLength ell (f k).y < observedLength ell (f k).x + ell b := l₂
      rw [er]; exact ⟨by linarith [cap b],by linarith⟩
  have short (k : ℕ) : len ell (u k) ≤ C₂ ∧ len ell (u' k) ≤ C₂ := by
    obtain ⟨_,lx,ly,_⟩ := hu k
    have hx := congrArg (observedLength ell) lx
    have hy := congrArg (observedLength ell) ly
    rw [length_add, length_pow lengths, pow_one, ← len_ab] at hx hy
    have e := (run k).2.2.2
    have a : observedLength ell (f (k+1)).x ≤ ev ell (f (k+1)) := le_max_left _ _
    have b : observedLength ell (f (k+1)).y ≤ ev ell (f (k+1)) := le_max_right _ _
    have c := mul_le_mul_of_nonneg_left (near k).1 hb.le
    have d := mul_le_mul_of_nonneg_left (near k).2 hb.le
    constructor <;> simp only [C₂] <;> linarith
  obtain ⟨Nc,hNc⟩ := exists_nat_gt (B/ell a₀)
  rw [div_lt_iff₀ μ0] at hNc
  let W : Set (List (Fin n)) := {l | l.length ≤ Nc}
  have : Finite W := (List.finite_length_le (Fin n) Nc).to_subtype
  have inW (w : List (Fin n)) : capw ell B w ∈ W :=
    capw_length (fun a => least a (Finset.mem_univ a)) Nc hNc.le w
  let key : ℕ → (W × W × W × W) × E := fun k =>
    ((⟨_,inW (f k).τ⟩,⟨_,inW (f k).τ'⟩,⟨_,inW (f k).υ⟩,⟨_,inW (f k).υ'⟩),⟨_,bound k⟩)
  obtain ⟨p,q,pq,eq⟩ : ∃ p q, p < q ∧ key p = key q := by
    obtain ⟨p,q,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite key
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨p,q,h,e⟩
    · exact ⟨q,p,h,e.symm⟩
  obtain ⟨k,rfl⟩ : ∃ k, q = p+k := ⟨q-p,by omega⟩
  have kne : k ≠ 0 := by omega
  have start : SameCollar ell B (f p) (f (p+k)) := by
    simp only [key, Prod.mk.injEq, Subtype.mk.injEq] at eq
    obtain ⟨⟨a,b,c,d⟩,e⟩ := eq
    exact ⟨a,b,c,d,e⟩
  have go (j : ℕ) : SameCollar ell B (f (p+j)) (f (p+k+j)) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      exact (context lengths cap hb Bp.le room ih (covers _) (hu _) (hu _) (splitf (p+j+1)) (splitf (p+k+j+1))
        (short _).1 (short _).2).2.2
  have per (j : ℕ) : u (p+j) = u (p+k+j) ∧ u' (p+j) = u' (p+k+j) := by
    have h := context lengths cap hb Bp.le room (go j) (covers _) (hu _) (hu _) (splitf (p+j+1)) (splitf (p+k+j+1))
      (short _).1 (short _).2
    exact ⟨h.1,h.2.1⟩
  have lapu (N j : ℕ) : u (p+j) = u (p+N*k+j) ∧ u' (p+j) = u' (p+N*k+j) := by
    induction N with
    | zero => rw [zero_mul, add_zero]; exact ⟨rfl,rfl⟩
    | succ N ih =>
      have h := per (N*k+j)
      have e₁ : p+N*k+j = p+(N*k+j) := by omega
      have e₂ : p+(N+1)*k+j = p+k+(N*k+j) := by ring
      rw [e₂, ← h.1, ← h.2, ← e₁]
      exact ih
  have lapc (N : ℕ) : SameCollar ell B (f p) (f (p+N*k)) := by
    induction N with
    | zero => rw [zero_mul, add_zero]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | succ N ih =>
      have h := go (N*k)
      have e₂ : p+(N+1)*k = p+k+N*k := by ring
      rw [e₂]
      exact ⟨ih.1.trans h.1,ih.2.1.trans h.2.1,ih.2.2.1.trans h.2.2.1,ih.2.2.2.1.trans h.2.2.2.1,
        ih.2.2.2.2.trans h.2.2.2.2⟩
  have lapl (N : ℕ) : LinkW sigma k (f (p+N*k)) (f (p+(N+1)*k)) (acc sigma u p k) (acc sigma u' p k) := by
    have h := acc_link hu (p+N*k) k
    rw [acc_congr sigma u p (p+N*k) k fun i _ => (lapu N i).1,
      acc_congr sigma u' p (p+N*k) k fun i _ => (lapu N i).2]
    have e : p+(N+1)*k = p+N*k+k := by ring
    rw [e]
    exact h
  -- finish for one choice of the advancing arm
  have finish (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n))
      (hX : X = P ∨ X = Q) (hY : Y = P ∨ Y = Q) (ne : X ≠ Y)
      (hXY : X = P ∧ Y = Q ∨ X = Q ∧ Y = P) (hXY' : X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P)
      (A : ∀ N, Adv sigma ell (m+p+N*k) X Y X' Y' (g N)) (cov : ∀ N, Covers ell B (g N))
      (col : ∀ N, SameCollar ell B (g 0) (g N)) (l : ∀ N, LinkW sigma k (g N) (g (N+1)) U U')
      (room : ∀ N, Room beta ell lo hi B (m+p+N*k) (g N)) (sU : len ell U' < (beta^k-1)*B) :
      ∃ (m k : ℕ) (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        len ell U < len ell U' ∧ len ell U' < (beta^k-1)*B ∧
        (sigma.mat^k) *ᵥ ((g 0).y-(g 0).x) - ((g 0).y-(g 0).x) = ab U - ab U' ∧
        ∀ N, Adv sigma ell (m+N*k) X Y X' Y' (g N) ∧ Covers ell B (g N) ∧ Room beta ell lo hi B (m+N*k) (g N) ∧
          SameCollar ell B (g 0) (g N) ∧ LinkW sigma k (g N) (g (N+1)) U U' ∧
          LinkW sigma (N*k) (g 0) (g N) (laps sigma k U N) (laps sigma k U' N) ∧
          (g 0).y-(g 0).x = (sigma.mat^(N*k)) *ᵥ ((g 0).y-(g 0).x) +
            (ab (laps sigma k U' N) - ab (laps sigma k U N)) ∧
          ∀ Z Z', Z <:+ laps sigma k U N → Z' <:+ laps sigma k U' N →
            ab Z' - ab Z ≠ (g 0).y-(g 0).x := by
    have long := laps_link l
    have back (a b r r₁ : Rec n) (k : ℕ) (U U' : List (Fin n)) (h : LinkW sigma k r r₁ U U')
        (c : SameCollar ell B r r₁) : r.y - r.x = (sigma.mat^k) *ᵥ (r.y-r.x) + (ab U' - ab U) := by
      rw [c.2.2.2.2, ← c.2.2.2.2, Matrix.mulVec_sub]
      nth_rewrite 1 [c.2.2.2.2]
      rw [h.2.1, h.2.2.1]
      abel
    have one := back (g 0) (g 1) (g 0) (g 1) k U U' (l 0) (col 1)
    have eqn : (sigma.mat^k) *ᵥ ((g 0).y-(g 0).x) - ((g 0).y-(g 0).x) = ab U - ab U' := by
      nth_rewrite 2 [one]
      abel
    have neg : observedLength ell ((g 0).y-(g 0).x) < 0 := by
      rw [length_sub]; linarith [(A 0).lt]
    refine ⟨m+p,k,X,Y,X',Y',g,U,U',by omega,by omega,hXY,hXY',?_,sU,eqn,fun N =>
      ⟨A N,cov N,room N,col N,l N,long N,back (g 0) (g N) _ _ _ _ _ (long N) (col N),?_⟩⟩
    · have h := congrArg (observedLength ell) eqn
      rw [length_sub ell _ ((g 0).y-(g 0).x), length_sub ell (ab U), length_pow lengths, ← len_ab, ← len_ab] at h
      have big := one_lt_pow₀ expands (show k ≠ 0 by omega)
      linear_combination -h + mul_lt_mul_of_pos_left neg (sub_pos.mpr big)
    · intro Z Z' hZ hZ'
      have A0 := A 0
      have R0 := room 0
      rw [zero_mul, add_zero] at A0 R0
      have := past_free lengths hb F (inS X hX) (inS Y hY) ne A0 (A N) (long N) R0.1 ((lt_add_of_pos_right _ Bp).trans_le (room N).2.2.1) Z Z' hZ hZ'
      rw [← (col N).2.2.2.2] at this
      exact this
  have roomf (N : ℕ) : beta^(m+p+N*k)*lo < ev ell (f (p+N*k)) ∧
      beta^(m+p+N*k)*lo < ev ell (f (p+N*k)) + observedLength ell (f (p+N*k)).v ∧
      ev ell (f (p+N*k)) + B ≤ beta^(m+p+N*k)*hi ∧
      ev ell (f (p+N*k)) + observedLength ell (f (p+N*k)).v + B ≤ beta^(m+p+N*k)*hi := by
    obtain ⟨_,a,b,c,d⟩ := (run (p+N*k)).1
    rw [← add_assoc] at a b c d
    exact ⟨a,d,by linarith,by linarith⟩
  have sacc (u : ℕ → List (Fin n)) (h : ∀ i, len ell (u i) ≤ C₂) :
      len ell (acc sigma u p k) < (beta^k-1)*B := by
    have big := one_lt_pow₀ expands kne
    have a := (acc_len lengths hb h p k).resolve_right (by linarith)
    have e : (beta-1)*B ≥ C₂ + roof := by linarith
    have b := mul_le_mul_of_nonneg_left e (show 0 ≤ beta^k-1 by linarith)
    have c := mul_pos (show 0 < beta^k-1 by linarith) roof0
    have : (beta-1)*len ell (acc sigma u p k) < (beta-1)*((beta^k-1)*B) := by linear_combination a + b + c
    exact lt_of_mul_lt_mul_left this b1.le
  rcases (run p).1.1 with A | A
  · have all (N : ℕ) : Adv sigma ell (m+p+N*k) X Y X' Y' (f (p+N*k)) := by
      have h := (run (p+N*k)).1.1
      rw [← add_assoc] at h
      rcases h with h | h
      · exact h
      · exfalso
        have a := A.lt
        have b : observedLength ell (f (p+N*k)).x < observedLength ell (f (p+N*k)).y := h.lt
        have c := congrArg (observedLength ell) (lapc N).2.2.2.2
        rw [length_sub, length_sub] at c
        linarith
    refine finish X Y X' Y' (fun N => f (p+N*k)) _ _ memX memY XY hXY hXY' all (fun N => covers _)
      (fun N => by simp only [zero_mul, add_zero]; exact lapc N) lapl ?_ (sacc _ fun i => (short i).2)
    intro N
    have er : ev ell (f (p+N*k)) = observedLength ell (f (p+N*k)).x := max_eq_left (all N).lt.le
    unfold Room
    rw [← er]; exact roomf N
  · have all (N : ℕ) : Adv sigma ell (m+p+N*k) Y X Y' X' (f (p+N*k)).swap := by
      have h := (run (p+N*k)).1.1
      rw [← add_assoc] at h
      rcases h with h | h
      · exfalso
        have a : observedLength ell (f p).x < observedLength ell (f p).y := A.lt
        have b := h.lt
        have c := congrArg (observedLength ell) (lapc N).2.2.2.2
        rw [length_sub, length_sub] at c
        linarith
      · exact h
    refine finish Y X Y' X' (fun N => (f (p+N*k)).swap) _ _ memY memX XY.symm ?_ ?_ all
      (fun N => (covers _).swap) (fun N => by simp only [zero_mul, add_zero]; exact (lapc N).swap)
      (fun N => (lapl N).swap) ?_ (sacc _ fun i => (short i).1)
    · rcases hXY with h | h
      · exact Or.inr ⟨h.2,h.1⟩
      · exact Or.inl ⟨h.2,h.1⟩
    · rcases hXY' with h | h
      · exact Or.inr ⟨h.2,h.1⟩
      · exact Or.inl ⟨h.2,h.1⟩
    · intro N
      have er : ev ell (f (p+N*k)) = observedLength ell (f (p+N*k)).y := max_eq_right (all N).lt.le
      unfold Room
      change _ < observedLength ell (f (p+N*k)).y ∧ _ < observedLength ell (f (p+N*k)).y + _ ∧ observedLength ell (f (p+N*k)).y + _ ≤ _ ∧ observedLength ell (f (p+N*k)).y + _ + _ ≤ _
      rw [← er]; exact roomf N

end Replay

end PisotSpec.ForkItinerary
