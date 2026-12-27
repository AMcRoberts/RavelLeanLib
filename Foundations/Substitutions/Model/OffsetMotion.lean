import Foundations.Substitutions.Model.UnmatchedOverlap

/-! Some unmatched overlap has an unmatched child with a different offset.

Suppose not. Compare two legal words that share their first letter, and inflate both. Every
step of the comparison would be an agreement, since a disagreement puts an unmatched child with
offset zero, or with a shifted offset, under an unmatched parent. So the inflated words agree
as far as the shorter one goes, and every return becomes a period. A return and its image give
periods whose letter counts are proportional, which makes the counts a rational eigenvector. -/

namespace Foundations.Substitutions.Model.OffsetMotion

open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily UnmatchedOverlap
open SpectralBridge.PisotMismatch (recurs iter_bound legal_infix)

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem len_app (ℓ : Fin n → ℝ) (u v : List (Fin n)) : len ℓ (u ++ v) = len ℓ u + len ℓ v := by simp [len]

theorem len_con (ℓ : Fin n → ℝ) (a : Fin n) (w : List (Fin n)) : len ℓ (a :: w) = ℓ a + len ℓ w := by simp [len]

theorem len_nonneg (pos : ∀ a, 0 < ℓ a) (w : List (Fin n)) : 0 ≤ len ℓ w := by
  induction w with
  | nil => simp [len]
  | cons a w ih => rw [len_con]; linarith [pos a]

theorem pos_app (ℓ : Fin n → ℝ) (g h : List (Fin n)) : pos ℓ (g ++ h) g.length = len ℓ g := by
  simp [pos,len]

/-- Subtiles after given prefixes of the images. -/
theorem child_of_split {x y e d : Fin n} {u v : ℝ} {g g' h h' : List (Fin n)} (hx : σ.img x = g ++ e :: g')
    (hy : σ.img y = h ++ d :: h') (hv : v = β*u + len ℓ h - len ℓ g) (ov : IsOverlap ℓ (e,d,v)) :
    σ.IsChild β ℓ (x,y,u) (e,d,v) := by
  refine ⟨g.length,h.length,by simp [hx],by simp [hy],?_,ov⟩
  simp only [hx,hy,pos_app,hv]
  simp

/-- Two words that continue legal words with a common earlier tile; `v` starts at `u` relative to the first. -/
def Pair (σ : Subst n) (ℓ : Fin n → ℝ) (U V : List (Fin n)) (u : ℝ) : Prop :=
  ∃ c p q, σ.LegalWord (c :: (p ++ U)) ∧ σ.LegalWord (c :: (q ++ V)) ∧ u = len ℓ q - len ℓ p

theorem Pair.symm {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) : Pair σ ℓ V U (-u) := by
  obtain ⟨c,p,q,hU,hV,rfl⟩ := h
  exact ⟨c,q,p,hV,hU,by ring⟩

theorem Pair.left {x : Fin n} {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ (x :: U) V u) : Pair σ ℓ U V (u - ℓ x) := by
  obtain ⟨c,p,q,hU,hV,rfl⟩ := h
  refine ⟨c,p ++ [x],q,by simpa using hU,hV,?_⟩
  rw [len_app,len_con]
  simp [len]
  ring

theorem Pair.right {y : Fin n} {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U (y :: V) u) : Pair σ ℓ U V (u + ℓ y) := by
  have := h.symm.left.symm
  rwa [show -(-u - ℓ y) = u + ℓ y by ring] at this

theorem Pair.prefix {U V U' V' : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) (hU : U' <+: U) (hV : V' <+: V) :
    Pair σ ℓ U' V' u := by
  obtain ⟨s,rfl⟩ := hU
  obtain ⟨t,rfl⟩ := hV
  obtain ⟨c,p,q,h₁,h₂,e⟩ := h
  exact ⟨c,p,q,legal_infix h₁ ⟨[],s,by simp⟩,legal_infix h₂ ⟨[],t,by simp⟩,e⟩

section

variable (size : 2 ≤ n) (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
include size prim lengths

omit size prim lengths in
/-- Lengths of distinct letters differ. -/
theorem length_ne (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) {a b : Fin n} (ne : a ≠ b) : ℓ a ≠ ℓ b := by
  intro h
  have z := independent
    (fun c => (if c = a then 1 else 0) - (if c = b then 1 else 0)) (by
      simp [mul_sub,Finset.sum_sub_distrib,h])
  have := congrFun z a
  simp [ne] at this

omit size prim lengths in
/-- No length is the sum of two lengths. -/
theorem length_sum_ne (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) (a c d : Fin n) : ℓ a + ℓ c ≠ ℓ d := by
  intro h
  have z := independent
    (fun k => (if k = a then 1 else 0) + (if k = c then 1 else 0) - (if k = d then 1 else 0)) (by
      simp [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      linarith)
  have total : ∑ k : Fin n, ((if k = a then (1:ℤ) else 0) + (if k = c then 1 else 0) - (if k = d then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun k _ => congrFun z k
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib] at total

end

/-- Every unmatched child of an unmatched overlap has the same offset. -/
def Still (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  ∀ o c, σ.RealOverlap β ℓ o → ¬ coincident o → σ.IsChild β ℓ o c → ¬ coincident c → c.2.2 = o.2.2

/-- One of the words is a prefix of the other. -/
def Comp {A : Type*} (U V : List A) : Prop := U <+: V ∨ V <+: U

theorem Comp.symm {A : Type*} {U V : List A} (h : Comp U V) : Comp V U := Or.symm h

theorem Comp.append {A : Type*} (g : List A) {U V : List A} (h : Comp U V) : Comp (g ++ U) (g ++ V) := by
  rcases h with h | h
  · exact Or.inl ((List.prefix_append_right_inj g).mpr h)
  · exact Or.inr ((List.prefix_append_right_inj g).mpr h)

theorem comp_or_split {A : Type*} (U V : List A) : Comp U V ∨
    ∃ g a b U' V', U = g ++ a :: U' ∧ V = g ++ b :: V' ∧ a ≠ b := by
  induction U generalizing V with
  | nil => exact Or.inl (Or.inl List.nil_prefix)
  | cons x U ih =>
    cases V with
    | nil => exact Or.inl (Or.inr List.nil_prefix)
    | cons y V =>
      by_cases e : x = y
      · subst e
        rcases ih V with h | ⟨g,a,b,U',V',rfl,rfl,ne⟩
        · exact Or.inl (Comp.append [x] h)
        · exact Or.inr ⟨x :: g,a,b,U',V',rfl,rfl,ne⟩
      · exact Or.inr ⟨[],x,y,U,V,rfl,rfl,e⟩

section

variable (size : 2 ≤ n) (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
  (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) (still : Still σ β ℓ)
include size prim lengths independent still

end

/-- A period to the right of a place also holds after dropping more letters. -/
theorem window_drop {X F Y v Q : List (Fin n)} (e : X = F ++ Y) (hY : Y = v ++ Q)
    (per : ∀ i, i + v.length < Y.length → Y[i+v.length]? = Y[i]?) {m : ℕ} (hF : F.length ≤ m)
    (hm : m + v.length ≤ X.length) (b : Fin n) :
    (∀ i, i + v.length < (X.drop m).length → (X.drop m)[i+v.length]? = (X.drop m)[i]?) ∧
      window (X.drop m) b 0 v.length = v.count b := by
  have d : X.drop m = Y.drop (m - F.length) := by
    rw [e,List.drop_append,List.drop_of_length_le hF,List.nil_append]
  have l : X.length = F.length + Y.length := by rw [e,List.length_append]
  rw [d]
  constructor
  · intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem?_drop,List.getElem?_drop,← add_assoc]
    exact per _ (by omega)
  · have s := window_slide per b (m - F.length) (by omega)
    have w : window Y b 0 v.length = v.count b := by
      have := window_infix [] v Q b
      rw [List.nil_append,← hY] at this
      exact this
    rw [← w,← s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getElem?_drop,zero_add]

theorem flat_length (σ : Subst n) {L : ℕ} (hL : ∀ a, (σ.img a).length ≤ L) (A : List (Fin n)) :
    (A.flatMap σ.img).length ≤ L*A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := hL a
    rw [Nat.mul_succ]; exact (Nat.add_comm _ _).trans_le (Nat.add_le_add ih this)

theorem le_flat_length (σ : Subst n) (hne : ∀ a, 0 < (σ.img a).length) (A : List (Fin n)) :
    A.length ≤ (A.flatMap σ.img).length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := hne a
    omega

end Foundations.Substitutions.Model.OffsetMotion
