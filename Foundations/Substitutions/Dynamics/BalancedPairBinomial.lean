import Foundations.Substitutions.Dynamics.BalancedPairArea

/-!
# Scattered-subword counts of balanced pairs, level 3

Signed area (`BalancedPairArea`) is the antisymmetric part of the pair counts
`pairs w b c = #{i < j : w_i = b, w_j = c}`; it is not a complete invariant of balanced windows
(`abccaab` / `caabbca`: equal letter counts, no interior common vertex, equal area). The next level, the
triple counts `triples w b c d = #{i < j < k : w_i = b, w_j = c, w_k = d}`, sees what area misses there.

The shared substitution words give a clean law at the lowest level where a balanced pair differs:
splitting `σ(w)` into the blocks `σ(w_i)`, every term of the level-`k` count involves a count of `w` of level
`≤ k`, and only the level-`k` term is free of the blocks' internal structure (it is `M^{⊗k}` applied). So
if `w, w'` agree below level `k`, their level-`k` differences transform by `M^{⊗k}`. Proved here for `k = 3`:

* `pairs_append`, `triples_append`: concatenation.
* `pairs_image`, `triples_image`: image under the substitution.
* `triples_image_balanced`: equal letter and pair counts ⇒ triple-count difference transforms by `M^{⊗3}`.
* `triples_split`: additivity at common vertices for pieces agreeing at levels 1 and 2.
* `pairs_eq_of_area`: equal letter counts and equal area ⇒ equal pair counts.

Consequence for a finite σ-closed family of balanced pairs: with `k*` the lowest level at which some pair
differs, the level-`k*` differences form an eigenvector of the family transfer matrix for `M^{⊗k*}`, so all
components along eigenvalues of modulus `> β` (its spectral radius) vanish. At level 2 every `λᵢλⱼ` has
modulus `< β`; at level 3 the eigenvalue `β² βⱼ` exceeds `β` whenever `|βⱼ| > 1/β`.
-/

open Classical Matrix

namespace PisotSpec

namespace Subst

variable {n : ℕ}

/-- Ordered pair counts. -/
def pairs : List (Fin n) → Fin n → Fin n → ℤ
  | [] => fun _ _ => 0
  | a :: w => fun b c => (if b = a then ab w c else 0) + pairs w b c

/-- Ordered triple counts. -/
def triples : List (Fin n) → Fin n → Fin n → Fin n → ℤ
  | [] => fun _ _ _ => 0
  | a :: w => fun b c d => (if b = a then pairs w c d else 0) + triples w b c d

theorem ab_cons_apply (a : Fin n) (w : List (Fin n)) (c : Fin n) :
    ab (a :: w) c = (if c = a then 1 else 0) + ab w c := by
  rw [ab_cons]; simp [Pi.single_apply]

theorem pairs_append (u v : List (Fin n)) (b c : Fin n) :
    pairs (u ++ v) b c = pairs u b c + pairs v b c + ab u b * ab v c := by
  induction u with
  | nil => simp [pairs, ab_nil]
  | cons a u ih =>
    simp only [List.cons_append, pairs, ih, ab_append, Pi.add_apply, ab_cons_apply]
    split_ifs <;> ring

theorem triples_append (u v : List (Fin n)) (b c d : Fin n) :
    triples (u ++ v) b c d =
      triples u b c d + triples v b c d + pairs u b c * ab v d + ab u b * pairs v c d := by
  induction u with
  | nil => simp [triples, pairs, ab_nil]
  | cons a u ih =>
    simp only [List.cons_append, triples, ih, pairs_append, pairs, ab_cons_apply]
    split_ifs <;> ring

theorem sum_ab_cons (x : Fin n) (w : List (Fin n)) (f : Fin n → ℤ) :
    ∑ a, ab (x :: w) a * f a = f x + ∑ a, ab w a * f a := by
  simp only [ab_cons_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_pairs_cons (x : Fin n) (w : List (Fin n)) (g : Fin n → Fin n → ℤ) :
    ∑ a, ∑ a', pairs (x :: w) a a' * g a a' = ∑ a', ab w a' * g x a' + ∑ a, ∑ a', pairs w a a' * g a a' := by
  simp only [pairs, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_triples_cons (x : Fin n) (w : List (Fin n)) (h : Fin n → Fin n → Fin n → ℤ) :
    ∑ a, ∑ a', ∑ a'', triples (x :: w) a a' a'' * h a a' a'' =
      ∑ a', ∑ a'', pairs w a' a'' * h x a' a'' + ∑ a, ∑ a', ∑ a'', triples w a a' a'' * h a a' a'' := by
  simp only [triples, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  rw [Finset.sum_eq_single x (fun a _ hax => by simp [hax]) (by simp)]
  simp

variable (σ : Subst n)

theorem ab_img_apply (a b : Fin n) : ab (σ.img a) b = σ.mat b a := by
  simp [ab, mat]

theorem ab_image_apply (w : List (Fin n)) (d : Fin n) : ab (σ.image w) d = ∑ a, σ.mat d a * ab w a := by
  rw [ab_image]; rfl

/-- Pair counts of an image. -/
theorem pairs_image (w : List (Fin n)) (b c : Fin n) :
    pairs (σ.image w) b c = ∑ a, ab w a * pairs (σ.img a) b c +
      ∑ a, ∑ a', pairs w a a' * (σ.mat b a * σ.mat c a') := by
  induction w with
  | nil => simp [image, pairs, ab_nil]
  | cons x w ih =>
    have e : σ.image (x :: w) = σ.img x ++ σ.image w := by simp [image]
    rw [e, pairs_append, ih, ab_img_apply, ab_image_apply, sum_ab_cons, sum_pairs_cons, Finset.mul_sum]
    have h : ∑ a, σ.mat b x * (σ.mat c a * ab w a) = ∑ a', ab w a' * (σ.mat b x * σ.mat c a') :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [h]; ring

/-- Triple counts of an image. -/
theorem triples_image (w : List (Fin n)) (b c d : Fin n) :
    triples (σ.image w) b c d = ∑ a, ab w a * triples (σ.img a) b c d +
      ∑ a, ∑ a', pairs w a a' * (pairs (σ.img a) b c * σ.mat d a' + σ.mat b a * pairs (σ.img a') c d) +
      ∑ a, ∑ a', ∑ a'', triples w a a' a'' * (σ.mat b a * σ.mat c a' * σ.mat d a'') := by
  induction w with
  | nil => simp [image, triples, pairs, ab_nil]
  | cons x w ih =>
    have e : σ.image (x :: w) = σ.img x ++ σ.image w := by simp [image]
    rw [e, triples_append, ih, pairs_image, ab_img_apply, ab_image_apply, sum_ab_cons, sum_pairs_cons,
      sum_triples_cons]
    have h1 : pairs (σ.img x) b c * ∑ a, σ.mat d a * ab w a =
        ∑ a', ab w a' * (pairs (σ.img x) b c * σ.mat d a') := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : σ.mat b x * (∑ a, ab w a * pairs (σ.img a) c d) =
        ∑ a', ab w a' * (σ.mat b x * pairs (σ.img a') c d) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have h3 : σ.mat b x * (∑ a, ∑ a', pairs w a a' * (σ.mat c a * σ.mat d a')) =
        ∑ a', ∑ a'', pairs w a' a'' * (σ.mat b x * σ.mat c a' * σ.mat d a'') := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ => by ring
    rw [mul_add, h1, h2, h3]
    simp only [mul_add, Finset.sum_add_distrib]
    ring

/-- **Level-3 law.** For a balanced pair with equal pair counts (equivalently equal signed area), the
triple-count difference transforms by `M^{⊗3}`: the block terms cancel because both sheets use the same words. -/
theorem triples_image_balanced {w w' : List (Fin n)} (hab : ab w = ab w') (hp : pairs w = pairs w')
    (b c d : Fin n) :
    triples (σ.image w) b c d - triples (σ.image w') b c d =
      ∑ a, ∑ a', ∑ a'', (triples w a a' a'' - triples w' a a' a'') * (σ.mat b a * σ.mat c a' * σ.mat d a'') := by
  rw [triples_image, triples_image, hab, hp]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Splitting at a common vertex (level 3).** -/
theorem triples_split (u₁ u₂ v₁ v₂ : List (Fin n)) (h₁ : ab u₁ = ab v₁) (p₁ : pairs u₁ = pairs v₁)
    (h₂ : ab u₂ = ab v₂) (p₂ : pairs u₂ = pairs v₂) (b c d : Fin n) :
    triples (u₁ ++ u₂) b c d - triples (v₁ ++ v₂) b c d =
      (triples u₁ b c d - triples v₁ b c d) + (triples u₂ b c d - triples v₂ b c d) := by
  rw [triples_append, triples_append, h₁, p₁, h₂, p₂]; ring

theorem pairs_symm (w : List (Fin n)) (b c : Fin n) :
    pairs w b c + pairs w c b = ab w b * ab w c - (if b = c then ab w b else 0) := by
  induction w with
  | nil => simp [pairs, ab_nil]
  | cons a w ih =>
    simp only [pairs, ab_cons_apply]
    have := ih
    split_ifs with h1 h2 h3 <;> subst_vars <;> simp_all <;> linarith

theorem area_apply (w : List (Fin n)) (b c : Fin n) : area w b c = pairs w b c - pairs w c b := by
  induction w with
  | nil => simp [area, pairs]
  | cons a w ih =>
    simp only [area_cons, wedge, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, ih, pairs, Pi.single_apply]
    split_ifs <;> ring

/-- Equal letter counts and equal signed area give equal pair counts. -/
theorem pairs_eq_of_area {w w' : List (Fin n)} (hab : ab w = ab w') (har : area w = area w') :
    pairs w = pairs w' := by
  funext b c
  have s := pairs_symm w b c
  have s' := pairs_symm w' b c
  have a := area_apply w b c
  have a' := area_apply w' b c
  rw [hab] at s
  have : area w b c = area w' b c := by rw [har]
  linarith

end Subst

end PisotSpec
