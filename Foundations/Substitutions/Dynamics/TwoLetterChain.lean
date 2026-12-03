import Foundations.Substitutions.Dynamics.TwoLetterTrim

/-!
# Chains of a two-letter configuration: tile locations and their images

* `pos_image`: `pos σ(X) (ι n) = β · pos X n`.
* `tile_at`: a point `0 ≤ t < len X` lies in a unique tile `pos i ≤ t < pos (i+1)`.
* `first_ge`: for `0 < t ≤ len X` the first index with `t ≤ pos i` exists, with `pos (i − 1) < t`.
* `tile_at_image`, `first_ge_image`: under the substitution these indices move into the image of the old
  index: `ι i ≤ i' < ι (i + 1)` and `ι (i − 1) < i' ≤ ι i`.
-/

namespace PisotSpec

namespace TwoLetter

open Subst

variable (σ : Subst 2) {β : ℝ} {ℓ : Fin 2 → ℝ}

/-- Positions in a substituted word at image indices. -/
theorem pos_image (hℓ : σ.LengthVec β ℓ) (X : List (Fin 2)) (n : ℕ) (hn : n ≤ X.length) :
    pos ℓ (X.flatMap σ.img) (iota σ X n) = β * pos ℓ X n := by
  rw [← real_vert _ _ (iota_le σ X n), vert_image σ X n hn, real_mulM σ hℓ, real_vert _ _ hn]

theorem pos_lt_of_lt (hpos : ∀ a, 0 < ℓ a) (w : List (Fin 2)) {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    pos ℓ w i < pos ℓ w j := pos_strictMono ℓ hpos w hij hj

/-- A point of `[0, len)` lies in a tile. -/
theorem tile_at (hpos : ∀ a, 0 < ℓ a) (w : List (Fin 2)) (t : ℝ) (h0 : 0 ≤ t) (hL : t < pos ℓ w w.length) :
    ∃ i < w.length, pos ℓ w i ≤ t ∧ t < pos ℓ w (i + 1) := by
  obtain ⟨i, -, hi, hil, hir⟩ := exists_tile_of_mem ℓ hpos w (by rw [pos_zero]; exact h0) hL
  exact ⟨i, hi, hil, hir⟩

/-- The first index whose position reaches `t ∈ (0, len]`. -/
theorem first_ge (hpos : ∀ a, 0 < ℓ a) (w : List (Fin 2)) (t : ℝ) (h0 : 0 < t) (hL : t ≤ pos ℓ w w.length) :
    ∃ i, 0 < i ∧ i ≤ w.length ∧ pos ℓ w (i - 1) < t ∧ t ≤ pos ℓ w i := by
  classical
  have hex : ∃ i, i ≤ w.length ∧ t ≤ pos ℓ w i := ⟨w.length, le_rfl, hL⟩
  obtain ⟨hil, hit⟩ := Nat.find_spec hex
  have hi0 : 0 < Nat.find hex := by
    by_contra h
    have h0' : Nat.find hex = 0 := by omega
    rw [h0', pos_zero] at hit
    linarith
  refine ⟨Nat.find hex, hi0, hil, ?_, hit⟩
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simp only [not_and, not_le] at hmin
  exact hmin (by omega)

/-- **Tile location under the substitution.** -/
theorem tile_at_image (hℓ : σ.LengthVec β ℓ) (X : List (Fin 2)) (t : ℝ) (i i' : ℕ) (hi : i < X.length)
    (hit : pos ℓ X i ≤ t) (hit' : t < pos ℓ X (i + 1))
    (hi' : i' < (X.flatMap σ.img).length)
    (hjt : pos ℓ (X.flatMap σ.img) i' ≤ β * t) (hjt' : β * t < pos ℓ (X.flatMap σ.img) (i' + 1)) (hβ : 0 < β) :
    iota σ X i ≤ i' ∧ i' < iota σ X (i + 1) := by
  have hpos := hℓ.1
  have e1 := pos_image σ hℓ X i hi.le
  have e2 := pos_image σ hℓ X (i + 1) hi
  constructor
  · by_contra h
    push Not at h
    have := pos_mono ℓ hpos (X.flatMap σ.img) (show i' + 1 ≤ iota σ X i by omega)
    nlinarith
  · by_contra h
    push Not at h
    have := pos_mono ℓ hpos (X.flatMap σ.img) h
    nlinarith

/-- **First index reaching a level, under the substitution.** -/
theorem first_ge_image (hℓ : σ.LengthVec β ℓ) (X : List (Fin 2)) (t : ℝ) (i i' : ℕ) (hi0 : 0 < i)
    (hi : i ≤ X.length) (hit : pos ℓ X (i - 1) < t) (hit' : t ≤ pos ℓ X i)
    (hi'0 : 0 < i') (hi' : i' ≤ (X.flatMap σ.img).length)
    (hjt : pos ℓ (X.flatMap σ.img) (i' - 1) < β * t) (hjt' : β * t ≤ pos ℓ (X.flatMap σ.img) i') (hβ : 0 < β) :
    iota σ X (i - 1) < i' ∧ i' ≤ iota σ X i := by
  have hpos := hℓ.1
  have e1 := pos_image σ hℓ X (i - 1) (by omega)
  have e2 := pos_image σ hℓ X i hi
  constructor
  · by_contra h
    push Not at h
    have := pos_mono ℓ hpos (X.flatMap σ.img) h
    nlinarith
  · by_contra h
    push Not at h
    have := pos_mono ℓ hpos (X.flatMap σ.img) (show iota σ X i ≤ i' - 1 by omega)
    nlinarith

/-! ### Segment helpers -/

/-- The segment `w[a, b)`. -/
def seg (w : List (Fin 2)) (a b : ℕ) : List (Fin 2) := (w.drop a).take (b - a)

theorem vsum_seg (w : List (Fin 2)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    vsum ((seg w a b).map step) = vert 0 w b - vert 0 w a := by
  rw [vert_zero_eq_vsum w b hb, vert_zero_eq_vsum w a (by omega)]
  have : w.take b = w.take a ++ seg w a b := by
    simp only [seg]
    conv_lhs => rw [show b = a + (b - a) from by omega]
    rw [List.take_add]
  rw [this, List.map_append, vsum_append]; abel

theorem seg_split (w : List (Fin 2)) {a a' b' b : ℕ} (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b) :
    seg w a b = seg w a a' ++ seg w a' b' ++ seg w b' b := by
  simp only [seg]
  have e1 : (w.drop a).take (b - a) = (w.drop a).take (a' - a) ++ ((w.drop a).drop (a' - a)).take (b - a') := by
    conv_lhs => rw [show b - a = (a' - a) + (b - a') from by omega]
    rw [List.take_add]
  have e2 : (w.drop a).drop (a' - a) = w.drop a' := by
    rw [List.drop_drop]; congr 1; omega
  have e3 : (w.drop a').take (b - a') = (w.drop a').take (b' - a') ++ ((w.drop a').drop (b' - a')).take (b - b') := by
    conv_lhs => rw [show b - a' = (b' - a') + (b - b') from by omega]
    rw [List.take_add]
  have e4 : (w.drop a').drop (b' - a') = w.drop b' := by
    rw [List.drop_drop]; congr 1; omega
  rw [e1, e2, e3, e4, List.append_assoc]

theorem seg_length (w : List (Fin 2)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    (seg w a b).length = b - a := by
  simp [seg]; omega

/-- Vertices of a dropped word are shifted vertices. -/
theorem vert_drop (w : List (Fin 2)) (a i : ℕ) (hai : a + i ≤ w.length) :
    vert (vert 0 w a) (w.drop a) i = vert 0 w (a + i) := by
  induction i with
  | zero => simp [vert]
  | succ i ih =>
    have h1 : i < (w.drop a).length := by simp; omega
    have h2 : a + i < w.length := by omega
    rw [show a + (i + 1) = (a + i) + 1 from by omega]
    show vert (vert 0 w a) (w.drop a) i + (if h : i < (w.drop a).length then step (w.drop a)[i] else 0) =
      vert 0 w (a + i) + (if h : a + i < w.length then step w[a + i] else 0)
    rw [dif_pos h1, dif_pos h2, ih (by omega), List.getElem_drop]

/-- A segment of `b − a` tiles spans at most `(b − a) ℓmax`. -/
theorem pos_sub_le (w : List (Fin 2)) (lmax : ℝ) (hl : ∀ c, ℓ c ≤ lmax) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.length) : pos ℓ w b - pos ℓ w a ≤ (b - a : ℕ) * lmax := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [pos_succ ℓ w b (by omega)]
    have := ih (by omega)
    have := hl w[b]
    push_cast [show b + 1 - a = (b - a) + 1 by omega]
    have e : ((b - a : ℕ) + 1 : ℝ) * lmax = ((b - a : ℕ) : ℝ) * lmax + lmax := by ring
    linarith

/-- A letter-weighted sum is the letter counts paired with the weights. -/
theorem sum_map_letter (U : List (Fin 2)) (g : Fin 2 → ℤ) :
    (U.map g).sum = (vsum (U.map step)).1 * g 0 + (vsum (U.map step)).2 * g 1 := by
  induction U with
  | nil => simp [vsum]
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons, ih, vsum, Prod.fst_add, Prod.snd_add]
    fin_cases a <;> simp [step] <;> ring

/-- The strip loop is a two-path loop. -/
theorem loop_eq_loopOf (w w' : List (Fin 2)) (p q : ℤ × ℤ) (N : ℕ) (hN : N ≤ w.length) (hN' : N ≤ w'.length) :
    loop (wordStep w) (wordStep w') p q N =
      loopOf (w.take N) (w'.take N) (Q (wordStep w') q N - P (wordStep w) p N) (q - p) := by
  have hs : ∀ (v : List (Fin 2)), N ≤ v.length → stepsUpTo (wordStep v) N = (v.take N).map step := by
    intro v hv
    simp only [stepsUpTo]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, wordStep]
      have : i < v.length := by simp at h1; omega
      simp [this]
  simp only [loop, loopOf, rpath, hs w hN, hs w' hN', neg_sub]

end TwoLetter

end PisotSpec
