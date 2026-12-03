import Foundations.Substitutions.Dynamics.TwoLetterTrapPaths

/-!
# Vertices and segments of substituted words

For `X' = σ(X)` (`X.flatMap σ.img`) and `ι(n) = |σ(X[<n])|`:

* `vert_zero_eq_vsum`: `vert 0 w i = Σ_{j<i} step w_j`.
* `vert_image`: `vert 0 σ(X) (ι n) = M · vert 0 X n` — the image of the `n`-th vertex.
* `segment_image`: the letters of `σ(X)` between `ι a` and `ι b` are `σ` of the letters of `X` between `a`, `b`.
* `iota_mono`, `iota_le`: `ι` is monotone and `ι n ≤ |σ(X)|`.
-/

namespace PisotSpec

namespace TwoLetter

variable (σ : Subst 2)

theorem vert_zero_eq_vsum (w : List (Fin 2)) (i : ℕ) (hi : i ≤ w.length) :
    vert 0 w i = vsum ((w.take i).map step) := by
  induction i with
  | zero => simp [vert, vsum]
  | succ i ih =>
    have hi' : i < w.length := by omega
    rw [show vert 0 w (i + 1) = vert 0 w i + step w[i] by simp [vert, hi'], ih (by omega),
      List.take_succ_eq_append_getElem hi', List.map_append, vsum_append]
    simp [vsum]

theorem vsum_map_step_flatMap (X : List (Fin 2)) :
    vsum ((X.flatMap σ.img).map step) = mulM σ.img (vsum (X.map step)) := by
  induction X with
  | nil => simp [vsum, mulM_zero]
  | cons a X ih =>
    simp only [List.flatMap_cons, List.map_append, vsum_append, ih, List.map_cons, vsum, mulM_add]
    congr 1
    exact vsum_ipath σ.img a

/-- Index of the image of the `n`-th vertex. -/
def iota (X : List (Fin 2)) (n : ℕ) : ℕ := ((X.take n).flatMap σ.img).length

theorem take_iota (X : List (Fin 2)) (n : ℕ) :
    (X.flatMap σ.img).take (iota σ X n) = (X.take n).flatMap σ.img := by
  conv_lhs => rw [← List.take_append_drop n X, List.flatMap_append]
  simp [iota]

theorem iota_le (X : List (Fin 2)) (n : ℕ) : iota σ X n ≤ (X.flatMap σ.img).length := by
  unfold iota
  have h := congrArg (fun l => (l.flatMap σ.img).length) (List.take_append_drop n X)
  simp only [List.flatMap_append, List.length_append] at h
  omega

theorem iota_mono (X : List (Fin 2)) {a b : ℕ} (hab : a ≤ b) : iota σ X a ≤ iota σ X b := by
  simp only [iota]
  have hb : X.take b = X.take a ++ (X.drop a).take (b - a) := by
    conv_lhs => rw [show b = a + (b - a) from by omega]
    rw [List.take_add]
  rw [hb, List.flatMap_append, List.length_append]
  omega

/-- **Image of a vertex.** -/
theorem vert_image (X : List (Fin 2)) (n : ℕ) (hn : n ≤ X.length) :
    vert 0 (X.flatMap σ.img) (iota σ X n) = mulM σ.img (vert 0 X n) := by
  rw [vert_zero_eq_vsum _ _ (iota_le σ X n), take_iota, vsum_map_step_flatMap, vert_zero_eq_vsum _ _ hn]

/-- **Image of a segment.** -/
theorem segment_image (X : List (Fin 2)) {a b : ℕ} (hab : a ≤ b) :
    ((X.flatMap σ.img).drop (iota σ X a)).take (iota σ X b - iota σ X a) =
      ((X.drop a).take (b - a)).flatMap σ.img := by
  have hb : X.take b = X.take a ++ (X.drop a).take (b - a) := by
    conv_lhs => rw [show b = a + (b - a) from by omega]
    rw [List.take_add]
  have hX : X.flatMap σ.img = (X.take a).flatMap σ.img ++ ((X.drop a).take (b - a)).flatMap σ.img ++
      (X.drop b).flatMap σ.img := by
    conv_lhs => rw [← List.take_append_drop b X, hb]
    simp [List.flatMap_append]
  have hia : iota σ X a = ((X.take a).flatMap σ.img).length := rfl
  have hib : iota σ X b = ((X.take a).flatMap σ.img).length +
      (((X.drop a).take (b - a)).flatMap σ.img).length := by
    simp only [iota, hb, List.flatMap_append, List.length_append]
  rw [hX, hia, hib, Nat.add_sub_cancel_left, List.append_assoc, List.drop_left, List.take_left]

end TwoLetter

end PisotSpec
