import Foundations.Substitutions.Dynamics.TrapSegmentBalance

/-!
# Signed pair counts (Lévy area) of balanced pairs

For a word `w` let `area w` be the antisymmetric integer matrix of signed pair counts,
`(area w) a b = #{i < j : w_i = a, w_j = b} − #{i < j : w_i = b, w_j = a}`: the Lévy area of the lattice
path of `w`. A balanced pair `(w, w')` (equal letter counts) is a closed loop of two lattice paths; its area
`area w − area w'` is the first invariant beyond letter counts.

* `area_append`: `area (u ++ v) = area u + area v + (ab u ⊗ ab v − ab v ⊗ ab u)`.
* `area_image`: `area (σ w) = Σ_{a ∈ w} area (σ a) + M (area w) Mᵀ`.
* `area_image_balanced`: for a balanced pair, `area (σ w) − area (σ w') = M (area w − area w') Mᵀ` — the letter
  contributions cancel, so the loop area transforms by `Λ²M`.
* `area_split`: a balanced pair split at a common vertex has area equal to the sum of the parts' areas.

So in a finite σ-closed family of balanced pairs the loop areas form an eigenvector of the family's transfer
matrix for `Λ²M`. Thue–Morse (`0 → 01`, `1 → 10`) has the coincidence-free σ-closed family
`{(01, 10), (10, 01)}`, with areas `±2 (e₀ ∧ e₁)` and `Λ²M = det M = 0`: balanced pairs, σ-closure and
coincidence-freeness alone do not exclude a trap; the algebra of `M` must enter.
-/

open Classical Matrix

namespace PisotSpec

namespace Subst

variable {n : ℕ}

/-- Signed pair counts of a word (Lévy area of its lattice path). -/
def area : List (Fin n) → Matrix (Fin n) (Fin n) ℤ
  | [] => 0
  | a :: w => (vecMulVec (Pi.single a 1) (ab w) - vecMulVec (ab w) (Pi.single a 1)) + area w

theorem ab_nil : ab ([] : List (Fin n)) = 0 := by
  funext a; simp [ab]

theorem ab_cons (a : Fin n) (w : List (Fin n)) : ab (a :: w) = Pi.single a 1 + ab w := by
  funext b
  simp only [ab, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : b = a
  · subst h; simp; ring
  · have : (a == b) = false := by simpa [beq_iff_eq] using Ne.symm h
    simp [this, h]

theorem ab_append (u v : List (Fin n)) : ab (u ++ v) = ab u + ab v := by
  funext a; simp [ab, List.count_append]

/-- The antisymmetric outer product. -/
def wedge (x y : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ := vecMulVec x y - vecMulVec y x

theorem wedge_add_left (x x' y : Fin n → ℤ) : wedge (x + x') y = wedge x y + wedge x' y := by
  simp only [wedge, add_vecMulVec, vecMulVec_add]; abel

theorem wedge_add_right (x y y' : Fin n → ℤ) : wedge x (y + y') = wedge x y + wedge x y' := by
  simp only [wedge, add_vecMulVec, vecMulVec_add]; abel

theorem wedge_zero_left (y : Fin n → ℤ) : wedge 0 y = 0 := by simp [wedge, zero_vecMulVec, vecMulVec_zero]

theorem wedge_zero_right (x : Fin n → ℤ) : wedge x 0 = 0 := by simp [wedge, zero_vecMulVec, vecMulVec_zero]

theorem area_cons (a : Fin n) (w : List (Fin n)) : area (a :: w) = wedge (Pi.single a 1) (ab w) + area w := rfl

/-- **Concatenation.** -/
theorem area_append (u v : List (Fin n)) : area (u ++ v) = area u + area v + wedge (ab u) (ab v) := by
  induction u with
  | nil => simp [area, ab_nil, wedge_zero_left]
  | cons a u ih =>
    rw [List.cons_append, area_cons, area_cons, ih, ab_append, ab_cons, wedge_add_right, wedge_add_left]
    abel

/-- `M (x ⊗ y − y ⊗ x) Mᵀ = Mx ⊗ My − My ⊗ Mx`. -/
theorem conj_wedge (M : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    M * wedge x y * Mᵀ = wedge (M *ᵥ x) (M *ᵥ y) := by
  ext i j
  simp only [wedge, Matrix.mul_apply, Matrix.sub_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable (σ : Subst n)

/-- The image of a word under the substitution. -/
def image (w : List (Fin n)) : List (Fin n) := w.flatMap σ.img

theorem ab_single_img (a : Fin n) : ab (σ.img a) = σ.mat *ᵥ Pi.single a 1 := by
  funext b
  simp [ab, mat, mulVec, dotProduct, Pi.single_apply]

theorem ab_image (w : List (Fin n)) : ab (σ.image w) = σ.mat *ᵥ ab w := by
  induction w with
  | nil => simp [image, ab_nil]
  | cons a w ih =>
    simp only [image, List.flatMap_cons] at ih ⊢
    rw [ab_append, ab_single_img, ih, ab_cons, mulVec_add]

/-- Sum of the letters' own image areas; it depends only on the letter counts. -/
def imgArea (w : List (Fin n)) : Matrix (Fin n) (Fin n) ℤ := (w.map fun a => area (σ.img a)).sum

theorem imgArea_eq_counts (w : List (Fin n)) : σ.imgArea w = ∑ a, (ab w a) • area (σ.img a) := by
  induction w with
  | nil => simp [imgArea, ab_nil]
  | cons b w ih =>
    simp only [imgArea, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ab_cons]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Image area.** `area (σ w) = Σ_{a ∈ w} area (σ a) + M (area w) Mᵀ`. -/
theorem area_image (w : List (Fin n)) : area (σ.image w) = σ.imgArea w + σ.mat * area w * σ.matᵀ := by
  induction w with
  | nil => simp [image, imgArea, area]
  | cons a w ih =>
    simp only [image, List.flatMap_cons, imgArea, List.map_cons, List.sum_cons] at ih ⊢
    rw [area_append, ih, area_cons, Matrix.mul_add, Matrix.add_mul, conj_wedge, ab_single_img]
    rw [show w.flatMap σ.img = σ.image w from rfl, ab_image]
    abel

/-- **Balanced pairs: the loop area transforms by `Λ²M`.** -/
theorem area_image_balanced {w w' : List (Fin n)} (h : ab w = ab w') :
    area (σ.image w) - area (σ.image w') = σ.mat * (area w - area w') * σ.matᵀ := by
  rw [area_image, area_image, σ.imgArea_eq_counts w, σ.imgArea_eq_counts w', h, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- The central coordinate of the inverse plus signature multiplied by
the minus signature, in the doubled-area convention of `area`. -/
def relativeArea (u v : List (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  area v - area u - wedge (ab u) (ab v)

/-- The central increment from two literal prefixes at an unaligned
first-level coordinate. -/
def relativeAreaIncrement (d : Fin n → ℤ) (u v : List (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  area v - area u + wedge d (ab u + ab v) - wedge (ab u) (ab v)

theorem relativeArea_append (u v a b : List (Fin n)) :
    relativeArea (u ++ a) (v ++ b) =
      relativeArea u v + relativeAreaIncrement (ab v - ab u) a b := by
  unfold relativeArea relativeAreaIncrement
  rw [area_append, area_append, ab_append, ab_append]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, wedge, vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply]
  ring

/-- Substitution transports the central coordinate by the exterior
action plus the letter-area correction. No balance assumption is used. -/
theorem relativeArea_image (u v : List (Fin n)) :
    relativeArea (σ.image u) (σ.image v) =
      σ.mat * relativeArea u v * σ.matᵀ + (σ.imgArea v - σ.imgArea u) := by
  unfold relativeArea
  rw [area_image, area_image, ab_image, ab_image]
  simp only [Matrix.mul_sub, Matrix.sub_mul, conj_wedge]
  abel

/-- The affine quadratic contribution is retained even when the two
histories have the same first-level displacement increment. -/
theorem relativeAreaIncrement_sub_of_same_displacement
    (d k : Fin n → ℤ) (u v u' v' : List (Fin n))
    (h : ab v - ab u = k) (h' : ab v' - ab u' = k) :
    relativeAreaIncrement d u v - relativeAreaIncrement d u' v' =
      (area v - area u) - (area v' - area u') +
        wedge (d + (d + k)) (ab u - ab u') := by
  have hv : ab v = ab u + k := by rw [← h]; abel
  have hv' : ab v' = ab u' + k := by rw [← h']; abel
  unfold relativeAreaIncrement
  rw [hv, hv']
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, wedge, vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply]
  ring

/-- Comparing the two orders of equal-depth returns on their common
first-level fibre removes the initial central coordinate. -/
theorem area_affine_exchange
    (A x k l : Matrix (Fin n) (Fin n) ℤ) :
    (A * (A * x * Aᵀ + l) * Aᵀ + k) -
      (A * (A * x * Aᵀ + k) * Aᵀ + l) =
      A * (l - k) * Aᵀ - (l - k) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- **Splitting at a common vertex.** If `u = u₁ ++ u₂`, `v = v₁ ++ v₂`, `ab u₁ = ab v₁`, `ab u₂ = ab v₂`,
the loop area of `(u, v)` is the sum of the loop areas of `(u₁, v₁)` and `(u₂, v₂)`. -/
theorem area_split (u₁ u₂ v₁ v₂ : List (Fin n)) (h₁ : ab u₁ = ab v₁) (h₂ : ab u₂ = ab v₂) :
    area (u₁ ++ u₂) - area (v₁ ++ v₂) = (area u₁ - area v₁) + (area u₂ - area v₂) := by
  rw [area_append, area_append, h₁, h₂]; abel

end Subst

end PisotSpec
