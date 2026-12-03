import Foundations.Substitutions.Dynamics.TwoLetterImage

/-!
# Trimming a two-path loop

`loopOf U V c₁ c₀` is the closed lattice loop: the plus path of the word `U`, the end connector `c₁`, the minus
path of `V` reversed and negated, and the start connector `−c₀` (`c₀` = minus start − plus start,
`c₁` = minus end − plus end).

* `larea_loopOf_trim`: if `U = U₁ ++ U' ++ U₂` and `V = V₁ ++ V' ++ V₂`, then
  `larea (loopOf U V c₁ c₀) = larea (loopOf U' V' c₁' c₀') + larea E₂ + larea E₁` with explicit end loops `E₁`,
  `E₂` (the trimmed pieces and the connectors), so the difference is bounded by their lengths
  (`larea_le_norm`).
-/

namespace PisotSpec

namespace TwoLetter

/-- Steps of the reversed negated path of a word. -/
def rpath (V : List (Fin 2)) : List (ℤ × ℤ) := ((V.map step).map Neg.neg).reverse

theorem rpath_append (V W : List (Fin 2)) : rpath (V ++ W) = rpath W ++ rpath V := by
  simp [rpath, List.map_append, List.reverse_append]

theorem vsum_rpath (V : List (Fin 2)) : vsum (rpath V) = -vsum (V.map step) := by
  rw [rpath, vsum_reverse, vsum_map_neg]

/-- The two-path loop. -/
def loopOf (U V : List (Fin 2)) (c₁ c₀ : ℤ × ℤ) : List (ℤ × ℤ) :=
  U.map step ++ [c₁] ++ rpath V ++ [-c₀]

/-- **Trimming a closed two-path loop.** If `U = U₁ ++ U' ++ U₂`, `V = V₁ ++ V' ++ V₂` and the loop closes, its area
is the area of the inner loop plus the areas of the two end loops `E₂ = U₂ · c₁ · rpath V₂` and
`E₁ = rpath V₁ · (−c₀) · U₁`. -/
theorem larea_loopOf_trim (U₁ U' U₂ V₁ V' V₂ : List (Fin 2)) (c₁ c₀ : ℤ × ℤ)
    (hclosed : vsum ((U₁ ++ U' ++ U₂).map step) + c₁ = c₀ + vsum ((V₁ ++ V' ++ V₂).map step)) :
    larea (loopOf (U₁ ++ U' ++ U₂) (V₁ ++ V' ++ V₂) c₁ c₀) =
      larea (loopOf U' V' (vsum (U₂.map step) + c₁ - vsum (V₂.map step))
        (c₀ + vsum (V₁.map step) - vsum (U₁.map step)))
      + larea (rpath V₁ ++ [-c₀] ++ U₁.map step)
      + larea (U₂.map step ++ [c₁] ++ rpath V₂) := by
  set u₁ := U₁.map step
  set u' := U'.map step
  set u₂ := U₂.map step
  set E₂ := u₂ ++ [c₁] ++ rpath V₂ with hE₂
  set E₁ := rpath V₁ ++ [-c₀] ++ u₁ with hE₁
  have hvE₂ : vsum E₂ = vsum u₂ + c₁ - vsum (V₂.map step) := by
    simp only [hE₂, vsum_append, vsum_rpath, vsum]; abel
  have hvE₁ : vsum E₁ = -(c₀ + vsum (V₁.map step) - vsum u₁) := by
    simp only [hE₁, vsum_append, vsum_rpath, vsum]; abel
  -- step 1: collapse E₂
  have e1 : loopOf (U₁ ++ U' ++ U₂) (V₁ ++ V' ++ V₂) c₁ c₀ =
      (u₁ ++ u') ++ E₂ ++ (rpath V' ++ rpath V₁ ++ [-c₀]) := by
    simp only [loopOf, List.map_append, rpath_append, hE₂, u₁, u', u₂, List.append_assoc]
  rw [e1, larea_replace, hvE₂]
  -- step 2: rotate, then collapse E₁
  have hcl : vsum u₁ + vsum (u' ++ [vsum u₂ + c₁ - vsum (V₂.map step)] ++ (rpath V' ++ rpath V₁ ++ [-c₀])) = 0 := by
    simp only [List.map_append, vsum_append] at hclosed
    simp only [vsum_append, vsum_rpath, vsum, add_zero]
    rw [← sub_eq_zero] at hclosed
    rw [show vsum u₁ + (vsum u' + (vsum u₂ + c₁ - vsum (V₂.map step)) +
        (-vsum (V'.map step) + -vsum (V₁.map step) + -c₀)) =
        vsum u₁ + vsum u' + vsum u₂ + c₁ - (c₀ + (vsum (V₁.map step) + vsum (V'.map step) + vsum (V₂.map step)))
        by abel]
    simpa [u₁, u', u₂] using hclosed
  have e2 : (u₁ ++ u') ++ [vsum u₂ + c₁ - vsum (V₂.map step)] ++ (rpath V' ++ rpath V₁ ++ [-c₀]) =
      u₁ ++ (u' ++ [vsum u₂ + c₁ - vsum (V₂.map step)] ++ (rpath V' ++ rpath V₁ ++ [-c₀])) := by
    simp [List.append_assoc]
  rw [e2, larea_rotate _ _ hcl]
  have e3 : (u' ++ [vsum u₂ + c₁ - vsum (V₂.map step)] ++ (rpath V' ++ rpath V₁ ++ [-c₀])) ++ u₁ =
      (u' ++ [vsum u₂ + c₁ - vsum (V₂.map step)] ++ rpath V') ++ E₁ ++ [] := by
    simp [hE₁, List.append_assoc]
  rw [e3, larea_replace, hvE₁]
  simp only [loopOf, List.append_nil]
  ring

/-- The loop as items: plus letters, the end connector, minus letters reversed and negated, the start connector. -/
def loopItems (U V : List (Fin 2)) (c₁ c₀ : ℤ × ℤ) : List Item :=
  U.map (fun a => Item.letter a true) ++ [Item.vec c₁] ++ (V.map (fun b => Item.letter b false)).reverse ++
    [Item.vec (-c₀)]

theorem loopItems_val (U V : List (Fin 2)) (c₁ c₀ : ℤ × ℤ) :
    (loopItems U V c₁ c₀).map Item.val = loopOf U V c₁ c₀ := by
  simp [loopItems, loopOf, rpath, Item.val, List.map_reverse, Function.comp_def]

variable (σ : Subst 2)

theorem flatMap_ipath (U : List (Fin 2)) : U.flatMap (ipath σ.img) = (U.flatMap σ.img).map step := by
  induction U with
  | nil => simp
  | cons a U ih => simp [List.flatMap_cons, ih, ipath]

theorem loopItems_image (U V : List (Fin 2)) (c₁ c₀ : ℤ × ℤ) :
    (loopItems U V c₁ c₀).flatMap (Item.image σ.img) =
      loopOf (U.flatMap σ.img) (V.flatMap σ.img) (mulM σ.img c₁) (mulM σ.img c₀) := by
  have hU : (U.map (fun a => Item.letter a true)).flatMap (Item.image σ.img) = (U.flatMap σ.img).map step := by
    rw [List.flatMap_map, ← flatMap_ipath]; rfl
  have hV : ((V.map (fun b => Item.letter b false)).reverse).flatMap (Item.image σ.img) =
      rpath (V.flatMap σ.img) := by
    induction V with
    | nil => simp [rpath]
    | cons b V ih =>
      simp only [List.map_cons, List.reverse_cons, List.flatMap_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Item.image, rpath, List.flatMap_cons, List.map_append,
        List.reverse_append, ipath]
  simp only [loopItems, loopOf, List.flatMap_append, hU, hV, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Item.image, mulM_neg]

theorem loopItems_corr (U V : List (Fin 2)) (c₁ c₀ : ℤ × ℤ) :
    ((loopItems U V c₁ c₀).map (Item.corr σ.img)).sum =
      (U.map fun a => larea (ipath σ.img a)).sum - (V.map fun b => larea (ipath σ.img b)).sum := by
  have hneg : ∀ (l : List (Fin 2)) (f : Fin 2 → ℤ), (l.map fun x => -f x).sum = -(l.map f).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  simp [loopItems, Item.corr, List.map_reverse, List.sum_reverse, Function.comp_def, sub_eq_add_neg, hneg]

/-- **Substitution law for two-path loops.** -/
theorem larea_loopOf_image (U V : List (Fin 2)) (c₁ c₀ : ℤ × ℤ) :
    larea (loopOf (U.flatMap σ.img) (V.flatMap σ.img) (mulM σ.img c₁) (mulM σ.img c₀)) =
      det2 σ.img * larea (loopOf U V c₁ c₀) +
        ((U.map fun a => larea (ipath σ.img a)).sum - (V.map fun b => larea (ipath σ.img b)).sum) := by
  rw [← loopItems_image, larea_image, loopItems_val, loopItems_corr]

end TwoLetter

end PisotSpec
