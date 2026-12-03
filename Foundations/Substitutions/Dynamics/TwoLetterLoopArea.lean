import Foundations.Substitutions.Dynamics.TwoLetterPlanarity

/-!
# Lévy area of two-letter lattice loops and its substitution law

For a list of steps `v₀, …, v_{m-1} ∈ ℤ²`, `larea = Σ_{i<j} vᵢ × vⱼ` (twice the signed area swept, for a
closed loop twice the enclosed signed area). A loop of the two-letter seam argument is a list of *items*:
signed letter steps `±e_a` (the plus path forward, the minus path reversed with negated steps) and raw vectors
(the connectors). Under the substitution, a positive letter becomes the path of `σ(a)`, a negative letter the
reversed negated path of `σ(a)`, a vector `v` becomes `M v`.

* `larea_append` (Chen): `larea (u ++ v) = larea u + larea v + Σu × Σv`.
* `larea_revneg`: reversing and negating a path negates its area.
* `larea_image`: `larea (image) = det M · larea (items) + Σ_items ε · larea (σ a)` — the substitution law used for
  `Λ' = det(M) Λ + O(1)`.
-/

namespace PisotSpec

namespace TwoLetter

/-- The scalar cross product on `ℤ²`. -/
def cross (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

def vsum : List (ℤ × ℤ) → ℤ × ℤ
  | [] => 0
  | v :: vs => v + vsum vs

/-- Lévy area of a step list. -/
def larea : List (ℤ × ℤ) → ℤ
  | [] => 0
  | v :: vs => cross v (vsum vs) + larea vs

theorem cross_add_right (u v w : ℤ × ℤ) : cross u (v + w) = cross u v + cross u w := by
  simp [cross, Prod.fst_add, Prod.snd_add]; ring

theorem cross_add_left (u v w : ℤ × ℤ) : cross (u + v) w = cross u w + cross v w := by
  simp [cross, Prod.fst_add, Prod.snd_add]; ring

theorem cross_zero_right (u : ℤ × ℤ) : cross u 0 = 0 := by simp [cross]

theorem cross_zero_left (u : ℤ × ℤ) : cross 0 u = 0 := by simp [cross]

theorem cross_neg_left (u v : ℤ × ℤ) : cross (-u) v = -cross u v := by simp [cross]; ring

theorem cross_neg_right (u v : ℤ × ℤ) : cross u (-v) = -cross u v := by simp [cross]; ring

theorem cross_swap (u v : ℤ × ℤ) : cross v u = -cross u v := by simp [cross]; ring

theorem vsum_append (u v : List (ℤ × ℤ)) : vsum (u ++ v) = vsum u + vsum v := by
  induction u with
  | nil => simp [vsum]
  | cons a u ih => simp [vsum, ih, add_assoc]

/-- **Chen.** -/
theorem larea_append (u v : List (ℤ × ℤ)) :
    larea (u ++ v) = larea u + larea v + cross (vsum u) (vsum v) := by
  induction u with
  | nil => simp [larea, vsum, cross_zero_left]
  | cons a u ih =>
    simp only [List.cons_append, larea, vsum, ih, vsum_append, cross_add_right, cross_add_left]
    ring

theorem vsum_map_neg (u : List (ℤ × ℤ)) : vsum (u.map Neg.neg) = -vsum u := by
  induction u with
  | nil => simp [vsum]
  | cons a u ih => simp [vsum, ih]; abel

theorem vsum_reverse (u : List (ℤ × ℤ)) : vsum u.reverse = vsum u := by
  induction u with
  | nil => simp [vsum]
  | cons a u ih => simp [vsum, vsum_append, ih, add_comm]

theorem larea_single (v : ℤ × ℤ) : larea [v] = 0 := by simp [larea, vsum, cross_zero_right]

/-- Reversing a path and negating its steps negates its area. -/
theorem larea_revneg (u : List (ℤ × ℤ)) : larea ((u.map Neg.neg).reverse) = -larea u := by
  induction u with
  | nil => simp [larea]
  | cons a u ih =>
    simp only [List.map_cons, List.reverse_cons, larea_append, ih, larea, vsum_reverse,
      vsum_map_neg, vsum, cross_zero_right]
    simp only [add_zero, cross_neg_left, cross_neg_right, neg_neg, cross_swap (vsum u) a]
    ring

/-- Loop items: a signed letter step or a raw vector. -/
inductive Item
  | letter (a : Fin 2) (pos : Bool)
  | vec (v : ℤ × ℤ)

/-- The step of an item. -/
def Item.val : Item → ℤ × ℤ
  | .letter a true => step a
  | .letter a false => -step a
  | .vec v => v

variable (w : Fin 2 → List (Fin 2))

/-- The incidence matrix of the two-letter substitution `w`, acting on `ℤ²`. -/
def mat2 (a b : Fin 2) : ℤ := ((w b).count a : ℤ)

def mulM (v : ℤ × ℤ) : ℤ × ℤ :=
  (mat2 w 0 0 * v.1 + mat2 w 0 1 * v.2, mat2 w 1 0 * v.1 + mat2 w 1 1 * v.2)

def det2 : ℤ := mat2 w 0 0 * mat2 w 1 1 - mat2 w 0 1 * mat2 w 1 0

/-- The path of `σ(a)`. -/
def ipath (a : Fin 2) : List (ℤ × ℤ) := (w a).map step

/-- The image of an item. -/
def Item.image : Item → List (ℤ × ℤ)
  | .letter a true => ipath w a
  | .letter a false => ((ipath w a).map Neg.neg).reverse
  | .vec v => [mulM w v]

/-- The correction of an item: the signed area of the image of a letter, `0` for a vector. -/
def Item.corr : Item → ℤ
  | .letter a true => larea (ipath w a)
  | .letter a false => -larea (ipath w a)
  | .vec _ => 0

theorem cross_mulM (u v : ℤ × ℤ) : cross (mulM w u) (mulM w v) = det2 w * cross u v := by
  simp [cross, mulM, det2]; ring

theorem mulM_add (u v : ℤ × ℤ) : mulM w (u + v) = mulM w u + mulM w v := by
  simp [mulM, Prod.fst_add, Prod.snd_add]; constructor <;> ring

theorem mulM_neg (u : ℤ × ℤ) : mulM w (-u) = -mulM w u := by
  simp [mulM]; constructor <;> ring

theorem mulM_zero : mulM w 0 = 0 := by simp [mulM]

theorem vsum_ipath (a : Fin 2) : vsum (ipath w a) = mulM w (step a) := by
  simp only [ipath]
  have key : ∀ l : List (Fin 2), vsum (l.map step) = ((l.count 0 : ℤ), (l.count 1 : ℤ)) := by
    intro l
    induction l with
    | nil => simp [vsum]; rfl
    | cons b l ih =>
      simp only [List.map_cons, vsum, ih, List.count_cons]
      fin_cases b <;> simp [step] <;> ring
  rw [key]
  fin_cases a <;> simp [mulM, mat2, step]

theorem vsum_image (it : Item) : vsum (it.image w) = mulM w it.val := by
  cases it with
  | letter a pos =>
    cases pos
    · simp only [Item.image, Item.val, vsum_reverse, vsum_map_neg, vsum_ipath, mulM_neg]
    · simp only [Item.image, Item.val, vsum_ipath]
  | vec v => simp [Item.image, Item.val, vsum]

theorem larea_item_image (it : Item) : larea (it.image w) = it.corr w := by
  cases it with
  | letter a pos =>
    cases pos
    · simp only [Item.image, Item.corr, larea_revneg]
    · simp only [Item.image, Item.corr]
  | vec v => simp [Item.image, Item.corr, larea_single]

/-- **Substitution law for loop areas.** -/
theorem larea_image (items : List Item) :
    larea (items.flatMap (Item.image w)) =
      det2 w * larea (items.map Item.val) + (items.map (Item.corr w)).sum := by
  induction items with
  | nil => simp [larea]
  | cons it items ih =>
    have hs : vsum (items.flatMap (Item.image w)) = mulM w (vsum (items.map Item.val)) := by
      clear ih
      induction items with
      | nil => simp [vsum, mulM_zero]
      | cons it' items ih' => simp only [List.flatMap_cons, vsum_append, ih', vsum_image, List.map_cons, vsum, mulM_add]
    simp only [List.flatMap_cons, larea_append, ih, larea_item_image, vsum_image, hs, cross_mulM,
      List.map_cons, larea, List.sum_cons]
    ring

end TwoLetter

end PisotSpec
