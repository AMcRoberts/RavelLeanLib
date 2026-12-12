import Mathlib

/-!
# The Stepanov form of a frame (model step 1: the Stepanov determinant)

A frame is a finite set `T` of tiles `(a, x)` (type `a`, position `x` in an additive group `G`, e.g. the return
module), with nonnegative type weights `ℓ` (tile lengths). Copies of the frame are shifted by `shift p`
(`p : ι`); copy `p` carries the cell `(a, x)` when `(a, x + shift p) ∈ T`.

* `corr T ℓ s`: length-weighted same-type displacement count `Σ_{t ∈ T} ℓ(t) · [t + s ∈ T]`.
* `gram_entry`: `corr T ℓ (shift q − shift p) = Σ_{cells i} ℓ(i) · ind i p · ind i q` — the Gram matrix of the
  copies' cell indicators.
* `form_eq`: `Σ_{p,q} x_p x_q corr(shift q − shift p) = Σ_{cells i} ℓ(i) · (Σ_p x_p ind i p)²`.
* `gram_posSemidef`, `gram_det_nonneg`: the Gram matrix is positive semidefinite; its determinant is `≥ 0`.
* Multiplicity reading (weights `x ≡ 1`): `stepanov_count` — the form is `Σ_i ℓ(i) · N(i)²`, `N(i)` the number of
  copies agreeing on cell `i`; `total_mult` — `Σ_i ℓ(i) · N(i) = |ι| · Σ_{t∈T} ℓ(t)`; `stepanov_bound` —
  `(|ι| · L)² ≤ (Σ_{p,q} corr) · (Σ_{cells} ℓ)`: copies that rarely agree spread over many cells.
-/

namespace Foundations.FiniteAdelicCarrier.Stepanov

open Finset Matrix

variable {α G ι : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]

/-- Length-weighted same-type displacement count. -/
def corr (T : Finset (α × G)) (ℓ : α → ℝ) (s : G) : ℝ :=
  ∑ t ∈ T, if (t.1, t.2 + s) ∈ T then ℓ t.1 else 0

/-- Cells met by the copies: `(a, x)` with `(a, x + shift p) ∈ T` for some `p`. -/
def cells [Fintype ι] (T : Finset (α × G)) (shift : ι → G) : Finset (α × G) :=
  (T ×ˢ (univ : Finset ι)).image fun tp => (tp.1.1, tp.1.2 - shift tp.2)

/-- Copy `p` carries cell `i`. -/
def ind (T : Finset (α × G)) (shift : ι → G) (i : α × G) (p : ι) : ℝ :=
  if (i.1, i.2 + shift p) ∈ T then 1 else 0

/-- Reindexing: summing over the cells carried by copy `p` is summing over the frame. -/
theorem sum_cells_ind [Fintype ι] (T : Finset (α × G)) (shift : ι → G) (p : ι) (g : α × G → ℝ) :
    ∑ i ∈ cells T shift, ind T shift i p * g i = ∑ t ∈ T, g (t.1, t.2 - shift p) := by
  have h1 : ∑ i ∈ cells T shift, ind T shift i p * g i =
      ∑ i ∈ (cells T shift).filter (fun i => (i.1, i.2 + shift p) ∈ T), g i := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by unfold ind; split_ifs <;> simp
  rw [h1]
  refine sum_nbij' (fun i => (i.1, i.2 + shift p)) (fun t => (t.1, t.2 - shift p)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact (mem_filter.1 hi).2
  · intro t ht
    refine mem_filter.2 ⟨?_, by simpa using ht⟩
    exact mem_image.2 ⟨(t, p), mem_product.2 ⟨ht, mem_univ p⟩, rfl⟩
  · intro i _
    simp
  · intro t _
    simp
  · intro i _
    simp

/-- **Gram entries.** -/
theorem gram_entry [Fintype ι] (T : Finset (α × G)) (ℓ : α → ℝ) (shift : ι → G) (p q : ι) :
    corr T ℓ (shift q - shift p) = ∑ i ∈ cells T shift, ℓ i.1 * ind T shift i p * ind T shift i q := by
  have : ∑ i ∈ cells T shift, ℓ i.1 * ind T shift i p * ind T shift i q =
      ∑ i ∈ cells T shift, ind T shift i p * (ℓ i.1 * ind T shift i q) :=
    sum_congr rfl fun i _ => by ring
  rw [this, sum_cells_ind]
  unfold corr ind
  refine sum_congr rfl fun t _ => ?_
  have hpos : t.2 - shift p + shift q = t.2 + (shift q - shift p) := by abel
  simp only [hpos]
  split_ifs <;> simp

/-- The Gram matrix of the copies. -/
def gram [Fintype ι] (T : Finset (α × G)) (ℓ : α → ℝ) (shift : ι → G) : Matrix ι ι ℝ :=
  fun p q => corr T ℓ (shift q - shift p)

/-- **The Stepanov form.** -/
theorem form_eq [Fintype ι] (T : Finset (α × G)) (ℓ : α → ℝ) (shift : ι → G) (x : ι → ℝ) :
    ∑ p, ∑ q, x p * x q * corr T ℓ (shift q - shift p) =
      ∑ i ∈ cells T shift, ℓ i.1 * (∑ p, x p * ind T shift i p) ^ 2 := by
  calc ∑ p, ∑ q, x p * x q * corr T ℓ (shift q - shift p)
      = ∑ p, ∑ q, ∑ i ∈ cells T shift, x p * x q * (ℓ i.1 * ind T shift i p * ind T shift i q) := by
        simp_rw [gram_entry, mul_sum]
    _ = ∑ p, ∑ i ∈ cells T shift, ∑ q, x p * x q * (ℓ i.1 * ind T shift i p * ind T shift i q) :=
        sum_congr rfl fun p _ => sum_comm
    _ = ∑ i ∈ cells T shift, ∑ p, ∑ q, x p * x q * (ℓ i.1 * ind T shift i p * ind T shift i q) := sum_comm
    _ = ∑ i ∈ cells T shift, ℓ i.1 * (∑ p, x p * ind T shift i p) ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring

theorem form_nonneg [Fintype ι] (T : Finset (α × G)) {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (shift : ι → G)
    (x : ι → ℝ) : 0 ≤ ∑ p, ∑ q, x p * x q * corr T ℓ (shift q - shift p) := by
  rw [form_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hℓ i.1) (sq_nonneg _)

/-- **The Stepanov determinant is positive semidefinite.** -/
theorem gram_posSemidef [Fintype ι] (T : Finset (α × G)) {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a)
    (shift : ι → G) : (gram T ℓ shift).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext p q
    simp only [conjTranspose_apply, star_trivial, gram, gram_entry]
    exact sum_congr rfl fun i _ => by ring
  · have h := form_nonneg T hℓ shift x
    have : star x ⬝ᵥ (gram T ℓ shift *ᵥ x) = ∑ p, ∑ q, x p * x q * corr T ℓ (shift q - shift p) := by
      simp only [dotProduct, mulVec, gram, star_trivial, mul_sum]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    rw [this]; exact h

theorem gram_det_nonneg [Fintype ι] [DecidableEq ι] (T : Finset (α × G)) {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a)
    (shift : ι → G) : 0 ≤ (gram T ℓ shift).det :=
  (gram_posSemidef T hℓ shift).det_nonneg

/-- Number of copies carrying cell `i`. -/
def mult [Fintype ι] (T : Finset (α × G)) (shift : ι → G) (i : α × G) : ℝ := ∑ p, ind T shift i p

/-- **Multiplicity reading.** With unit weights the form counts agreements with multiplicity. -/
theorem stepanov_count [Fintype ι] (T : Finset (α × G)) (ℓ : α → ℝ) (shift : ι → G) :
    ∑ p, ∑ q, corr T ℓ (shift q - shift p) = ∑ i ∈ cells T shift, ℓ i.1 * mult T shift i ^ 2 := by
  have := form_eq T ℓ shift (fun _ => 1)
  simp only [one_mul] at this
  exact this

theorem total_mult [Fintype ι] (T : Finset (α × G)) (ℓ : α → ℝ) (shift : ι → G) :
    ∑ i ∈ cells T shift, ℓ i.1 * mult T shift i = Fintype.card ι * ∑ t ∈ T, ℓ t.1 := by
  simp only [mult, mul_sum]
  rw [sum_comm]
  have : ∀ p : ι, ∑ i ∈ cells T shift, ℓ i.1 * ind T shift i p = ∑ t ∈ T, ℓ t.1 := by
    intro p
    have h := sum_cells_ind T shift p (fun i => ℓ i.1)
    rw [← h]
    exact sum_congr rfl fun i _ => by ring
  simp only [this, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_sum]

/-- **Stepanov bound (multiplicity one).** -/
theorem stepanov_bound [Fintype ι] (T : Finset (α × G)) {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (shift : ι → G) :
    (Fintype.card ι * ∑ t ∈ T, ℓ t.1) ^ 2 ≤
      (∑ p, ∑ q, corr T ℓ (shift q - shift p)) * ∑ i ∈ cells T shift, ℓ i.1 := by
  rw [← total_mult, stepanov_count]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (hℓ i.1) (sq_nonneg _))
    (fun i _ => hℓ i.1) fun i _ => le_of_eq (by ring)

end Foundations.FiniteAdelicCarrier.Stepanov
