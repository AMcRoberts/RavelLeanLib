import YM.Slice.Positive
import Foundations.Substitutions.WilsonTick.Doeblin

/-! The vendored one-slab Wilson transfer kernel `YM.Slice.heat`: real form, symmetry, explicit
bounds, and the resulting Doeblin contraction on a fixed finite lattice.

For `β ≥ 0` every one-slab weight lies in `[exp (-β * slabRange), 1]`, where `slabRange` counts
`2 ×` the plaquettes one slab can carry (`price ∈ [0, 2]`). On a lattice of side `n`, with
`Axis = Fin 4`, a time slice has `3 n³` tiles and `3 n³` small faces, so
`slabRange = 12 n³`. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side} (a : Axis)

/-- The one-slab kernel as a real function. -/
def heatR (β : ℝ) (X Y : Leaf G a n) : ℝ := ∫ u, weight a β X Y u ∂(threads n G a)

theorem heat_eq (β : ℝ) (X Y : Leaf G a n) : heat a β X Y = (heatR a β X Y : ℂ) := by
  unfold heat heatR; exact integral_ofReal

theorem heatR_cont (β : ℝ) : Continuous fun p : Leaf G a n × Leaf G a n => heatR a β p.1 p.2 := by
  have h := Complex.continuous_re.comp (heat_cont (G := G) (n := n) a β)
  refine h.congr fun p => ?_
  simp [Function.comp, heat_eq]

lemma weight_integrable (β : ℝ) (X Y : Leaf G a n) : Integrable (weight a β X Y) (threads n G a) :=
  ((weight_cont a β).comp (show Continuous fun u : Thread G a n => (X, Y, u) by fun_prop)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Reversing the time direction: the kernel is symmetric. -/
theorem heatR_symm (β : ℝ) (X Y : Leaf G a n) : heatR a β X Y = heatR a β Y X := by
  have hp : MeasurePreserving (fun u : Thread G a n => u⁻¹) (threads n G a) (threads n G a) :=
    measurePreserving_pi _ _ fun _ => G.preserve_inv
  unfold heatR
  rw [← hp.integral_comp (Homeomorph.inv (Thread G a n)).measurableEmbedding (weight a β Y X)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => (weight_reflect a β X Y u).symm)

/-- Twice the number of plaquette terms in one slab weight. -/
def slabRange (a : Axis) (n : Side) : ℝ :=
  2 * Fintype.card (SmallFace a n) + 2 * Fintype.card (Tile a n)

lemma potential_nonneg (X : Leaf G a n) : 0 ≤ potential a X :=
  Finset.sum_nonneg fun _ _ => (G.price_range _).1

lemma potential_le (X : Leaf G a n) : potential a X ≤ 2 * Fintype.card (SmallFace a n) := by
  unfold potential
  calc ∑ i, G.price (smallLoop a X i) ≤ ∑ _i : SmallFace a n, (2 : ℝ) :=
        Finset.sum_le_sum fun _ _ => (G.price_range _).2
    _ = _ := by simp [mul_comm]

lemma transition_nonneg (X Y : Leaf G a n) (u : Thread G a n) : 0 ≤ transition a X Y u :=
  Finset.sum_nonneg fun _ _ => (G.price_range _).1

lemma transition_le (X Y : Leaf G a n) (u : Thread G a n) :
    transition a X Y u ≤ 2 * Fintype.card (Tile a n) := by
  unfold transition
  calc ∑ v, G.price (connect a X Y u v) ≤ ∑ _v : Tile a n, (2 : ℝ) :=
        Finset.sum_le_sum fun _ _ => (G.price_range _).2
    _ = _ := by simp [mul_comm]

variable {a}

theorem weight_low {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (u : Thread G a n) :
    Real.exp (-β * slabRange a n) ≤ weight a β X Y u := by
  unfold Slice.weight evenPart slabRange
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left (potential_le a X) hβ
  have h2 := mul_le_mul_of_nonneg_left (potential_le a Y) hβ
  have h3 := mul_le_mul_of_nonneg_left (transition_le a X Y u) hβ
  nlinarith

theorem weight_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (u : Thread G a n) :
    weight a β X Y u ≤ 1 := by
  unfold Slice.weight evenPart
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have h1 := mul_nonneg hβ (potential_nonneg a X)
  have h2 := mul_nonneg hβ (potential_nonneg a Y)
  have h3 := mul_nonneg hβ (transition_nonneg a X Y u)
  nlinarith

theorem heatR_low {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) :
    Real.exp (-β * slabRange a n) ≤ heatR a β X Y := by
  have h := integral_mono (integrable_const (μ := threads n G a) (Real.exp (-β * slabRange a n)))
    (weight_integrable a β X Y) (weight_low hβ X Y)
  simpa [heatR] using h

theorem heatR_high {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) : heatR a β X Y ≤ 1 := by
  have h := integral_mono (weight_integrable a β X Y) (integrable_const (μ := threads n G a) (1 : ℝ))
    (weight_le_one hβ X Y)
  simpa [heatR] using h

/-- The one-slab Wilson kernel satisfies the Doeblin bounds with `δ = exp (-β * slabRange)`. -/
theorem slab_bounds {β : ℝ} (hβ : 0 ≤ β) :
    Doeblin.Bounds (heatR (G := G) (n := n) a β) (Real.exp (-β * slabRange a n)) where
  meas := (heatR_cont a β).stronglyMeasurable
  pos := Real.exp_pos _
  low := heatR_low hβ
  high := heatR_high hβ

/-- Doeblin contraction of the row-normalized one-slab Wilson kernel, on the fixed lattice. -/
theorem slab_contract {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) (g : Leaf G a n → ℝ) (hm : Measurable g)
    (c D : ℝ) (hlo : ∀ y, c ≤ g y) (hhi : ∀ y, g y ≤ c + D) (x x' : Leaf G a n) :
    (Doeblin.step (trans n G a) (heatR a β))^[j] g x -
        (Doeblin.step (trans n G a) (heatR a β))^[j] g x' ≤
      (1 - Real.exp (-β * slabRange a n)) ^ j * D :=
  (slab_bounds hβ).contract j g hm c D hlo hhi x x'

/-! Counting: one slab carries `3 n³` tiles and `3 n³` small faces. -/

theorem card_flat (a : Axis) : Fintype.card (Flat a) = 3 := by
  fin_cases a <;> rfl

theorem card_pair (a : Axis) : Fintype.card (Pair a) = 3 := by
  fin_cases a <;> rfl

theorem card_row (a : Axis) (n : Side) : Fintype.card (Row a n) = n.val ^ 3 := by
  simp [Row, Per, ZMod.card]

theorem slabRange_eq (a : Axis) (n : Side) : slabRange a n = 12 * (n.val : ℝ) ^ 3 := by
  simp only [slabRange, SmallFace, Tile, Fintype.card_prod, card_row, card_pair, card_flat]
  push_cast
  ring

end

end Foundations.Substitutions.WilsonTick
