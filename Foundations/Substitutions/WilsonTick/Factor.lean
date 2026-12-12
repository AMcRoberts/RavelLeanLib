import Foundations.Substitutions.WilsonTick.Ground
import Foundations.Substitutions.WilsonTick.Form

/-! Weak-coupling form of the one-slab Wilson transfer.

* `kin_prod`: the temporal-gauge kernel `kin X Y = exp (-β transition X Y 1)` is a product over
  spatial links of the central function `exp (-β price (X_p Y_p⁻¹))`.
* `weight_one`: `weight X Y 1 = M X · kin X Y · M Y`, with `M = evenPart` the spatial half-weight.
* `heat_repaint`: `heat X (gY) = heat X Y` for every slice gauge transformation `g`; so `heat`
  only sees the gauge projection of what it acts on.
* `heat_factor`: against gauge-invariant functions, `heat` can be replaced by `M · kin · M`.
* `kinetic_form`: for gauge-invariant `f`, the Dirichlet form of the vacuum-normalized transfer is
  `½ ∫∫ (f X - f Y)² · kin X Y · (M h)(X) · (M h)(Y)`. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side} {a : Axis}

variable (a) in
/-- Temporal-gauge kinetic kernel. -/
def kin (β : ℝ) (X Y : Leaf G a n) : ℝ := Real.exp (-β * transition a X Y 1)

theorem kin_prod (β : ℝ) (X Y : Leaf G a n) :
    kin a β X Y = ∏ p, Real.exp (-β * G.price (X p * (Y p)⁻¹)) := by
  unfold kin transition
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [connect]

theorem weight_one (β : ℝ) (X Y : Leaf G a n) :
    Slice.weight a β X Y 1 = evenPart a β X * kin a β X Y * evenPart a β Y := rfl

/-- A slice gauge transformation of the second argument is absorbed by the temporal links. -/
theorem heat_repaint (β : ℝ) (X Y : Leaf G a n) (s : Thread G a n) :
    heatR a β X (repaint a Y s) = heatR a β X Y := by
  unfold heatR
  have hp : MeasurePreserving (fun u : Thread G a n => u * s) (threads n G a) (threads n G a) :=
    measurePreserving_pi _ _ fun v => measurePreserving_mul_right G.probHaar (s v)
  calc ∫ u, Slice.weight a β X (repaint a Y s) u ∂(threads n G a)
      = ∫ u, Slice.weight a β X (repaint a Y (u * s)) 1 ∂(threads n G a) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only
        rw [weight_second, repaint_split]
    _ = ∫ u, Slice.weight a β X (repaint a Y u) 1 ∂(threads n G a) :=
        hp.integral_comp (Homeomorph.mulRight s).measurableEmbedding
          (fun u => Slice.weight a β X (repaint a Y u) 1)
    _ = ∫ u, Slice.weight a β X Y u ∂(threads n G a) :=
        integral_congr_ae (Filter.Eventually.of_forall fun u => (weight_second a β X Y u).symm)

lemma weight_meas (β : ℝ) (X : Leaf G a n) :
    Measurable fun q : Leaf G a n × Thread G a n => Slice.weight a β X q.1 q.2 :=
  ((weight_cont a β).comp (show Continuous fun q : Leaf G a n × Thread G a n => (X, q.1, q.2) by
    fun_prop)).measurable

/-- Against gauge-invariant functions, the one-slab kernel reduces to `M · kin · M`. -/
theorem heat_factor {β : ℝ} (hβ : 0 ≤ β) (X : Leaf G a n) {F : Leaf G a n → ℝ} (hF : BM F)
    (hinv : ∀ (s : Thread G a n) Y, F (repaint a Y s) = F Y) :
    ∫ Y, heatR a β X Y * F Y ∂(trans n G a) = ∫ Y, Slice.weight a β X Y 1 * F Y ∂(trans n G a) := by
  obtain ⟨C, hC⟩ := hF.2
  set Φ : Leaf G a n → Thread G a n → ℝ := fun Y u => Slice.weight a β X Y u * F Y
  have e1 : ∀ Y, heatR a β X Y * F Y = ∫ u, Φ Y u ∂(threads n G a) := fun Y => by
    simp only [Φ, heatR]; rw [integral_mul_const]
  have hm : Measurable (Function.uncurry Φ) := (weight_meas β X).mul (hF.1.comp measurable_fst)
  have hint : Integrable (Function.uncurry Φ) ((trans n G a).prod (threads n G a)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun q => by
      simp only [Φ, Function.uncurry, Real.norm_eq_abs, abs_mul]
      have w0 := (weight_pos a β X q.1 q.2).le
      have w1 := weight_le_one hβ X q.1 q.2
      rw [abs_of_nonneg w0]
      calc Slice.weight a β X q.1 q.2 * |F q.1| ≤ 1 * C :=
            mul_le_mul w1 (hC q.1) (abs_nonneg _) zero_le_one
        _ = C := one_mul C)
  have e2 : ∀ u : Thread G a n, ∫ Y, Φ Y u ∂(trans n G a) =
      ∫ Y, Slice.weight a β X Y 1 * F Y ∂(trans n G a) := fun u => by
    have hpres := leafGauge_preserving (a := a) (n := n) (G := G) u
    have hemb : MeasurableEmbedding (leafGauge a u) := (leafHomeo (a := a) (n := n) (G := G) u).measurableEmbedding
    calc ∫ Y, Φ Y u ∂(trans n G a)
        = ∫ Y, (fun Z => Slice.weight a β X Z 1 * F Z) (leafGauge a u Y) ∂(trans n G a) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
          simp only [Φ]
          rw [weight_second]
          congr 1
          exact (hinv u Y).symm
      _ = ∫ Y, Slice.weight a β X Y 1 * F Y ∂(trans n G a) :=
          hpres.integral_comp hemb (fun Z => Slice.weight a β X Z 1 * F Z)
  simp_rw [e1]
  rw [integral_integral_swap hint]
  simp_rw [e2]
  simp

variable {β : ℝ}

/-- The vacuum is invariant under slice gauge transformations, in `repaint` form. -/
lemma top_repaint (hβ : 0 ≤ β) (Y : Leaf G a n) (s : Thread G a n) :
    top (trans n G a) (heatR a β) (repaint a Y s) = top (trans n G a) (heatR a β) Y :=
  top_gauge hβ s Y

/-- Dirichlet form of the vacuum-normalized Wilson transfer on gauge-invariant functions,
with the kinetic product kernel weighted by `M h` at both ends. -/
theorem kinetic_form (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f)
    (hinv : ∀ (s : Thread G a n) Y, f (repaint a Y s) = f Y) :
    let h := top (trans n G a) (heatR a β)
    let l := lam (trans n G a) (heatR (G := G) a β)
    l * ∫ X, h X ^ 2 * f X ^ 2 ∂(trans n G a) -
        ∫ X, f X * h X * op (trans n G a) (heatR a β) (fun Y => f Y * h Y) X ∂(trans n G a) =
      (1 / 2) * ∫ X, ∫ Y, (f X - f Y) ^ 2 *
        (kin a β X Y * (evenPart a β X * h X) * (evenPart a β Y * h Y)) ∂(trans n G a) ∂(trans n G a) := by
  intro h l
  have hk := slab_bounds (a := a) (G := G) (n := n) hβ
  have hG := heat_ground (a := a) (G := G) (n := n) hβ
  rw [hG.dirichlet hk (heatR_symm a β) hf]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hF : BM fun Y => (f X - f Y) ^ 2 * h Y := by
    have h1 : BM fun Y => f X - f Y := (BM.const (f X)).sub hf
    have := (h1.mul h1).mul hG.bm
    simpa [sq] using this
  have hinvF : ∀ (s : Thread G a n) Y, (fun Y => (f X - f Y) ^ 2 * h Y) (repaint a Y s) =
      (fun Y => (f X - f Y) ^ 2 * h Y) Y := fun s Y => by
    simp only [hinv s Y, top_repaint hβ Y s, h]
  have := heat_factor hβ X hF hinvF
  calc ∫ Y, (f X - f Y) ^ 2 * (h X * heatR a β X Y * h Y) ∂(trans n G a)
      = h X * ∫ Y, heatR a β X Y * ((f X - f Y) ^ 2 * h Y) ∂(trans n G a) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun Y => by ring)
    _ = h X * ∫ Y, Slice.weight a β X Y 1 * ((f X - f Y) ^ 2 * h Y) ∂(trans n G a) := by
        rw [this]
    _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun Y => by
          simp only [weight_one]; ring)

end

end Foundations.Substitutions.WilsonTick
