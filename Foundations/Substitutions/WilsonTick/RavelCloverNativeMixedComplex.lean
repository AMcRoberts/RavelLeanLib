import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedPlane

/-! # Complex bounded spectators against an arbitrary reflected field -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


theorem bounded_cost {X : HalfRead g slope N p} {A : ℝ} (bd : ∀ U, |X U| ≤ A) :
    cost g slope N p X ≤ A^2 := by
  have := law_prob g slope N p
  have cap (U : Configuration g L) : ‖X (posPart U) * X (mirPart U)‖ ≤ A^2 := by
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (bd _) (bd _) (abs_nonneg _) ((abs_nonneg _).trans (bd (posPart U)))
  have h : |cost g slope N p X| ≤ A^2 := by
    simpa [cost,pairing,reflForm,Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := law g slope N p) (Eventually.of_forall cap)
  exact (le_abs_self _).trans h

theorem cross_real (hs : 0 ≤ slope) {X Y : HalfRead g slope N p}
    (cx : Continuous X) (cy : Continuous Y) {B : ℝ}
    (bx : cost g slope N p X ≤ B) (by' : cost g slope N p Y ≤ B) :
    |pairing g slope N p X Y| ≤ B := by
  have nx := pairing_nonneg hs N p cx
  have ny := pairing_nonneg hs N p cy
  apply le_of_sq_le_sq _ (nx.trans bx)
  rw [sq_abs,sq B]
  exact ((optimal_cost hs N p cx).1.2 _ cy).trans (mul_le_mul bx by' ny (nx.trans bx))

theorem cross_complex (hs : 0 ≤ slope) {X : halfField g slope N p → ℂ}
    {Y : HalfRead g slope N p} (cx : Continuous X) (cy : Continuous Y)
    {A B : ℝ} (bound : ∀ U, ‖X U‖ ≤ A) (by' : cost g slope N p Y ≤ B) :
    ‖∫ U : Configuration g L, X (posPart U) * (Y (mirPart U) : ℂ) ∂law g slope N p‖ ≤
      2 * max (A^2) B := by
  have := law_prob g slope N p
  let f := fun U : Configuration g L => X (posPart U) * (Y (mirPart U) : ℂ)
  have cf : Continuous f := (cx.comp posPart_continuous).mul
    (Complex.continuous_ofReal.comp (cy.comp mirPart_continuous))
  have hi : Integrable f (law g slope N p) :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have re : (∫ U, f U ∂law g slope N p).re =
      pairing g slope N p (fun V => (X V).re) Y := by
    change RCLike.re (∫ U, f U ∂law g slope N p) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with U
    change (f U).re = _
    simp [f]
  have im : (∫ U, f U ∂law g slope N p).im =
      pairing g slope N p (fun V => (X V).im) Y := by
    change RCLike.im (∫ U, f U ∂law g slope N p) = _
    rw [← integral_im hi]
    apply integral_congr_ae
    filter_upwards with U
    change (f U).im = _
    simp [f]
  refine (Complex.norm_le_abs_re_add_abs_im (∫ U, f U ∂law g slope N p)).trans ?_
  rw [re,im,two_mul]
  have byB := by'.trans (le_max_right (A^2) B)
  exact add_le_add
    (cross_real hs (Complex.continuous_re.comp cx) cy ((bounded_cost fun V => (Complex.abs_re_le_norm (X V)).trans
      (bound V)).trans (le_max_left _ _)) byB)
    (cross_real hs (Complex.continuous_im.comp cx) cy ((bounded_cost fun V => (Complex.abs_im_le_norm (X V)).trans
      (bound V)).trans (le_max_left _ _)) byB)

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
