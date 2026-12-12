import Foundations.Substitutions.WilsonTick.TransferReplica
import Foundations.Substitutions.WilsonTick.Aligned

/-! Loss of a legal exchange at fixed bridge endpoints. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open Filter MeasureTheory
open scoped BigOperators

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A weight-preserving exchange sees at most four times the centered
variance, for any chosen center. This applies to any composition preserving
the same law, so its bound does not grow with the exchange word. -/
theorem exchange_loss_le_centered {w f f' : X → ℝ} {c : ℝ}
    (hw : ∀ x, 0 ≤ w x)
    (h₁ : Integrable (fun x => w x * (f x - c) ^ 2) μ)
    (h₂ : Integrable (fun x => w x * (f' x - c) ^ 2) μ)
    (he : ∫ x, w x * (f' x - c) ^ 2 ∂μ = ∫ x, w x * (f x - c) ^ 2 ∂μ) :
    (∫ x, w x * (f x - f' x) ^ 2 ∂μ) ≤ 4 * ∫ x, w x * (f x - c) ^ 2 ∂μ := by
  calc
    _ ≤ ∫ x, 2 * (w x * (f x - c) ^ 2 + w x * (f' x - c) ^ 2) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hw x) (sq_nonneg _))
        ((h₁.add h₂).const_mul 2)
      exact Eventually.of_forall fun x => by
        have h := mul_le_mul_of_nonneg_left
          (show (f x - f' x) ^ 2 ≤ 2 * ((f x - c) ^ 2 + (f' x - c) ^ 2) by
            nlinarith only [sq_nonneg ((f x - c) + (f' x - c))]) (hw x)
        change w x * (f x - f' x) ^ 2 ≤ 2 * (w x * (f x - c) ^ 2 + w x * (f' x - c) ^ 2)
        calc
          _ ≤ w x * (2 * ((f x - c) ^ 2 + (f' x - c) ^ 2)) := h
          _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, integral_add (f := fun x => w x * (f x - c) ^ 2)
        (g := fun x => w x * (f' x - c) ^ 2) h₁ h₂, he]
      ring

/-- The comparison for a measure-preserving gluing. -/
theorem exchange_loss_le_variance (T : X → X) (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} {c : ℝ} (hc : Integrable (fun x => (f x - c) ^ 2) μ) :
    (∫ x, (f x - f (T x)) ^ 2 ∂μ) ≤ 4 * ∫ x, (f x - c) ^ 2 ∂μ := by
  have hmap : Integrable (fun x => (f x - c) ^ 2) (μ.map T) := by rwa [hT.map_eq]
  have h₂ := hmap.comp_measurable hT.measurable
  rw [show (fun x => (f x - c) ^ 2) ∘ T = (fun x => (f (T x) - c) ^ 2) from rfl] at h₂
  have he : (∫ x, (f (T x) - c) ^ 2 ∂μ) = ∫ x, (f x - c) ^ 2 ∂μ := by
    have h := integral_map (μ := μ) hT.measurable.aemeasurable hmap.aestronglyMeasurable
    rw [hT.map_eq] at h
    exact h.symm
  simpa only [one_mul] using exchange_loss_le_centered (μ := μ)
    (w := fun _ => 1) (f := f) (f' := fun x => f (T x)) (c := c)
    (fun _ => zero_le_one) (by simpa only [one_mul] using hc)
    (by simpa only [one_mul] using h₂)
    (by simpa only [one_mul] using he)

/-- A legal gluing that fixes the input information may be centered at the
physical conditional mean of the readout, a function of that input. -/
theorem exchange_loss_fixed_observation (T : X → X) (hT : MeasurePreserving T μ μ)
    {f center : X → ℝ}
    (fixed : ∀ x, center (T x) = center x)
    (hc : Integrable (fun x => (f x - center x) ^ 2) μ) :
    (∫ x, (f x - f (T x)) ^ 2 ∂μ) ≤ 4 * ∫ x, (f x - center x) ^ 2 ∂μ := by
  have h := exchange_loss_le_variance T hT (f := fun x => f x - center x) (c := 0)
    (by simpa only [sub_zero] using hc)
  have e (x : X) :
      (f x - center x - (f (T x) - center (T x))) ^ 2 = (f x - f (T x)) ^ 2 := by
    rw [fixed]
    ring
  simp only [sub_zero, e] at h
  exact h

/-- A conditionally rare failure cannot carry large readout mass at small
physical variance. The hypothesis on the center comes from conditioning
on the initial slice. -/
theorem rare_event_readout {b f g : X → ℝ} {ε : ℝ}
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (hd : Integrable (fun x => (f x - g x) ^ 2) μ)
    (hbg : Integrable (fun x => b x * g x ^ 2) μ)
    (rare : (∫ x, b x * g x ^ 2 ∂μ) ≤ ε * ∫ x, g x ^ 2 ∂μ) :
    (∫ x, b x * f x ^ 2 ∂μ) ≤
      2 * (∫ x, (f x - g x) ^ 2 ∂μ) + 2 * ε * ∫ x, g x ^ 2 ∂μ := by
  calc
    _ ≤ ∫ x, 2 * ((f x - g x) ^ 2 + b x * g x ^ 2) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hb x).1 (sq_nonneg _))
        ((hd.add hbg).const_mul 2)
      refine Eventually.of_forall fun x => ?_
      change b x * f x ^ 2 ≤ 2 * ((f x - g x) ^ 2 + b x * g x ^ 2)
      have h := mul_le_mul_of_nonneg_left
        (show f x ^ 2 ≤ 2 * ((f x - g x) ^ 2 + g x ^ 2) by
          nlinarith only [sq_nonneg (f x - 2 * g x)]) (hb x).1
      have h' := mul_le_of_le_one_left (sq_nonneg (f x - g x)) (hb x).2
      nlinarith only [h, h']
    _ = 2 * (∫ x, (f x - g x) ^ 2 ∂μ) + 2 * ∫ x, b x * g x ^ 2 ∂μ := by
      rw [integral_const_mul, integral_add (f := fun x => (f x - g x) ^ 2)
        (g := fun x => b x * g x ^ 2) hd hbg]
      ring
    _ ≤ _ := by nlinarith only [rare]

/-- The vacuum factors on a long history telescope to its two endpoints. -/
theorem Ground.rowDensity_path [Nonempty X] [IsProbabilityMeasure μ] {k : X → X → ℝ}
    {l : ℝ} {h : X → ℝ} (ground : Ground μ k l h) (x : ℕ → X) (m : ℕ) :
    (∏ i ∈ Finset.range m, rowDensity μ k h (x i) (x (i + 1))) =
      (h (x m) / (l ^ m * h (x 0))) * ∏ i ∈ Finset.range m, k (x i) (x (i + 1)) := by
  induction m with
  | zero =>
      simp [(ground.weight.pos (x 0)).ne']
  | succ i ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, rowDensity, ground.eigen, pow_succ]
      field_simp [ground.lam_pos.ne', (ground.weight.pos (x 0)).ne', (ground.weight.pos (x i)).ne']

/-- Centering at the actual row mean converts the elementary gluing bound
to the loss of the transfer operator. -/
theorem Bounds.centered_row_loss [Nonempty X] [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ : ℝ} (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (x : X) :
    ratio μ k h (fun y => (f y - ratio μ k h f x) ^ 2) x =
      replicaLoss μ k h f x / 2 := by
  let w := rowDensity μ k h x
  let m := ratio μ k h f x
  have hw := hk.rowDensity_bm (μ := μ) hh.bm x
  have hw₁ : ∫ y, w y ∂μ = 1 := hk.rowDensity_one (μ := μ) hh x
  have hwf : ∫ y, w y * f y ∂μ = m := integral_rowDensity_mul h f x
  have hff := (hw.mul (hf.mul hf)).int (μ := μ)
  have hwf' := (hw.mul hf).int (μ := μ)
  have hwc := hw.int (μ := μ)
  have e (y : X) :
      w y * (f y - m) ^ 2 = w y * (f y * f y) - (2 * m) * (w y * f y) + m ^ 2 * w y := by
    ring
  rw [hk.replicaLoss_eq hh hf, ← integral_rowDensity_mul]
  change (∫ y, w y * (f y - m) ^ 2 ∂μ) = _
  simp_rw [e]
  rw [integral_add (f := fun y => w y * (f y * f y) - (2 * m) * (w y * f y))
        (g := fun y => m ^ 2 * w y) (hff.sub (hwf'.const_mul _)) (hwc.const_mul _),
      integral_sub (f := fun y => w y * (f y * f y)) (g := fun y => (2 * m) * (w y * f y))
        hff (hwf'.const_mul _), integral_const_mul, integral_const_mul, hwf, hw₁, mul_one]
  have hq : ∫ y, w y * (f y * f y) ∂μ = ratio μ k h (fun y => f y * f y) x :=
    integral_rowDensity_mul h _ x
  rw [hq]
  change _ - 2 * m * m + m ^ 2 = 2 * (_ - m ^ 2) / 2
  ring

/-- The vacuum-averaged row variance is exactly the physical one-step norm loss. -/
theorem Ground.vacuum_centered_row_loss [Nonempty X] [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ l : ℝ} (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Ground μ k l h) (hsym : ∀ x y, k x y = k y x) (hf : BM f) :
    vac μ h (fun x => ratio μ k h (fun y => (f y - ratio μ k h f x) ^ 2) x) =
      vac μ h (fun x => f x * f x) - vac μ h (fun x => ratio μ k h f x ^ 2) := by
  have e : vac μ h (fun x => ratio μ k h (fun y => (f y - ratio μ k h f x) ^ 2) x) =
      vac μ h (replicaLoss μ k h f) / 2 := by
    unfold vac
    simp_rw [hk.centered_row_loss hh.weight hf, ← mul_div_assoc]
    rw [integral_div]
    ring
  rw [e, hh.vacuum_replica_loss hk hsym hf]
  ring

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Quaternion
open YM YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (onSphere onSphere_meas)

noncomputable section

/-- Order exchange on a centered conditional link. For a split (q=ab)
the crossed order is (ba=a^{-1}qa). The conditional sphere law is unchanged. -/
theorem centered_order_exchange (κ : ℝ) (a : ℍ[ℝ]) (ha : ‖a‖ = 1) :
    MeasurePreserving (onSphere (conjIso a ha)) (dens (fc κ)) (dens (fc κ)) :=
  ⟨onSphere_meas (conjIso a ha), dens_conj ha κ⟩

/-- Both order choices have the identical one-link Wilson weight. -/
theorem factor_order_price (a b : SUtwo.El) : SUtwo.price (a * b) = SUtwo.price (b * a) := by
  have h := SUtwo.price_conj a⁻¹ (a * b)
  rw [show a⁻¹ * (a * b) * (a⁻¹)⁻¹ = b * a by group] at h
  exact h.symm

/-- The Wilson factor weight cancels every order-odd readout, exactly. -/
theorem factor_order_cancel (κ : ℝ) (F : SUtwo.El × SUtwo.El → ℝ)
    (odd : ∀ p, F p.swap = -F p) :
    (∫ p : SUtwo.El × SUtwo.El, F p * Real.exp (-κ * SUtwo.price (p.1 * p.2))
      ∂(SUtwo.probHaar.prod SUtwo.probHaar)) = 0 := by
  let f : SUtwo.El × SUtwo.El → ℝ := fun p => F p * Real.exp (-κ * SUtwo.price (p.1 * p.2))
  have he (p : SUtwo.El × SUtwo.El) : f p.swap = -f p := by
    unfold f
    rw [odd, Prod.fst_swap, Prod.snd_swap, ← factor_order_price p.1 p.2, neg_mul]
  have h := integral_prod_swap (μ := SUtwo.probHaar) (ν := SUtwo.probHaar) f
  simp_rw [he] at h
  rw [integral_neg] at h
  change (∫ p, f p ∂(SUtwo.probHaar.prod SUtwo.probHaar)) = 0
  linarith only [h]

/-- A legal ordered split over two Haar factors integrates to the actual
centered Wilson law on their product. -/
theorem factor_order_marginal (κ : ℝ) {F : SUtwo.El → ℝ} (hF : Continuous F) :
    (∫ p : SUtwo.El × SUtwo.El, F (p.1 * p.2) *
      Real.exp (-κ * SUtwo.price (p.1 * p.2)) ∂(SUtwo.probHaar.prod SUtwo.probHaar)) =
      ∫ u, F u * Real.exp (-κ * SUtwo.price u) ∂SUtwo.probHaar := by
  let f : SUtwo.El → ℝ := fun u => F u * Real.exp (-κ * SUtwo.price u)
  have hc : Continuous f := hF.mul (Real.continuous_exp.comp
    (continuous_const.mul SUtwo.continuous_price))
  have hpair : Continuous fun p : SUtwo.El × SUtwo.El => f (p.1 * p.2) :=
    hc.comp (continuous_fst.mul continuous_snd)
  change (∫ p : SUtwo.El × SUtwo.El, f (p.1 * p.2) ∂(SUtwo.probHaar.prod SUtwo.probHaar)) = _
  rw [integral_prod _ (hpair.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have e (x : SUtwo.El) : (∫ y, f (x * y) ∂SUtwo.probHaar) =
      ∫ y, f y ∂SUtwo.probHaar := by
    exact integral_mul_left_eq_self (μ := SUtwo.probHaar) f x
  simp_rw [e]
  simp [f]

end

end Foundations.Substitutions.WilsonTick.Orient

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice Doeblin

noncomputable section

variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

/-- The centered gluing cost is normalized by the physical Wilson transfer. -/
theorem heat_vacuum_centered_loss (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f) :
    let μ := trans n G a
    let k := heatR (G := G) (n := n) a β
    let h := top μ k
    vac μ h (fun x => ratio μ k h (fun y => (f y - ratio μ k h f x) ^ 2) x) =
      vac μ h (fun x => f x * f x) - vac μ h (fun x => ratio μ k h f x ^ 2) :=
  (heat_ground hβ).vacuum_centered_row_loss (slab_bounds hβ) (heatR_symm a β) hf

end

end Foundations.Substitutions.WilsonTick
