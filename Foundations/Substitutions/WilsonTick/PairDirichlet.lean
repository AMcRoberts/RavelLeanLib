import Foundations.Substitutions.WilsonTick.PairLift

/-! The signed sector of the unmatched Wilson transfer has two sources
of loss: absorption at a match and variation along surviving paths. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

def pairVacuumWeight (h : X → ℝ) (p : X × X) : ℝ :=
  h p.1 ^ 2 * h p.2 ^ 2

/-- Detailed balance accounts for the variation along surviving edges
as well as the mass removed at coincidence. -/
theorem Ground.pair_dirichlet (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {F : X × X → ℝ} (hF : BM F) :
    let m := μ.prod μ
    let W := pairVacuumWeight h
    let K := unmatchedPair μ k h
    let T := pairStep μ k h
    (∫ p, W p * F p ^ 2 ∂m) - (∫ p, W p * F p * T F p ∂m) =
      (∫ p, (W p * F p ^ 2) * (1 - T (fun _ => 1) p) ∂m) +
        (1 / 2) * ∫ q : (X × X) × (X × X),
          W q.1 * K q.1 q.2 * (F q.1 - F q.2) ^ 2 ∂(m.prod m) := by
  intro m W K T
  let A (q : (X × X) × (X × X)) := W q.1 * K q.1 q.2
  let L (q : (X × X) × (X × X)) := F q.1
  let R (q : (X × X) × (X × X)) := F q.2
  have hw : BM W := (Replica.bm_comp ground.sq_bm measurable_fst).mul
    (Replica.bm_comp ground.sq_bm measurable_snd)
  have hA : BM A := (Replica.bm_comp hw measurable_fst).mul (ground.unmatched_pair_bm hk)
  have hl : BM L := Replica.bm_comp hF measurable_fst
  have hr : BM R := Replica.bm_comp hF measurable_snd
  have il : Integrable (fun q => A q * L q ^ 2) (m.prod m) := by
    simpa only [pow_two] using (hA.mul (hl.mul hl)).int
  have ir : Integrable (fun q => A q * R q ^ 2) (m.prod m) := by
    simpa only [pow_two] using (hA.mul (hr.mul hr)).int
  have ic : Integrable (fun q => A q * (L q * R q)) (m.prod m) := (hA.mul (hl.mul hr)).int
  have flip (p q : X × X) : W p * K p q = W q * K q p := ground.pair_balance symm p q
  have equal : (∫ q, A q * R q ^ 2 ∂(m.prod m)) = ∫ q, A q * L q ^ 2 ∂(m.prod m) := by
    calc
      _ = ∫ q, A q.swap * L q.swap ^ 2 ∂(m.prod m) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          change (W q.1 * K q.1 q.2) * F q.2 ^ 2 = (W q.2 * K q.2 q.1) * F q.2 ^ 2
          rw [flip]
      _ = _ := integral_prod_swap (fun q => A q * L q ^ 2) (μ := m) (ν := m)
  have both (q : (X × X) × (X × X)) : A q * (L q - R q) ^ 2 =
      (A q * L q ^ 2 + A q * R q ^ 2) - 2 * (A q * (L q * R q)) := by ring
  have mass : (∫ q, A q * L q ^ 2 ∂(m.prod m)) =
      ∫ p, (W p * F p ^ 2) * T (fun _ => 1) p ∂m := by
    rw [integral_prod _ il]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    change (∫ q, (W p * K p q) * F p ^ 2 ∂m) =
      W p * F p ^ 2 * ∫ q, K p q * 1 ∂m
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have cross : (∫ q, A q * (L q * R q) ∂(m.prod m)) =
      ∫ p, W p * F p * T F p ∂m := by
    rw [integral_prod _ ic]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    change (∫ q, (W p * K p q) * (F p * F q) ∂m) =
      W p * F p * ∫ q, K p q * F q ∂m
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have drop :
      (∫ p, W p * F p ^ 2 ∂m) - (∫ q, A q * L q ^ 2 ∂(m.prod m)) =
        ∫ p, (W p * F p ^ 2) * (1 - T (fun _ => 1) p) ∂m := by
    rw [mass]
    have bF : BM (fun p => W p * F p ^ 2) := by
      simpa only [pow_two] using hw.mul (hF.mul hF)
    have bS : BM (T (fun _ => 1)) := ground.pairStep_bm hk (BM.const 1)
    have eq (p : X × X) : (W p * F p ^ 2) * (1 - T (fun _ => 1) p) =
        (W p * F p ^ 2) - (W p * F p ^ 2) * T (fun _ => 1) p := by ring
    simp_rw [eq]
    rw [integral_sub bF.int (bF.mul bS).int]
  change _ - _ = _ + (1 / 2) * ∫ q, A q * (L q - R q) ^ 2 ∂(m.prod m)
  simp_rw [both]
  rw [integral_sub (f := fun q => A q * L q ^ 2 + A q * R q ^ 2)
    (g := fun q => 2 * (A q * (L q * R q))) (il.add ir) (ic.const_mul _),
    integral_add il ir, integral_const_mul, equal, cross, ← drop]
  ring

theorem Ground.pair_bilinear {l : ℝ} {h f g : X → ℝ}
    (ground : Ground μ k l h) (hf : BM f) (hg : BM g) (centered : vac μ h f = 0) :
    (∫ q : X × X, pairVacuumWeight h q * replicaDifference f q * replicaDifference g q ∂(μ.prod μ)) =
      2 * (∫ x, h x ^ 2 ∂μ) * (∫ x, h x ^ 2 * (f x * g x) ∂μ) := by
  let H := fun x => h x ^ 2
  let B := fun x => H x * f x
  let C := fun x => H x * g x
  let A := fun x => H x * (f x * g x)
  have hH : BM H := ground.sq_bm
  have hB : BM B := hH.mul hf
  have hC : BM C := hH.mul hg
  have hA : BM A := hH.mul (hf.mul hg)
  have zero : (∫ x, B x ∂μ) = 0 := by
    change (∫ x, B x ∂μ) / (∫ x, H x ∂μ) = 0 at centered
    exact (div_eq_zero_iff.mp centered).resolve_right ground.sq_int_pos.ne'
  have e (q : X × X) :
      pairVacuumWeight h q * replicaDifference f q * replicaDifference g q =
        (A q.1 * H q.2 + H q.1 * A q.2) - (B q.1 * C q.2 + C q.1 * B q.2) := by
    change (h q.1 ^ 2 * h q.2 ^ 2) * (f q.1 - f q.2) * (g q.1 - g q.2) = _
    unfold A H B C
    ring
  simp_rw [e]
  rw [integral_sub (f := fun q : X × X => A q.1 * H q.2 + H q.1 * A q.2)
      (g := fun q : X × X => B q.1 * C q.2 + C q.1 * B q.2)
      ((hA.int.mul_prod hH.int).add (hH.int.mul_prod hA.int))
      ((hB.int.mul_prod hC.int).add (hC.int.mul_prod hB.int)),
    integral_add (hA.int.mul_prod hH.int) (hH.int.mul_prod hA.int),
    integral_add (hB.int.mul_prod hC.int) (hC.int.mul_prod hB.int),
    integral_prod_mul A H, integral_prod_mul H A, integral_prod_mul B C,
    integral_prod_mul C B, zero]
  change _ = 2 * (∫ x, H x ∂μ) * (∫ x, A x ∂μ)
  ring

/-- The physical transfer deficit on centered readouts is exactly
the deficit of the pair transfer, expressed in vacuum mass units. -/
theorem Ground.centered_pair_deficit (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (hf : BM f) (centered : vac μ h f = 0) :
    let m := μ.prod μ
    let F := replicaDifference f
    let W := pairVacuumWeight h
    let K := unmatchedPair μ k h
    let T := pairStep μ k h
    let Z := ∫ x, h x ^ 2 ∂μ
    (2 * Z ^ 2) * (vac μ h (fun x => f x ^ 2) -
      vac μ h (fun x => f x * ratio μ k h f x)) =
      (∫ p, W p * F p ^ 2 * (1 - T (fun _ => 1) p) ∂m) +
        (1 / 2) * ∫ q : (X × X) × (X × X), W q.1 * K q.1 q.2 *
          (F q.1 - F q.2) ^ 2 ∂(m.prod m) := by
  intro m F W K T Z
  have bmF : BM F := (Replica.bm_comp hf measurable_fst).sub (Replica.bm_comp hf measurable_snd)
  have d := ground.pair_dirichlet hk symm bmF
  change (∫ p, W p * F p ^ 2 ∂m) - (∫ p, W p * F p * T F p ∂m) =
    (∫ p, W p * F p ^ 2 * (1 - T (fun _ => 1) p) ∂m) +
      (1 / 2) * ∫ q : (X × X) × (X × X), W q.1 * K q.1 q.2 *
        (F q.1 - F q.2) ^ 2 ∂(m.prod m) at d
  rw [← d]
  have next (p : X × X) : T F p = replicaDifference (ratio μ k h f) p :=
    hk.pair_intertwining ground.weight hf p
  simp_rw [next]
  change _ = (∫ p : X × X, (h p.1 ^ 2 * h p.2 ^ 2) * replicaDifference f p ^ 2 ∂(μ.prod μ)) -
    (∫ p : X × X, pairVacuumWeight h p * replicaDifference f p *
      replicaDifference (ratio μ k h f) p ∂(μ.prod μ))
  rw [ground.pair_difference_sq hf centered, ground.pair_bilinear hf (hk.ratio_bm ground.weight hf) centered]
  unfold vac
  change (2 * Z ^ 2) * (_ / Z - _ / Z) = _
  field_simp [show Z ≠ 0 from ground.sq_int_pos.ne']; ring

omit [MeasurableSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
/-- Comparing the three edge marginals of a reversal path to actual
surviving edges controls the full signed squared readout. -/
theorem reversal_path_cover {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (F : X × X → ℝ) (odd : ∀ p, F p.swap = -F p)
    (p q r : Ω → X × X) {B L : ℝ}
    (hp : Integrable (fun x => F (p x) ^ 2) ρ)
    (h₁ : Integrable (fun x => (F (p x) - F (q x)) ^ 2) ρ)
    (h₂ : Integrable (fun x => (F (q x) - F (r x)) ^ 2) ρ)
    (h₃ : Integrable (fun x => (F (r x) - F (p x).swap) ^ 2) ρ)
    (load₁ : (∫ x, (F (p x) - F (q x)) ^ 2 ∂ρ) ≤ B * L)
    (load₂ : (∫ x, (F (q x) - F (r x)) ^ 2 ∂ρ) ≤ B * L)
    (load₃ : (∫ x, (F (r x) - F (p x).swap) ^ 2 ∂ρ) ≤ B * L) :
    (∫ x, F (p x) ^ 2 ∂ρ) ≤ (9 / 4) * B * L := by
  have point (x : Ω) : 4 * F (p x) ^ 2 ≤
      3 * (((F (p x) - F (q x)) ^ 2 + (F (q x) - F (r x)) ^ 2) +
        (F (r x) - F (p x).swap) ^ 2) := by
    rw [odd]
    nlinarith only [sq_nonneg (F (p x) - 2 * F (q x) + F (r x)),
      sq_nonneg (-F (p x) + F (q x) - 2 * F (r x)),
      sq_nonneg (-2 * F (p x) - F (q x) - F (r x))]
  have h := integral_mono (hp.const_mul 4) (((h₁.add h₂).add h₃).const_mul 3) point
  change (∫ x, 4 * F (p x) ^ 2 ∂ρ) ≤
    ∫ x, 3 * (((F (p x) - F (q x)) ^ 2 + (F (q x) - F (r x)) ^ 2) +
      (F (r x) - F (p x).swap) ^ 2) ∂ρ at h
  rw [integral_const_mul, integral_const_mul,
    integral_add (f := fun x => (F (p x) - F (q x)) ^ 2 + (F (q x) - F (r x)) ^ 2)
      (g := fun x => (F (r x) - F (p x).swap) ^ 2) (h₁.add h₂) h₃,
    integral_add (f := fun x => (F (p x) - F (q x)) ^ 2)
      (g := fun x => (F (q x) - F (r x)) ^ 2) h₁ h₂] at h
  linarith only [h, load₁, load₂, load₃]

end

end Foundations.Substitutions.WilsonTick.Doeblin
