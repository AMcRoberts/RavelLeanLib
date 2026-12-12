import Foundations.Substitutions.WilsonTick.Form

/-! Densities of the vacuum-normalized transfer relative to the vacuum law.

`kpow m` is the `(m+1)`-step kernel. With `W = ∫ h²` and `π = h² μ / W`, its density relative to
`π ⊗ π`, after removing `l^(m+1)`, is

`dens m x y = W · kpow m x y / (l^(m+1) h x h y)`,

so that `kpow m x y = l^(m+1) h x h y dens m x y / W` (`kpow_eq`). Then:

* `dens_succ`: `dens (m+1) (·, y) = P [dens m (·, y)]` (one step of the ground-state transform);
* `dens_iter`: `dens m (·, y) - 1 = Pᵐ [dens 0 (·, y) - 1]`;
* `dens_mean`: `E_π [dens 0 (·, y)] = 1`;
* `dens_close`: `|dens m x y - 1| ≤ (1 - δ)ᵐ · W / (l c₀ h y)`, where `c₀ ≤ h` everywhere. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
  {k : X → X → ℝ} {δ : ℝ}

variable (μ k) in
/-- `kpow m` is the `(m+1)`-step kernel. -/
def kpow : ℕ → X → X → ℝ
  | 0 => k
  | m + 1 => fun x y => ∫ z, k x z * kpow m z y ∂μ

lemma Bounds.kpow_col (hk : Bounds k δ) (y : X) (m : ℕ) :
    BM (fun z => kpow μ k m z y) ∧ ∀ z, 0 ≤ kpow μ k m z y ∧ kpow μ k m z y ≤ 1 := by
  induction m with
  | zero =>
    refine ⟨⟨hk.meas.measurable.comp (measurable_prodMk_right (y := y)), 1, fun z => ?_⟩, fun z =>
      ⟨le_trans hk.pos.le (hk.low z y), hk.high z y⟩⟩
    exact hk.abs_le_one z y
  | succ m ih =>
    obtain ⟨hb, hz⟩ := ih
    have h0 : ∀ w, 0 ≤ kpow μ k m w y := fun w => (hz w).1
    have hint : ∫ w, kpow μ k m w y ∂μ ≤ 1 := by
      have := integral_mono hb.int (integrable_const (μ := μ) (1 : ℝ)) fun w => (hz w).2
      simpa using this
    refine ⟨hk.op_bm (μ := μ) hb, fun z => ⟨?_, ?_⟩⟩
    · show 0 ≤ op μ k (fun w => kpow μ k m w y) z
      exact le_trans (mul_nonneg hk.pos.le (integral_nonneg h0)) (hk.op_lower hb h0 z)
    · show op μ k (fun w => kpow μ k m w y) z ≤ 1
      exact (hk.op_upper hb h0 z).trans hint

variable {l : ℝ} {h : X → ℝ}

variable (μ k l h) in
/-- Density of the `(m+1)`-step vacuum-normalized transfer relative to `π ⊗ π`. -/
def dens (m : ℕ) (x y : X) : ℝ :=
  (∫ z, h z ^ 2 ∂μ) * kpow μ k m x y / (l ^ (m + 1) * h x * h y)

lemma Ground.kpow_eq (hG : Ground μ k l h) (m : ℕ) (x y : X) :
    kpow μ k m x y = l ^ (m + 1) * h x * h y * dens μ k l h m x y / ∫ z, h z ^ 2 ∂μ := by
  have hx := (hG.weight.pos x).ne'
  have hy := (hG.weight.pos y).ne'
  have hl := hG.lam_pos.ne'
  have hW := (hG.sq_int_pos (μ := μ)).ne'
  unfold dens
  field_simp

lemma Ground.dens_succ (hG : Ground μ k l h) (m : ℕ) (x y : X) :
    dens μ k l h (m + 1) x y = ratio μ k h (fun z => dens μ k l h m z y) x := by
  have hx := (hG.weight.pos x).ne'
  have hy := (hG.weight.pos y).ne'
  have hl := hG.lam_pos.ne'
  set W := ∫ z, h z ^ 2 ∂μ with hWdef
  have e : op μ k (fun z => dens μ k l h m z y * h z) x =
      W / (l ^ (m + 1) * h y) * kpow μ k (m + 1) x y := by
    simp only [op, dens, kpow]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hz := (hG.weight.pos z).ne'
    field_simp
    rw [<- hWdef]; ring
  rw [ratio, e, hG.eigen x]
  unfold dens
  field_simp
  ring

lemma Ground.dens_bm (hk : Bounds k δ) (hG : Ground μ k l h) {c₀ : ℝ} (hc : 0 < c₀)
    (hlow : ∀ x, c₀ ≤ h x) (m : ℕ) (y : X) :
    BM (fun x => dens μ k l h m x y) ∧ ∀ x, 0 ≤ dens μ k l h m x y ∧
      dens μ k l h m x y ≤ (∫ z, h z ^ 2 ∂μ) / (l ^ (m + 1) * c₀ * h y) := by
  obtain ⟨hb, hz⟩ := hk.kpow_col (μ := μ) y m
  have hy := hG.weight.pos y
  have hl := hG.lam_pos
  have hW := hG.sq_int_pos (μ := μ)
  have hbd : ∀ x, 0 ≤ dens μ k l h m x y ∧
      dens μ k l h m x y ≤ (∫ z, h z ^ 2 ∂μ) / (l ^ (m + 1) * c₀ * h y) := fun x => by
    have hx := hG.weight.pos x
    unfold dens
    constructor
    · exact div_nonneg (mul_nonneg hW.le (hz x).1) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : kpow μ k m x y * (l ^ (m + 1) * c₀ * h y) ≤ 1 * (l ^ (m + 1) * h x * h y) := by
        apply mul_le_mul (hz x).2 _ (by positivity) zero_le_one
        have := hlow x
        have : 0 < l ^ (m + 1) * h y := by positivity
        nlinarith
      nlinarith
  refine ⟨⟨?_, (∫ z, h z ^ 2 ∂μ) / (l ^ (m + 1) * c₀ * h y), fun x => ?_⟩, hbd⟩
  · unfold dens
    exact ((hb.1.const_mul _).div ((hG.bm.1.const_mul _).mul_const _))
  · rw [abs_of_nonneg (hbd x).1]; exact (hbd x).2

lemma Ground.ratio_sub (hk : Bounds k δ) (hG : Ground μ k l h) {φ : X → ℝ} (hφ : BM φ) (c : ℝ)
    (x : X) : ratio μ k h (fun z => φ z - c) x = ratio μ k h φ x - c := by
  have hp := hk.op_pos (μ := μ) hG.weight x
  have i1 := ((hk.row_bm x).mul (hφ.mul hG.bm)).int (μ := μ)
  have i2 := ((hk.row_bm x).mul hG.bm).int (μ := μ)
  unfold ratio
  have : op μ k (fun z => (φ z - c) * h z) x = op μ k (fun z => φ z * h z) x - c * op μ k h x := by
    simp only [op]
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [this]
  field_simp

/-- `dens m (·, y) - 1 = Pᵐ [dens 0 (·, y) - 1]`. -/
theorem Ground.dens_iter (hk : Bounds k δ) (hG : Ground μ k l h) {c₀ : ℝ} (hc : 0 < c₀)
    (hlow : ∀ x, c₀ ≤ h x) (y : X) (m : ℕ) :
    (ratio μ k h)^[m] (fun z => dens μ k l h 0 z y - 1) = fun x => dens μ k l h m x y - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [hG.ratio_sub hk (hG.dens_bm hk hc hlow m y).1, hG.dens_succ]

/-- `E_π [dens 0 (·, y)] = 1` for a symmetric kernel. -/
theorem Ground.dens_mean (hG : Ground μ k l h) (hsym : ∀ x y, k x y = k y x) (y : X) :
    vac μ h (fun x => dens μ k l h 0 x y) = 1 := by
  have hy := (hG.weight.pos y).ne'
  have hl := hG.lam_pos.ne'
  have hW := (hG.sq_int_pos (μ := μ)).ne'
  unfold vac
  rw [div_eq_one_iff_eq hW]
  have e : ∫ x, h x ^ 2 * dens μ k l h 0 x y ∂μ =
      (∫ z, h z ^ 2 ∂μ) / (l * h y) * op μ k h y := by
    simp only [op, dens, kpow]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx := (hG.weight.pos x).ne'
    show h x ^ 2 * ((∫ z, h z ^ 2 ∂μ) * k x y / (l ^ (0 + 1) * h x * h y)) =
      (∫ z, h z ^ 2 ∂μ) / (l * h y) * (k y x * h x)
    rw [hsym x y]
    field_simp
    ring
  rw [e, hG.eigen y]
  field_simp

/-- Doeblin control of the vacuum-normalized `(m+1)`-step density, with its prefactor. -/
theorem Bounds.dens_close (hk : Bounds k δ) (hG : Ground μ k l h) (hsym : ∀ x y, k x y = k y x)
    {c₀ : ℝ} (hc : 0 < c₀) (hlow : ∀ x, c₀ ≤ h x) (m : ℕ) (x y : X) :
    |dens μ k l h m x y - 1| ≤ (1 - δ) ^ m * ((∫ z, h z ^ 2 ∂μ) / (l * c₀ * h y)) := by
  set D := (∫ z, h z ^ 2 ∂μ) / (l * c₀ * h y)
  obtain ⟨hb0, hr0⟩ := hG.dens_bm hk hc hlow 0 y
  have hφ : BM fun z => dens μ k l h 0 z y - 1 := hb0.sub (BM.const 1)
  have hlo : ∀ z, -1 ≤ dens μ k l h 0 z y - 1 := fun z => by linarith [(hr0 z).1]
  have hhi : ∀ z, dens μ k l h 0 z y - 1 ≤ -1 + D := fun z => by
    have := (hr0 z).2
    simp only [pow_one, zero_add] at this
    linarith
  obtain ⟨hB, c', hc'⟩ := hk.ground_iter hG m _ hφ (-1) D hlo hhi
  have hst : ∀ i, ∫ z, h z ^ 2 * (ratio μ k h)^[i] (fun z => dens μ k l h 0 z y - 1) z ∂μ =
      ∫ z, h z ^ 2 * (dens μ k l h 0 z y - 1) ∂μ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨hBi, -⟩ := hk.ground_iter hG i _ hφ (-1) D hlo hhi
      rw [Function.iterate_succ_apply', hG.stationary hk hsym hBi, ih]
  have hzero : vac μ h (fun z => dens μ k l h 0 z y - 1) = 0 := by
    have hm := hG.dens_mean hsym y
    unfold vac at hm ⊢
    have i1 := (hG.sq_bm.mul hb0).int (μ := μ)
    have i2 := hG.sq_bm.int (μ := μ)
    have hW := (hG.sq_int_pos (μ := μ)).ne'
    have : ∫ z, h z ^ 2 * (dens μ k l h 0 z y - 1) ∂μ =
        ∫ z, h z ^ 2 * dens μ k l h 0 z y ∂μ - ∫ z, h z ^ 2 ∂μ := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [this, sub_div, hm, div_self hW, sub_self]
  have hvm := vac_mem (μ := μ) hG hB (fun z => (hc' z).1) (fun z => (hc' z).2)
  have hE : vac μ h ((ratio μ k h)^[m] (fun z => dens μ k l h 0 z y - 1)) = 0 := by
    unfold vac at hzero ⊢; rw [hst m]; exact hzero
  rw [hE] at hvm
  have hx := hc' x
  rw [hG.dens_iter hk hc hlow y m] at hx
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hvm.1, hvm.2]

end

end Foundations.Substitutions.WilsonTick.Doeblin
