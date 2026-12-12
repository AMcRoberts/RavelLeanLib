import Foundations.Substitutions.WilsonTick.Perron

/-! Vacuum-normalized transfer operator and centered correlations.

With the top eigenfunction `h` (eigenvalue `l`) of a symmetric kernel `k` with values in `[δ,1]`:

* `transfer_iter`: the normalized transfer `T f = op f / l` acts on `φ h` as `h · Pʲ φ`, where
  `P = ratio h` is the ground-state transform. So `⟨A h, Tʲ (φ h)⟩ = ∫ h² A Pʲ φ`.
* `stationary`: the vacuum law `h² μ / ∫ h²` is invariant under `P`.
* `vacuum_cov`: centered correlations in the vacuum law decay like `(1 - δ)ʲ`.
* `top_invariant`: the top eigenfunction is invariant under every measure-preserving symmetry of
  the kernel (used for gauge invariance). -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
  {k : X → X → ℝ} {δ : ℝ}

/-- The top eigenfunction is invariant under a measure-preserving symmetry of the kernel. -/
theorem Bounds.top_invariant (hk : Bounds k δ) (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hkT : ∀ x y, k (T x) (T y) = k x y) (x : X) : top μ k (T x) = top μ k x := by
  have hpw : ∀ j x, pw μ k j (T x) = pw μ k j x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      show ∫ y, k (T x) y * pw μ k j y ∂μ = ∫ y, k x y * pw μ k j y ∂μ
      rw [← hT.integral_comp' (fun y => k (T x) y * pw μ k j y)]
      simp only [hkT, ih]
  simp only [top, hs, hpw]

lemma Bounds.ratio_bm (hk : Bounds k δ) {g : X → ℝ} (hg : Weight g) {φ : X → ℝ} (hφ : BM φ) :
    BM (ratio μ k g φ) := by
  obtain ⟨C, hC⟩ := hφ.2
  refine ⟨(hk.op_meas (hφ.1.mul hg.bm.1)).div (hk.op_meas hg.bm.1), C, fun x => ?_⟩
  have h := hk.ratio_stays (μ := μ) hg hφ (c := -C) (D := C + C)
    (fun y => by linarith [(abs_le.mp (hC y)).1]) (fun y => by linarith [(abs_le.mp (hC y)).2]) x
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- `op (φ h) = l h · P φ`. -/
lemma Ground.op_eq {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (φ : X → ℝ) (x : X) :
    op μ k (fun y => φ y * h y) x = l * h x * ratio μ k h φ x := by
  rw [ratio, hG.eigen x, mul_div_cancel₀ _ (mul_pos hG.lam_pos (hG.weight.pos x)).ne']

/-- The normalized transfer `T f = op f / l` acting on `φ h` is `h · Pʲ φ`. -/
theorem Ground.transfer_iter {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (j : ℕ) (φ : X → ℝ) :
    (fun f x => op μ k f x / l)^[j] (fun y => φ y * h y) =
      fun x => (ratio μ k h)^[j] φ x * h x := by
  induction j generalizing φ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : (fun x => op μ k (fun y => φ y * h y) x / l) = fun y => ratio μ k h φ y * h y := by
      funext x
      rw [hG.op_eq φ x]
      field_simp [hG.lam_pos.ne']
    rw [e, ih]

/-- Iterated ground-state transform: bounded, with values in an interval of length
`(1 - δ)ʲ D`. -/
theorem Bounds.ground_iter (hk : Bounds k δ) {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (j : ℕ) :
    ∀ φ : X → ℝ, BM φ → ∀ c D, (∀ y, c ≤ φ y) → (∀ y, φ y ≤ c + D) →
      BM ((ratio μ k h)^[j] φ) ∧
        ∃ c', ∀ x, c' ≤ (ratio μ k h)^[j] φ x ∧ (ratio μ k h)^[j] φ x ≤ c' + (1 - δ) ^ j * D := by
  induction j with
  | zero =>
    intro φ hφ c D hlo hhi
    exact ⟨hφ, c, fun x => ⟨hlo x, by simpa using hhi x⟩⟩
  | succ j ih =>
    intro φ hφ c D hlo hhi
    rw [Function.iterate_succ]
    have hb := hk.ratio_bm (μ := μ) hG.weight hφ
    have hlow : ∀ x, c ≤ ratio μ k h φ x := fun x => (hk.ratio_stays hG.weight hφ hlo hhi x).1
    obtain ⟨c', hc'⟩ := interval_of_pair hlow (hk.ratio_pair (μ := μ) hG.weight hφ hlo hhi)
    obtain ⟨hB, c'', hc''⟩ := ih _ hb c' _ (fun x => (hc' x).1) (fun x => (hc' x).2)
    refine ⟨hB, c'', fun x => ?_⟩
    have := hc'' x
    simp only [Function.comp_apply] at this ⊢
    constructor
    · exact this.1
    · calc _ ≤ c'' + (1 - δ) ^ j * ((1 - δ) * D) := this.2
        _ = c'' + (1 - δ) ^ (j + 1) * D := by ring

lemma bm_prod_int {F : X → X → ℝ} (hm : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ x y, |F x y| ≤ C) : Integrable (Function.uncurry F) (μ.prod μ) :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p.1 p.2)

/-- The vacuum law `h² μ` is invariant under the ground-state transform (symmetric kernel). -/
theorem Ground.stationary (hk : Bounds k δ) {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h)
    (hsym : ∀ x y, k x y = k y x) {φ : X → ℝ} (hφ : BM φ) :
    ∫ x, h x ^ 2 * ratio μ k h φ x ∂μ = ∫ x, h x ^ 2 * φ x ∂μ := by
  have hl := hG.lam_pos
  obtain ⟨Ch, hCh⟩ := hG.bm.2
  obtain ⟨Cφ, hCφ⟩ := hφ.2
  set F : X → X → ℝ := fun x y => h x * k x y * (φ y * h y)
  have e1 : ∀ x, h x ^ 2 * ratio μ k h φ x = (∫ y, F x y ∂μ) / l := by
    intro x
    have hx := (hG.weight.pos x).ne'
    have : ∫ y, F x y ∂μ = h x * op μ k (fun y => φ y * h y) x := by
      simp only [F, op]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [this, hG.op_eq φ x]
    field_simp
  have hFm : Measurable (Function.uncurry F) :=
    ((hG.bm.1.comp measurable_fst).mul hk.meas.measurable).mul
      ((hφ.1.comp measurable_snd).mul (hG.bm.1.comp measurable_snd))
  have hFb : ∀ x y, |F x y| ≤ Ch * 1 * (Cφ * Ch) := fun x y => by
    simp only [F, abs_mul]
    have hk1 : |k x y| ≤ 1 := abs_le.mpr ⟨by linarith [hk.low x y, hk.pos], hk.high x y⟩
    have h0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh x)
    have h1 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ y)
    gcongr
    · exact hCh x
    · exact hCφ y
    · exact hCh y
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (bm_prod_int hFm hFb)
  have e2 : ∀ y, ∫ x, F x y ∂μ = l * h y * (φ y * h y) := by
    intro y
    have : ∫ x, F x y ∂μ = op μ k h y * (φ y * h y) := by
      simp only [F, op]
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        show h x * k x y * (φ y * h y) = k y x * h x * (φ y * h y)
        rw [hsym x y]; ring)
    rw [this, hG.eigen y]
  simp_rw [e1]
  rw [integral_div, hswap]
  simp_rw [e2]
  rw [← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun y => by field_simp)

/-- Vacuum expectation: `E f = ∫ h² f / ∫ h²`. -/
def vac (μ : Measure X) (h f : X → ℝ) : ℝ := (∫ x, h x ^ 2 * f x ∂μ) / ∫ x, h x ^ 2 ∂μ

lemma Ground.sq_bm {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) : BM fun x => h x ^ 2 := by
  have := hG.bm.mul hG.bm
  simpa [sq] using this

lemma Ground.sq_int_pos {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) : 0 < ∫ x, h x ^ 2 ∂μ :=
  (show Weight fun x => h x ^ 2 from ⟨hG.sq_bm, fun x => pow_pos (hG.weight.pos x) 2⟩).int_pos

lemma vac_mem {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) {f : X → ℝ} (hf : BM f) {c D : ℝ}
    (hlo : ∀ x, c ≤ f x) (hhi : ∀ x, f x ≤ c + D) : c ≤ vac μ h f ∧ vac μ h f ≤ c + D := by
  have hp := hG.sq_int_pos (μ := μ)
  have hsq : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  have i1 := (hG.sq_bm.mul hf).int (μ := μ)
  have i2 := hG.sq_bm.int (μ := μ)
  unfold vac
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · rw [mul_comm, ← integral_mul_const]
    exact integral_mono (i2.mul_const c) i1 fun x => by
      simp only; nlinarith [hsq x, hlo x]
  · rw [mul_comm, ← integral_mul_const]
    exact integral_mono i1 (i2.mul_const (c + D)) fun x => by
      simp only; nlinarith [hsq x, hhi x]

/-- Centered vacuum correlation bound: for bounded `A` and `φ` with values in an interval of
length `D`, `|E[A · Pʲ φ] - E[A] E[φ]| ≤ E|A| · (1 - δ)ʲ D`. -/
theorem Bounds.vacuum_cov (hk : Bounds k δ) {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h)
    (hsym : ∀ x y, k x y = k y x) {A φ : X → ℝ} (hA : BM A) (hφ : BM φ) {c D : ℝ}
    (hlo : ∀ y, c ≤ φ y) (hhi : ∀ y, φ y ≤ c + D) (j : ℕ) :
    |vac μ h (fun x => A x * (ratio μ k h)^[j] φ x) - vac μ h A * vac μ h φ| ≤
      vac μ h (fun x => |A x|) * ((1 - δ) ^ j * D) := by
  obtain ⟨hB, c', hc'⟩ := hk.ground_iter hG j φ hφ c D hlo hhi
  set ψ := (ratio μ k h)^[j] φ
  -- stationarity along the iterates
  have hst : ∀ i, ∫ x, h x ^ 2 * (ratio μ k h)^[i] φ x ∂μ = ∫ x, h x ^ 2 * φ x ∂μ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨hBi, -⟩ := hk.ground_iter hG i φ hφ c D hlo hhi
      rw [Function.iterate_succ_apply', hG.stationary hk hsym hBi, ih]
  have hE : vac μ h ψ = vac μ h φ := by unfold vac; rw [hst j]
  have hm := vac_mem (μ := μ) hG hB (fun x => (hc' x).1) (fun x => (hc' x).2)
  rw [hE] at hm
  have hdev : ∀ x, |ψ x - vac μ h φ| ≤ (1 - δ) ^ j * D := fun x => by
    rw [abs_le]; constructor <;> linarith [(hc' x).1, (hc' x).2, hm.1, hm.2]
  have hp := hG.sq_int_pos (μ := μ)
  have i1 := (hG.sq_bm.mul (hA.mul hB)).int (μ := μ)
  have i2 := (hG.sq_bm.mul hA).int (μ := μ)
  have hAabs : BM fun x => |A x| :=
    ⟨hA.1.abs, by obtain ⟨C, hC⟩ := hA.2; exact ⟨C, fun x => by rw [abs_abs]; exact hC x⟩⟩
  have i3 := (hG.sq_bm.mul hAabs).int (μ := μ)
  have key : vac μ h (fun x => A x * ψ x) - vac μ h A * vac μ h φ =
      (∫ x, h x ^ 2 * (A x * (ψ x - vac μ h φ)) ∂μ) / ∫ x, h x ^ 2 ∂μ := by
    unfold vac
    rw [eq_div_iff hp.ne']
    have : (fun x => h x ^ 2 * (A x * (ψ x - (∫ y, h y ^ 2 * φ y ∂μ) / ∫ y, h y ^ 2 ∂μ))) =
        fun x => h x ^ 2 * (A x * ψ x) -
          (∫ y, h y ^ 2 * φ y ∂μ) / (∫ y, h y ^ 2 ∂μ) * (h x ^ 2 * A x) := by
      funext x; ring
    rw [this, integral_sub i1 (i2.const_mul _), integral_const_mul]
    field_simp
  rw [key, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  unfold vac
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp.ne']
  calc |∫ x, h x ^ 2 * (A x * (ψ x - vac μ h φ)) ∂μ|
      ≤ ∫ x, |h x ^ 2 * (A x * (ψ x - vac μ h φ))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, h x ^ 2 * |A x| * ((1 - δ) ^ j * D) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (i3.mul_const _) (Eventually.of_forall fun x => ?_)
        show |h x ^ 2 * (A x * (ψ x - vac μ h φ))| ≤ h x ^ 2 * |A x| * ((1 - δ) ^ j * D)
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h x))]
        have := hdev x
        have h0 : 0 ≤ h x ^ 2 * |A x| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
        calc h x ^ 2 * (|A x| * |ψ x - vac μ h φ|) = h x ^ 2 * |A x| * |ψ x - vac μ h φ| := by ring
          _ ≤ h x ^ 2 * |A x| * ((1 - δ) ^ j * D) := mul_le_mul_of_nonneg_left this h0
    _ = (∫ x, h x ^ 2 * |A x| ∂μ) * ((1 - δ) ^ j * D) := integral_mul_const _ _

end

end Foundations.Substitutions.WilsonTick.Doeblin
