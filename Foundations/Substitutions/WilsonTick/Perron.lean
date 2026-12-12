import Foundations.Substitutions.WilsonTick.Doeblin

/-! Top eigenfunction and ground-state transform for a kernel with values in `[δ, 1]`.

`op k f x = ∫ k x y * f y`. The normalized powers `Hʲ1 / ∫ Hʲ1` converge, at rate `(1-δ)ʲ`, to a
function `h` with `δ ≤ h ≤ 1/δ`, `∫ h = 1` and `op h = λ h` (`perron`). The ground-state transform
`P(x,dy) = k x y h y / (λ h x) μ(dy)` is bounded below by `δ h μ` (`ground_minor`). Every bounded real
eigenfunction is either a multiple of `h` or has eigenvalue of size at most `(1-δ) λ`
(`eigen_gap`); in particular the top eigenvalue is simple (`ground_unique`).

The only tool is the weighted Doeblin step `ratio_pair`: dividing by a positive weight `g`, the
map `φ ↦ op (φ g) / op g` shrinks the spread of the values of `φ` by the factor `1 - δ`. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
  {k : X → X → ℝ} {δ : ℝ}

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BM (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ y, |f y| ≤ C

lemma BM.int {f : X → ℝ} (hf : BM f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC y)

lemma BM.mul {f g : X → ℝ} (hf : BM f) (hg : BM g) : BM (fun y => f y * g y) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  refine ⟨hm.mul hm', C * C', fun y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC y) (hC' y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))

lemma BM.const (c : ℝ) : BM (fun _ : X => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma BM.sub {f g : X → ℝ} (hf : BM f) (hg : BM g) : BM (fun y => f y - g y) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  exact ⟨hm.sub hm', C + C', fun y => (abs_sub _ _).trans (add_le_add (hC y) (hC' y))⟩

lemma Bounds.row_bm (hk : Bounds k δ) (x : X) : BM (k x) :=
  ⟨(hk.row_meas x).measurable, 1, fun y => abs_le.mpr ⟨by linarith [hk.low x y, hk.pos], hk.high x y⟩⟩

lemma Bounds.le_one (hk : Bounds k δ) : δ ≤ 1 :=
  (hk.low (Classical.arbitrary X) (Classical.arbitrary X)).trans (hk.high _ _)

/-! ### The kernel operator -/

/-- Unnormalized kernel operator. -/
def op (μ : Measure X) (k : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := ∫ y, k x y * f y ∂μ

lemma Bounds.op_meas (hk : Bounds k δ) {f : X → ℝ} (hf : Measurable f) : Measurable (op μ k f) := by
  have hn : StronglyMeasurable fun x => ∫ y, k x y * f y ∂μ :=
    (hk.meas.mul (hf.comp measurable_snd).stronglyMeasurable).integral_prod_right'
  exact hn.measurable

lemma Bounds.op_lower (hk : Bounds k δ) {f : X → ℝ} (hf : BM f) (h0 : ∀ y, 0 ≤ f y) (x : X) :
    δ * ∫ y, f y ∂μ ≤ op μ k f x := by
  rw [← integral_const_mul]
  exact integral_mono (hf.int.const_mul δ) ((hk.row_bm x).mul hf).int
    fun y => mul_le_mul_of_nonneg_right (hk.low x y) (h0 y)

lemma Bounds.op_upper (hk : Bounds k δ) {f : X → ℝ} (hf : BM f) (h0 : ∀ y, 0 ≤ f y) (x : X) :
    op μ k f x ≤ ∫ y, f y ∂μ := by
  refine integral_mono ((hk.row_bm x).mul hf).int hf.int fun y => ?_
  calc k x y * f y ≤ 1 * f y := mul_le_mul_of_nonneg_right (hk.high x y) (h0 y)
    _ = f y := one_mul _

/-- A positive bounded measurable weight. -/
structure Weight (g : X → ℝ) : Prop where
  bm : BM g
  pos : ∀ y, 0 < g y

lemma Weight.int_pos {g : X → ℝ} (hg : Weight g) : 0 < ∫ y, g y ∂μ := by
  have hnn : 0 ≤ᵐ[μ] g := Eventually.of_forall fun y => (hg.pos y).le
  rw [integral_pos_iff_support_of_nonneg_ae hnn hg.bm.int]
  have : Function.support g = Set.univ := Set.eq_univ_of_forall fun y => (hg.pos y).ne'
  simp [this]

lemma Bounds.op_pos (hk : Bounds k δ) {g : X → ℝ} (hg : Weight g) (x : X) : 0 < op μ k g x :=
  lt_of_lt_of_le (mul_pos hk.pos hg.int_pos) (hk.op_lower hg.bm (fun y => (hg.pos y).le) x)

/-! ### Weighted Doeblin step -/

/-- `ratio g φ = op (φ g) / op g`. With `g = h` the top eigenfunction, this is the
ground-state transform. -/
def ratio (μ : Measure X) (k : X → X → ℝ) (g φ : X → ℝ) (x : X) : ℝ :=
  op μ k (fun y => φ y * g y) x / op μ k g x

lemma Bounds.ratio_split (hk : Bounds k δ) {g : X → ℝ} (hg : Weight g) {φ : X → ℝ} (hφ : BM φ)
    (c : ℝ) (x : X) :
    ratio μ k g φ x = c + δ / (∫ z, g z ∂μ) * (∫ y, (φ y - c) * g y ∂μ) +
      ∫ y, (k x y / op μ k g x - δ / ∫ z, g z ∂μ) * ((φ y - c) * g y) ∂μ := by
  set G := ∫ z, g z ∂μ
  set H := op μ k g x with hH
  have hH0 : H ≠ 0 := (hk.op_pos hg x).ne'
  have hG0 : G ≠ 0 := hg.int_pos.ne'
  have bψ : BM fun y => (φ y - c) * g y := (hφ.sub (BM.const c)).mul hg.bm
  have i1 : Integrable (fun y => k x y * ((φ y - c) * g y)) μ := ((hk.row_bm x).mul bψ).int
  have e1 : ∫ y, (k x y / H - δ / G) * ((φ y - c) * g y) ∂μ =
      (∫ y, k x y * ((φ y - c) * g y) ∂μ) / H - δ / G * ∫ y, (φ y - c) * g y ∂μ := by
    have : (fun y => (k x y / H - δ / G) * ((φ y - c) * g y)) =
        fun y => k x y * ((φ y - c) * g y) / H - δ / G * ((φ y - c) * g y) := by
      funext y; ring
    rw [this, integral_sub (i1.div_const H) (bψ.int.const_mul _), integral_div, integral_const_mul]
  have e2 : op μ k (fun y => φ y * g y) x = (∫ y, k x y * ((φ y - c) * g y) ∂μ) + c * H := by
    have : (fun y => k x y * (φ y * g y)) = fun y => k x y * ((φ y - c) * g y) + c * (k x y * g y) := by
      funext y; ring
    rw [op, this, integral_add i1 (((hk.row_bm x).mul hg.bm).int.const_mul c), integral_const_mul]
    rfl
  rw [e1, ratio, e2, ← hH]
  field_simp
  ring

lemma Bounds.ratio_excess (hk : Bounds k δ) {g : X → ℝ} (hg : Weight g) {ψ : X → ℝ} (hψ : BM ψ)
    {D : ℝ} (h0 : ∀ y, 0 ≤ ψ y) (hD : ∀ y, ψ y ≤ D) (x : X) :
    0 ≤ ∫ y, (k x y / op μ k g x - δ / ∫ z, g z ∂μ) * (ψ y * g y) ∂μ ∧
      ∫ y, (k x y / op μ k g x - δ / ∫ z, g z ∂μ) * (ψ y * g y) ∂μ ≤ (1 - δ) * D := by
  set G := ∫ z, g z ∂μ
  set H := op μ k g x with hH
  have hHp : 0 < H := hk.op_pos hg x
  have hGp : 0 < G := hg.int_pos
  have hHG : H ≤ G := hk.op_upper hg.bm (fun y => (hg.pos y).le) x
  have he (y : X) : 0 ≤ k x y / H - δ / G := by
    rw [sub_nonneg]
    calc δ / G ≤ δ / H := div_le_div_of_nonneg_left hk.pos.le hHp hHG
      _ ≤ k x y / H := div_le_div_of_nonneg_right (hk.low x y) hHp.le
  have bE : BM fun y => k x y / H - δ / G := by
    have := (hk.row_bm x).mul (BM.const H⁻¹)
    refine ((this.sub (BM.const (δ / G)))).1 |> fun hm => ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using hm
    · obtain ⟨C, hC⟩ := (this.sub (BM.const (δ / G))).2
      exact ⟨C, fun y => by simpa [div_eq_mul_inv] using hC y⟩
  have bψg : BM fun y => ψ y * g y := hψ.mul hg.bm
  refine ⟨integral_nonneg fun y => mul_nonneg (he y) (mul_nonneg (h0 y) (hg.pos y).le), ?_⟩
  have hup : ∫ y, (k x y / H - δ / G) * (ψ y * g y) ∂μ ≤ ∫ y, (k x y / H - δ / G) * (D * g y) ∂μ :=
    integral_mono (bE.mul bψg).int (bE.mul ((BM.const D).mul hg.bm)).int fun y =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD y) (hg.pos y).le) (he y)
  have hval : ∫ y, (k x y / H - δ / G) * (D * g y) ∂μ = (1 - δ) * D := by
    have : (fun y => (k x y / H - δ / G) * (D * g y)) =
        fun y => D / H * (k x y * g y) - D * δ / G * g y := by funext y; ring
    rw [this, integral_sub (((hk.row_bm x).mul hg.bm).int.const_mul _) (hg.bm.int.const_mul _),
      integral_const_mul, integral_const_mul]
    change D / H * H - D * δ / G * G = _
    field_simp
  linarith

/-- Weighted Doeblin step: `ratio g φ` at two points differs by at most `(1 - δ) D`. -/
theorem Bounds.ratio_pair (hk : Bounds k δ) {g : X → ℝ} (hg : Weight g) {φ : X → ℝ} (hφ : BM φ)
    {c D : ℝ} (hlo : ∀ y, c ≤ φ y) (hhi : ∀ y, φ y ≤ c + D) (x x' : X) :
    ratio μ k g φ x - ratio μ k g φ x' ≤ (1 - δ) * D := by
  have bψ : BM fun y => φ y - c := hφ.sub (BM.const c)
  have h0 : ∀ y, 0 ≤ φ y - c := fun y => by linarith [hlo y]
  have hD : ∀ y, φ y - c ≤ D := fun y => by linarith [hhi y]
  rw [hk.ratio_split hg hφ c x, hk.ratio_split hg hφ c x']
  linarith [(hk.ratio_excess (μ := μ) hg bψ h0 hD x).2, (hk.ratio_excess (μ := μ) hg bψ h0 hD x').1]

theorem Bounds.ratio_stays (hk : Bounds k δ) {g : X → ℝ} (hg : Weight g) {φ : X → ℝ} (hφ : BM φ)
    {c D : ℝ} (hlo : ∀ y, c ≤ φ y) (hhi : ∀ y, φ y ≤ c + D) (x : X) :
    c ≤ ratio μ k g φ x ∧ ratio μ k g φ x ≤ c + D := by
  have bψ : BM fun y => φ y - c := hφ.sub (BM.const c)
  have h0 : ∀ y, 0 ≤ φ y - c := fun y => by linarith [hlo y]
  have hD : ∀ y, φ y - c ≤ D := fun y => by linarith [hhi y]
  have e := hk.ratio_excess (μ := μ) hg bψ h0 hD x
  have hGp : 0 < ∫ z, g z ∂μ := hg.int_pos
  have i0 : 0 ≤ ∫ y, (φ y - c) * g y ∂μ :=
    integral_nonneg fun y => mul_nonneg (h0 y) (hg.pos y).le
  have iD : ∫ y, (φ y - c) * g y ∂μ ≤ D * ∫ z, g z ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (bψ.mul hg.bm).int (hg.bm.int.const_mul D)
      fun y => mul_le_mul_of_nonneg_right (hD y) (hg.pos y).le
  have hq0 : 0 ≤ δ / (∫ z, g z ∂μ) * (∫ y, (φ y - c) * g y ∂μ) :=
    mul_nonneg (div_nonneg hk.pos.le hGp.le) i0
  have hqD : δ / (∫ z, g z ∂μ) * (∫ y, (φ y - c) * g y ∂μ) ≤ δ * D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hGp]
    nlinarith [hk.pos]
  rw [hk.ratio_split hg hφ c x]
  constructor <;> linarith [e.1, e.2]

/-- Pairwise spread bound plus a lower bound give an interval. -/
lemma interval_of_pair {F : X → ℝ} {c0 E : ℝ} (hlow : ∀ x, c0 ≤ F x)
    (hp : ∀ x x', F x - F x' ≤ E) : ∃ c, ∀ x, c ≤ F x ∧ F x ≤ c + E := by
  have hb : BddBelow (Set.range F) := ⟨c0, by rintro _ ⟨y, rfl⟩; exact hlow y⟩
  refine ⟨⨅ z, F z, fun x => ⟨ciInf_le hb x, ?_⟩⟩
  have : F x - E ≤ ⨅ z, F z := le_ciInf fun z => by linarith [hp x z]
  linarith

/-! ### Power iteration -/

section Perron

variable (μ k)

/-- `pw j = Hʲ 1`. -/
def pw : ℕ → X → ℝ
  | 0 => fun _ => 1
  | j + 1 => op μ k (pw j)

def mass (j : ℕ) : ℝ := ∫ y, pw μ k j y ∂μ

/-- Successive pointwise ratio `Hʲ⁺¹1 / Hʲ1`. -/
def rr (j : ℕ) (x : X) : ℝ := pw μ k (j + 1) x / pw μ k j x

/-- Successive mass ratio. -/
def rho (j : ℕ) : ℝ := mass μ k (j + 1) / mass μ k j

/-- Normalized powers. -/
def hs (j : ℕ) (x : X) : ℝ := pw μ k j x / mass μ k j

variable {μ k}

lemma Bounds.pw_props (hk : Bounds k δ) (j : ℕ) :
    Measurable (pw μ k j) ∧ (∀ x, 0 < pw μ k j x) ∧ (∀ x, pw μ k j x ≤ 1) := by
  induction j with
  | zero => exact ⟨measurable_const, fun _ => one_pos, fun _ => le_rfl⟩
  | succ j ih =>
    obtain ⟨hm, hp, h1⟩ := ih
    have hw : Weight (pw μ k j) :=
      ⟨⟨hm, 1, fun y => by rw [abs_of_pos (hp y)]; exact h1 y⟩, hp⟩
    refine ⟨hk.op_meas hm, fun x => hk.op_pos hw x, fun x => ?_⟩
    have hint : ∫ y, pw μ k j y ∂μ ≤ 1 := by
      have := integral_mono hw.bm.int (integrable_const (μ := μ) (1 : ℝ)) h1
      simpa using this
    exact (hk.op_upper hw.bm (fun y => (hp y).le) x).trans hint

lemma Bounds.pw_weight (hk : Bounds k δ) (j : ℕ) : Weight (pw μ k j) :=
  let ⟨hm, hp, h1⟩ := hk.pw_props (μ := μ) j
  ⟨⟨hm, 1, fun y => by rw [abs_of_pos (hp y)]; exact h1 y⟩, hp⟩

lemma Bounds.pw_mass_pos (hk : Bounds k δ) (j : ℕ) : 0 < mass μ k j := (hk.pw_weight j).int_pos

lemma Bounds.pw_succ_low (hk : Bounds k δ) (j : ℕ) (x : X) : δ * mass μ k j ≤ pw μ k (j + 1) x :=
  hk.op_lower (hk.pw_weight j).bm (fun y => ((hk.pw_weight j).pos y).le) x

lemma Bounds.pw_succ_high (hk : Bounds k δ) (j : ℕ) (x : X) : pw μ k (j + 1) x ≤ mass μ k j :=
  hk.op_upper (hk.pw_weight j).bm (fun y => ((hk.pw_weight j).pos y).le) x

lemma Bounds.mass_succ_le (hk : Bounds k δ) (i : ℕ) : mass μ k (i + 1) ≤ mass μ k i := by
  have := integral_mono (hk.pw_weight (μ := μ) (i + 1)).bm.int
    (integrable_const (μ := μ) (mass μ k i)) (hk.pw_succ_high i)
  simpa [mass] using this

lemma Bounds.mass_succ_ge (hk : Bounds k δ) (i : ℕ) : δ * mass μ k i ≤ mass μ k (i + 1) := by
  have := integral_mono (integrable_const (μ := μ) (δ * mass μ k i))
    (hk.pw_weight (μ := μ) (i + 1)).bm.int (hk.pw_succ_low i)
  simpa [mass] using this

lemma Bounds.rr_bm (hk : Bounds k δ) (j : ℕ) : BM (rr μ k j) := by
  refine ⟨(hk.pw_props (j + 1)).1.div (hk.pw_props j).1, 1 / δ, fun x => ?_⟩
  have hpj := (hk.pw_weight (μ := μ) j).pos x
  have hpos := (hk.pw_weight (μ := μ) (j + 1)).pos x
  rw [rr, abs_of_pos (div_pos hpos hpj), div_le_div_iff₀ hpj hk.pos]
  cases j with
  | zero =>
    have h1 := (hk.pw_props (μ := μ) 1).2.2 x
    have h0 : pw μ k 0 x = 1 := rfl
    rw [h0]
    nlinarith [hk.le_one, hk.pos]
  | succ i =>
    have a1 := mul_le_mul_of_nonneg_right (hk.pw_succ_high (μ := μ) (i + 1) x) hk.pos.le
    have a2 := mul_le_mul_of_nonneg_right (hk.mass_succ_le (μ := μ) i) hk.pos.le
    have a3 := hk.pw_succ_low (μ := μ) i x
    nlinarith

lemma Bounds.rr_succ (hk : Bounds k δ) (j : ℕ) (x : X) :
    rr μ k (j + 1) x = ratio μ k (pw μ k j) (rr μ k j) x := by
  have : (fun y => rr μ k j y * pw μ k j y) = pw μ k (j + 1) := by
    funext y; rw [rr, div_mul_cancel₀ _ ((hk.pw_weight j).pos y).ne']
  rw [ratio, this]; rfl

lemma Bounds.rr_base (hk : Bounds k δ) (x : X) : δ ≤ rr μ k 0 x ∧ rr μ k 0 x ≤ δ + (1 - δ) := by
  have h1 := hk.pw_succ_low (μ := μ) 0 x
  have h2 := hk.pw_succ_high (μ := μ) 0 x
  have hm : mass μ k 0 = 1 := by simp [mass, pw]
  simp only [rr, hm, mul_one] at h1 h2 ⊢
  simp only [pw, div_one] at h1 h2 ⊢
  constructor <;> linarith

lemma Bounds.rr_stays (hk : Bounds k δ) {c D : ℝ} (j : ℕ)
    (h : ∀ x, c ≤ rr μ k j x ∧ rr μ k j x ≤ c + D) :
    ∀ l, j ≤ l → ∀ x, c ≤ rr μ k l x ∧ rr μ k l x ≤ c + D := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    intro x
    rw [hk.rr_succ l x]
    exact hk.ratio_stays (hk.pw_weight l) (hk.rr_bm l) (fun y => (ih y).1) (fun y => (ih y).2) x

lemma Bounds.rr_osc (hk : Bounds k δ) (j : ℕ) :
    ∃ c, ∀ x, c ≤ rr μ k j x ∧ rr μ k j x ≤ c + (1 - δ) ^ j := by
  induction j with
  | zero =>
    refine ⟨δ, fun x => ⟨(hk.rr_base x).1, ?_⟩⟩
    have := (hk.rr_base (μ := μ) x).2
    simp only [pow_zero]; linarith [hk.pos]
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    have hlow : ∀ x, c ≤ rr μ k (j + 1) x := fun x => (hk.rr_stays j hc (j + 1) (by omega) x).1
    refine interval_of_pair hlow fun x x' => ?_
    rw [hk.rr_succ j x, hk.rr_succ j x', pow_succ, mul_comm]
    exact hk.ratio_pair (hk.pw_weight j) (hk.rr_bm j) (fun y => (hc y).1) (fun y => (hc y).2) x x'

lemma Bounds.mass_succ (hk : Bounds k δ) (j : ℕ) :
    mass μ k (j + 1) = ∫ y, rr μ k j y * pw μ k j y ∂μ := by
  unfold mass
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rr]
  rw [div_mul_cancel₀ _ ((hk.pw_weight j).pos y).ne']

lemma Bounds.rho_mem (hk : Bounds k δ) {c D : ℝ} (j : ℕ)
    (h : ∀ x, c ≤ rr μ k j x ∧ rr μ k j x ≤ c + D) : c ≤ rho μ k j ∧ rho μ k j ≤ c + D := by
  have hw := hk.pw_weight (μ := μ) j
  have hm := hk.pw_mass_pos (μ := μ) j
  have hbm := (hk.rr_bm (μ := μ) j).mul hw.bm
  rw [rho, hk.mass_succ, le_div_iff₀ hm, div_le_iff₀ hm]
  constructor
  · rw [mass, ← integral_const_mul]
    exact integral_mono (hw.bm.int.const_mul c) hbm.int
      fun y => mul_le_mul_of_nonneg_right (h y).1 (hw.pos y).le
  · rw [mass, ← integral_const_mul]
    exact integral_mono hbm.int (hw.bm.int.const_mul (c + D))
      fun y => mul_le_mul_of_nonneg_right (h y).2 (hw.pos y).le

/-- For `l ≥ j`, the ratios at stage `l` stay in the stage-`j` interval. -/
lemma Bounds.stage (hk : Bounds k δ) (j : ℕ) : ∃ c, ∀ l, j ≤ l →
    (∀ x, c ≤ rr μ k l x ∧ rr μ k l x ≤ c + (1 - δ) ^ j) ∧
      (c ≤ rho μ k l ∧ rho μ k l ≤ c + (1 - δ) ^ j) := by
  obtain ⟨c, hc⟩ := hk.rr_osc (μ := μ) j
  exact ⟨c, fun l hl => ⟨hk.rr_stays j hc l hl, hk.rho_mem l (hk.rr_stays j hc l hl)⟩⟩

lemma Bounds.rho_unit (hk : Bounds k δ) (l : ℕ) : δ ≤ rho μ k l ∧ rho μ k l ≤ 1 := by
  have h := hk.rho_mem (μ := μ) l (hk.rr_stays 0 (hk.rr_base) l (Nat.zero_le l))
  constructor <;> linarith [h.1, h.2]

lemma Bounds.rho_cauchy (hk : Bounds k δ) : CauchySeq (rho μ k) := by
  refine cauchySeq_of_le_geometric (1 - δ) 1 (by linarith [hk.pos]) fun j => ?_
  obtain ⟨c, hc⟩ := hk.stage (μ := μ) j
  have a := (hc j le_rfl).2
  have b := (hc (j + 1) (by omega)).2
  rw [Real.dist_eq, abs_le, one_mul]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The top eigenvalue. -/
def lam (μ : Measure X) (k : X → X → ℝ) : ℝ := limUnder atTop (rho μ k)

lemma Bounds.rho_tendsto (hk : Bounds k δ) : Tendsto (rho μ k) atTop (𝓝 (lam μ k)) :=
  hk.rho_cauchy.tendsto_limUnder

lemma Bounds.lam_mem (hk : Bounds k δ) (j : ℕ) : ∃ c,
    (∀ x, c ≤ rr μ k j x ∧ rr μ k j x ≤ c + (1 - δ) ^ j) ∧
      (c ≤ rho μ k j ∧ rho μ k j ≤ c + (1 - δ) ^ j) ∧
      (c ≤ lam μ k ∧ lam μ k ≤ c + (1 - δ) ^ j) := by
  obtain ⟨c, hc⟩ := hk.stage (μ := μ) j
  refine ⟨c, (hc j le_rfl).1, (hc j le_rfl).2, ?_, ?_⟩
  · exact ge_of_tendsto hk.rho_tendsto (eventually_atTop.mpr ⟨j, fun l hl => (hc l hl).2.1⟩)
  · exact le_of_tendsto hk.rho_tendsto (eventually_atTop.mpr ⟨j, fun l hl => (hc l hl).2.2⟩)

lemma Bounds.lam_unit (hk : Bounds k δ) : δ ≤ lam μ k ∧ lam μ k ≤ 1 :=
  ⟨ge_of_tendsto hk.rho_tendsto (Eventually.of_forall fun l => (hk.rho_unit l).1),
    le_of_tendsto hk.rho_tendsto (Eventually.of_forall fun l => (hk.rho_unit l).2)⟩

lemma Bounds.hs_mem (hk : Bounds k δ) (j : ℕ) (x : X) : δ ≤ hs μ k j x ∧ hs μ k j x ≤ 1 / δ := by
  cases j with
  | zero =>
    have hm : mass μ k 0 = 1 := by simp [mass, pw]
    simp only [hs, hm, pw, div_one]
    exact ⟨hk.le_one, by rw [le_div_iff₀ hk.pos]; linarith [hk.le_one]⟩
  | succ i =>
    have a1 := hk.pw_succ_high (μ := μ) i x
    have a2 := hk.pw_succ_low (μ := μ) i x
    have hmi := hk.pw_mass_pos (μ := μ) i
    have b1 : mass μ k (i + 1) ≤ mass μ k i := by
      have := integral_mono (hk.pw_weight (μ := μ) (i + 1)).bm.int
        (integrable_const (μ := μ) (mass μ k i)) (hk.pw_succ_high i)
      simpa [mass] using this
    have b2 : δ * mass μ k i ≤ mass μ k (i + 1) := by
      have := integral_mono (integrable_const (μ := μ) (δ * mass μ k i))
        (hk.pw_weight (μ := μ) (i + 1)).bm.int (hk.pw_succ_low i)
      simpa [mass] using this
    have hm1 := hk.pw_mass_pos (μ := μ) (i + 1)
    simp only [hs]
    constructor
    · rw [le_div_iff₀ hm1]; nlinarith [hk.pos]
    · rw [div_le_div_iff₀ hm1 hk.pos]; nlinarith [hk.pos]

lemma Bounds.hs_succ (hk : Bounds k δ) (j : ℕ) (x : X) :
    hs μ k (j + 1) x = hs μ k j x * rr μ k j x / rho μ k j := by
  have h1 := (hk.pw_weight (μ := μ) j).pos x
  have h2 := hk.pw_mass_pos (μ := μ) j
  have h3 := hk.pw_mass_pos (μ := μ) (j + 1)
  simp only [hs, rr, rho]
  field_simp

lemma Bounds.hs_step (hk : Bounds k δ) (x : X) (j : ℕ) :
    dist (hs μ k j x) (hs μ k (j + 1) x) ≤ (1 / δ ^ 2) * (1 - δ) ^ j := by
  obtain ⟨c, hr, hρ, -⟩ := hk.lam_mem (μ := μ) j
  have hd : |rr μ k j x - rho μ k j| ≤ (1 - δ) ^ j := by
    rw [abs_le]; constructor <;> linarith [(hr x).1, (hr x).2, hρ.1, hρ.2]
  have hρδ := (hk.rho_unit (μ := μ) j).1
  have hρp : 0 < rho μ k j := lt_of_lt_of_le hk.pos hρδ
  have hh := hk.hs_mem (μ := μ) j x
  have hh0 : 0 ≤ hs μ k j x := le_trans hk.pos.le hh.1
  have e : hs μ k (j + 1) x - hs μ k j x = hs μ k j x * (rr μ k j x - rho μ k j) / rho μ k j := by
    rw [hk.hs_succ]; field_simp
  rw [dist_comm, Real.dist_eq, e, abs_div, abs_mul, abs_of_nonneg hh0, abs_of_pos hρp,
    div_le_iff₀ hρp]
  have hq : 0 ≤ (1 - δ) ^ j := pow_nonneg (by linarith [hk.le_one]) j
  calc hs μ k j x * |rr μ k j x - rho μ k j| ≤ (1 / δ) * (1 - δ) ^ j :=
        mul_le_mul hh.2 hd (abs_nonneg _) (by have := hk.pos; positivity)
    _ = (1 / δ ^ 2) * (1 - δ) ^ j * δ := by field_simp
    _ ≤ (1 / δ ^ 2) * (1 - δ) ^ j * rho μ k j :=
        mul_le_mul_of_nonneg_left hρδ (by have := hk.pos; positivity)

/-- The top eigenfunction, as the pointwise limit of the normalized powers. -/
def top (μ : Measure X) (k : X → X → ℝ) (x : X) : ℝ := limUnder atTop fun j => hs μ k j x

lemma Bounds.hs_tendsto (hk : Bounds k δ) (x : X) :
    Tendsto (fun j => hs μ k j x) atTop (𝓝 (top μ k x)) :=
  (cauchySeq_of_le_geometric (1 - δ) (1 / δ ^ 2) (by linarith [hk.pos]) (hk.hs_step x)).tendsto_limUnder

lemma Bounds.top_mem (hk : Bounds k δ) (x : X) : δ ≤ top μ k x ∧ top μ k x ≤ 1 / δ :=
  ⟨ge_of_tendsto (hk.hs_tendsto x) (Eventually.of_forall fun j => (hk.hs_mem j x).1),
    le_of_tendsto (hk.hs_tendsto x) (Eventually.of_forall fun j => (hk.hs_mem j x).2)⟩

/-- Rate of convergence of the normalized powers to the top eigenfunction. -/
lemma Bounds.top_rate (hk : Bounds k δ) (x : X) (j : ℕ) :
    dist (hs μ k j x) (top μ k x) ≤ (1 / δ ^ 2) * (1 - δ) ^ j / δ := by
  have := dist_le_of_le_geometric_of_tendsto (1 - δ) (1 / δ ^ 2) (by linarith [hk.pos])
    (hk.hs_step (μ := μ) x) (hk.hs_tendsto (μ := μ) x) j
  simpa using this

lemma Bounds.top_meas (hk : Bounds k δ) : Measurable (top μ k) := by
  refine measurable_of_tendsto_metrizable (f := hs μ k) (fun j => ?_) (tendsto_pi_nhds.mpr hk.hs_tendsto)
  exact (hk.pw_props j).1.div_const _

lemma Bounds.top_bm (hk : Bounds k δ) : BM (top μ k) :=
  ⟨hk.top_meas, 1 / δ, fun x => by
    rw [abs_of_pos (lt_of_lt_of_le hk.pos (hk.top_mem x).1)]; exact (hk.top_mem x).2⟩

lemma Bounds.hs_bm (hk : Bounds k δ) (j : ℕ) : BM (hs μ k j) :=
  ⟨(hk.pw_props j).1.div_const _, 1 / δ, fun x => by
    rw [abs_of_pos (lt_of_lt_of_le hk.pos (hk.hs_mem j x).1)]; exact (hk.hs_mem j x).2⟩

lemma Bounds.op_hs (hk : Bounds k δ) (j : ℕ) (x : X) :
    op μ k (hs μ k j) x = hs μ k (j + 1) x * rho μ k j := by
  have h2 := hk.pw_mass_pos (μ := μ) j
  have h3 := hk.pw_mass_pos (μ := μ) (j + 1)
  have : op μ k (hs μ k j) x = pw μ k (j + 1) x / mass μ k j := by
    simp only [op, hs, pw]
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [this]
  simp only [hs, rho]
  field_simp

/-- Perron–Frobenius for the kernel: positive bounded top eigenfunction, normalized. -/
theorem Bounds.perron (hk : Bounds k δ) :
    Measurable (top μ k) ∧ (∀ x, δ ≤ top μ k x ∧ top μ k x ≤ 1 / δ) ∧
      (δ ≤ lam μ k ∧ lam μ k ≤ 1) ∧ ∫ x, top μ k x ∂μ = 1 ∧
      ∀ x, op μ k (top μ k) x = lam μ k * top μ k x := by
  refine ⟨hk.top_meas, hk.top_mem, hk.lam_unit, ?_, fun x => ?_⟩
  · have hmass (j : ℕ) : ∫ y, hs μ k j y ∂μ = 1 := by
      simp only [hs]
      rw [integral_div]
      exact div_self (hk.pw_mass_pos j).ne'
    have := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 1 / δ)
      (fun j => (hk.hs_bm (μ := μ) j).1.aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hk.pos (hk.hs_mem (μ := μ) j y).1)]
        exact (hk.hs_mem (μ := μ) j y).2)
      (Eventually.of_forall fun y => hk.hs_tendsto (μ := μ) y)
    simp only [hmass] at this
    exact tendsto_nhds_unique tendsto_const_nhds this |>.symm
  · have hl : Tendsto (fun j => op μ k (hs μ k j) x) atTop (𝓝 (op μ k (top μ k) x)) :=
      tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 1 / δ)
        (fun j => ((hk.row_bm x).mul (hk.hs_bm (μ := μ) j)).1.aestronglyMeasurable) (integrable_const _)
        (fun j => Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          have hy := hk.hs_mem (μ := μ) j y
          have hk1 : |k x y| ≤ 1 := abs_le.mpr ⟨by linarith [hk.low x y, hk.pos], hk.high x y⟩
          rw [abs_of_pos (lt_of_lt_of_le hk.pos hy.1)]
          calc |k x y| * hs μ k j y ≤ 1 * (1 / δ) :=
                mul_le_mul hk1 hy.2 (le_trans hk.pos.le hy.1) zero_le_one
            _ = 1 / δ := one_mul _)
        (Eventually.of_forall fun y => (hk.hs_tendsto (μ := μ) y).const_mul (k x y))
    have hr : Tendsto (fun j => op μ k (hs μ k j) x) atTop (𝓝 (top μ k x * lam μ k)) := by
      simp_rw [hk.op_hs]
      exact ((hk.hs_tendsto (μ := μ) x).comp (tendsto_add_atTop_nat 1)).mul hk.rho_tendsto
    rw [tendsto_nhds_unique hl hr, mul_comm]

end Perron

/-! ### Ground-state transform, gap and simplicity -/

/-- A positive bounded eigenfunction with positive eigenvalue. -/
structure Ground (μ : Measure X) (k : X → X → ℝ) (l : ℝ) (h : X → ℝ) : Prop where
  bm : BM h
  low : ∃ c, 0 < c ∧ ∀ x, c ≤ h x
  lam_pos : 0 < l
  eigen : ∀ x, op μ k h x = l * h x

lemma Ground.weight {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) : Weight h :=
  ⟨hG.bm, fun x => let ⟨c, hc, hx⟩ := hG.low; lt_of_lt_of_le hc (hx x)⟩

lemma Bounds.top_ground (hk : Bounds k δ) : Ground μ k (lam μ k) (top μ k) :=
  ⟨hk.top_bm, ⟨δ, hk.pos, fun x => (hk.top_mem x).1⟩, lt_of_lt_of_le hk.pos hk.lam_unit.1,
    hk.perron.2.2.2.2⟩

/-- The ground-state transform has total mass one. -/
theorem Ground.mass_one {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (x : X) :
    ∫ y, k x y * h y / (l * h x) ∂μ = 1 := by
  rw [integral_div]
  change op μ k h x / _ = 1
  rw [hG.eigen x]
  exact div_self (mul_pos hG.lam_pos (hG.weight.pos x)).ne'

/-- Minorization of the ground-state transform by `δ` times the probability `h μ / ∫ h`. -/
theorem Bounds.ground_minor (hk : Bounds k δ) {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (x y : X) :
    δ * (h y / ∫ z, h z ∂μ) ≤ k x y * h y / (l * h x) := by
  have hx := hG.weight.pos x
  have hy := hG.weight.pos y
  have hI := hG.weight.int_pos (μ := μ)
  have hup : l * h x ≤ ∫ z, h z ∂μ := by
    rw [← hG.eigen x]; exact hk.op_upper hG.bm (fun z => (hG.weight.pos z).le) x
  have hlx : 0 < l * h x := mul_pos hG.lam_pos hx
  rw [mul_div_assoc', div_le_div_iff₀ hI hlx]
  calc δ * h y * (l * h x) ≤ δ * h y * ∫ z, h z ∂μ :=
        mul_le_mul_of_nonneg_left hup (mul_nonneg hk.pos.le hy.le)
    _ ≤ k x y * h y * ∫ z, h z ∂μ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk.low x y) hy.le) hI.le

/-- Reversibility of the ground-state transform with respect to `h² μ`, for a symmetric kernel. -/
theorem Ground.reversible {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (hs : ∀ x y, k x y = k y x)
    (x y : X) :
    h x ^ 2 * (k x y * h y / (l * h x)) = h y ^ 2 * (k y x * h x / (l * h y)) := by
  have hx := (hG.weight.pos x).ne'
  have hy := (hG.weight.pos y).ne'
  have hl := hG.lam_pos.ne'
  rw [hs x y]
  field_simp

/-- The ground-state transform acting on `φ` is the weighted ratio with weight `h`. -/
theorem Ground.ratio_eq {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h) (φ : X → ℝ) (x : X) :
    ratio μ k h φ x = ∫ y, k x y * h y / (l * h x) * φ y ∂μ := by
  rw [ratio, hG.eigen x, op, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- Spread lemma: a pairwise bound `a (φ x - φ x') ≤ E` controls `a (sup φ - inf φ)`. -/
lemma spread {φ : X → ℝ} {a E : ℝ} (ha : 0 ≤ a) (hb : BddAbove (Set.range φ))
    (hb' : BddBelow (Set.range φ)) (hp : ∀ x x', a * (φ x - φ x') ≤ E) :
    a * ((⨆ x, φ x) - ⨅ x, φ x) ≤ E := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    have := hp (Classical.arbitrary X) (Classical.arbitrary X)
    simpa using this
  · have h1 : ∀ x', (⨆ x, φ x) ≤ E / a + φ x' := fun x' =>
      ciSup_le fun x => by
        have h1 := hp x x'
        have h2 : φ x - φ x' ≤ E / a := by
          rw [le_div_iff₀ hpos]; linarith [mul_comm a (φ x - φ x')]
        linarith
    have h2 : (⨆ x, φ x) - E / a ≤ ⨅ x, φ x := le_ciInf fun x' => by linarith [h1 x']
    have h3 : a * ((⨆ x, φ x) - ⨅ x, φ x) ≤ a * (E / a) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    rwa [mul_div_cancel₀ _ hpos.ne'] at h3

/-- Spectral gap among bounded eigenfunctions: an eigenfunction is a multiple of `h`, or its
eigenvalue has size at most `(1 - δ) l`. -/
theorem Bounds.eigen_gap (hk : Bounds k δ) {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h)
    {f : X → ℝ} (hf : BM f) {m : ℝ} (he : ∀ x, op μ k f x = m * f x) :
    |m| ≤ (1 - δ) * l ∨ ∃ c, ∀ x, f x = c * h x := by
  obtain ⟨c0, hc0, hlow⟩ := hG.low
  set φ : X → ℝ := fun x => f x / h x
  have hpos := hG.weight.pos
  obtain ⟨Cf, hCf⟩ := hf.2
  have hφb : ∀ x, |φ x| ≤ Cf / c0 := fun x => by
    simp only [φ, abs_div, abs_of_pos (hpos x)]
    rw [div_le_div_iff₀ (hpos x) hc0]
    have := hCf x
    have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans this
    nlinarith [hlow x, abs_nonneg (f x)]
  have hφ : BM φ := ⟨hf.1.div hG.bm.1, Cf / c0, hφb⟩
  have hbA : BddAbove (Set.range φ) := ⟨Cf / c0, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hφb y)).2⟩
  have hbB : BddBelow (Set.range φ) := ⟨-(Cf / c0), by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hφb y)).1⟩
  set s := ⨆ x, φ x
  set c := ⨅ x, φ x
  have hlo : ∀ y, c ≤ φ y := fun y => ciInf_le hbB y
  have hhi : ∀ y, φ y ≤ c + (s - c) := fun y => by have := le_ciSup hbA y; linarith
  -- the ground-state transform acts on φ as multiplication by m / l
  have hr : ∀ x, ratio μ k h φ x = m / l * φ x := fun x => by
    have : (fun y => φ y * h y) = f := funext fun y => by
      simp only [φ]; rw [div_mul_cancel₀ _ (hpos y).ne']
    rw [ratio, this, he x, hG.eigen x]
    simp only [φ]
    field_simp [hG.lam_pos.ne', (hpos x).ne']
  have hp : ∀ x x', |m / l| * (φ x - φ x') ≤ (1 - δ) * (s - c) := fun x x' => by
    rcases le_total 0 (m / l) with ht | ht
    · rw [abs_of_nonneg ht]
      have := hk.ratio_pair (μ := μ) hG.weight hφ hlo hhi x x'
      rw [hr, hr] at this; linarith
    · rw [abs_of_nonpos ht]
      have := hk.ratio_pair (μ := μ) hG.weight hφ hlo hhi x' x
      rw [hr, hr] at this; linarith
  have hsp := spread (abs_nonneg _) hbA hbB hp
  have hD0 : 0 ≤ s - c := by
    linarith [hlo (Classical.arbitrary X), le_ciSup hbA (Classical.arbitrary X)]
  rcases hD0.eq_or_lt with h0 | h0
  · right
    refine ⟨c, fun x => ?_⟩
    have a := hlo x
    have b := hhi x
    have : φ x = c := by linarith
    simp only [φ] at this
    rw [← this, div_mul_cancel₀ _ (hpos x).ne']
  · left
    have h1 : |m / l| ≤ 1 - δ := le_of_mul_le_mul_right (by linarith) h0
    rw [abs_div, abs_of_pos hG.lam_pos, div_le_iff₀ hG.lam_pos] at h1
    linarith

/-- Simplicity of the top eigenvalue: any positive bounded eigenfunction is a multiple of the
top eigenfunction and has the same eigenvalue. -/
theorem Bounds.ground_unique (hk : Bounds k δ) {l l' : ℝ} {h h' : X → ℝ} (hG : Ground μ k l h)
    (hG' : Ground μ k l' h') : l' = l ∧ ∃ c, 0 < c ∧ ∀ x, h' x = c * h x := by
  have hδ1 := hk.le_one
  -- multiples of h with positive values carry eigenvalue l
  have same : ∀ {a b : ℝ} {u v : X → ℝ}, Ground μ k a u → Ground μ k b v →
      (∃ c, ∀ x, v x = c * u x) → b = a ∧ ∃ c, 0 < c ∧ ∀ x, v x = c * u x := by
    intro a b u v hu hv ⟨c, hc⟩
    have x0 := Classical.arbitrary X
    have hcpos : 0 < c := by
      have := hv.weight.pos x0
      rw [hc x0] at this
      exact pos_of_mul_pos_left this (hu.weight.pos x0).le
    have hop : op μ k v x0 = c * op μ k u x0 := by
      simp only [op]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        show k x0 y * v y = c * (k x0 y * u y)
        rw [hc y]; ring)
    rw [hv.eigen x0, hu.eigen x0, hc x0] at hop
    have hu0 := (hu.weight.pos x0).ne'
    refine ⟨?_, c, hcpos, hc⟩
    have : b * (c * u x0) = a * (c * u x0) := by linarith
    exact mul_right_cancel₀ (mul_ne_zero hcpos.ne' hu0) this
  rcases hk.eigen_gap hG hG'.bm hG'.eigen with h1 | h1
  · rcases hk.eigen_gap hG' hG.bm hG.eigen with h2 | h2
    · exfalso
      rw [abs_of_pos hG'.lam_pos] at h1
      rw [abs_of_pos hG.lam_pos] at h2
      have := hG.lam_pos
      have := hG'.lam_pos
      nlinarith [hk.pos]
    · obtain ⟨he, -⟩ := same hG' hG h2
      exfalso
      rw [abs_of_pos hG'.lam_pos] at h1
      rw [he] at h1
      nlinarith [hk.pos, hG.lam_pos]
  · exact same hG hG' h1

end

end Foundations.Substitutions.WilsonTick.Doeblin
