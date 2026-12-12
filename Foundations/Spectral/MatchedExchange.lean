import Mathlib

/-! Bounds for the common part of two normalized weights at an exchange. -/

namespace Foundations.Spectral.MatchedExchange

open Filter MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A common part of two normalized readouts removes that fraction of a
bounded likelihood's oscillation. The ratio form can be iterated on
unnormalized exterior messages, whose common scale cancels. -/
theorem likelihood_oscillation {μ : Measure X} (p q f : X → ℝ) {α lo hi : ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hpf : Integrable (fun x => p x * f x) μ)
    (hqf : Integrable (fun x => q x * f x) μ)
    (p_one : ∫ x, p x ∂μ = 1) (q_one : ∫ x, q x ∂μ = 1)
    (p_pos : ∀ x, 0 ≤ p x) (hα : α ≤ 1)
    (bounds : ∀ x, lo ≤ f x ∧ f x ≤ hi) (match_mass : ∀ x, α * p x ≤ q x) :
    |(∫ x, q x * f x ∂μ) - (∫ x, p x * f x ∂μ)| ≤ (1 - α) * (hi - lo) := by
  let r := fun x => q x - α * p x
  have hr : Integrable r μ := hq.sub (hp.const_mul α)
  have hr' : Integrable (fun x => r x * f x) μ := by
    have e (x : X) : r x * f x = q x * f x - α * (p x * f x) := by unfold r; ring
    simp_rw [e]
    exact hqf.sub (hpf.const_mul α)
  have hr0 (x : X) : 0 ≤ r x := sub_nonneg.mpr (match_mass x)
  have hr_int : ∫ x, r x ∂μ = 1 - α := by
    simp only [r, integral_sub hq (hp.const_mul α), integral_const_mul, p_one, q_one, mul_one]
  have hrf_int : (∫ x, r x * f x ∂μ) =
      (∫ x, q x * f x ∂μ) - α * (∫ x, p x * f x ∂μ) := by
    have e (x : X) : r x * f x = q x * f x - α * (p x * f x) := by unfold r; ring
    simp_rw [e, integral_sub hqf (hpf.const_mul α), integral_const_mul]
  have enclose (w : X → ℝ) (hw : Integrable w μ) (hwf : Integrable (fun x => w x * f x) μ)
      (pos : ∀ x, 0 ≤ w x) :
      (∫ x, w x ∂μ) * lo ≤ (∫ x, w x * f x ∂μ) ∧
        (∫ x, w x * f x ∂μ) ≤ (∫ x, w x ∂μ) * hi := by
    constructor
    · rw [← integral_mul_const]
      exact integral_mono (hw.mul_const _) hwf
        (fun x => mul_le_mul_of_nonneg_left (bounds x).1 (pos x))
    · rw [← integral_mul_const]
      exact integral_mono hwf (hw.mul_const _)
        (fun x => mul_le_mul_of_nonneg_left (bounds x).2 (pos x))
  have ep := enclose p hp hpf p_pos
  have er := enclose r hr hr' hr0
  rw [p_one, one_mul, one_mul] at ep
  rw [hr_int, hrf_int] at er
  have h1 := mul_le_mul_of_nonneg_left ep.1 (sub_nonneg.mpr hα)
  have h2 := mul_le_mul_of_nonneg_left ep.2 (sub_nonneg.mpr hα)
  exact abs_le.mpr ⟨by linarith only [er.1, h2], by linarith only [er.2, h1]⟩

/-- The same loss accounting when the match lives on a subset. This is
the contraction used for thermal-scale Wilson moves. -/
theorem oscillation_of_overlap {μ : Measure X} (p q f : X → ℝ) {α lo hi : ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hpf : Integrable (fun x => p x * f x) μ) (hqf : Integrable (fun x => q x * f x) μ)
    (p_one : ∫ x, p x ∂μ = 1) (q_one : ∫ x, q x ∂μ = 1)
    (range_nonempty : lo ≤ hi) (bounds : ∀ x, lo ≤ f x ∧ f x ≤ hi)
    (common : α ≤ ∫ x, min (p x) (q x) ∂μ) :
    |(∫ x, q x * f x ∂μ) - (∫ x, p x * f x ∂μ)| ≤ (1 - α) * (hi - lo) := by
  let m := (lo + hi) / 2
  have hd : Integrable (fun x => (q x - p x) * (f x - m)) μ := by
    have h := (hqf.sub hpf).sub ((hq.sub hp).mul_const m)
    convert h using 1
    funext x
    change _ = q x * f x - p x * f x - (q x - p x) * m
    ring
  have he :
      (∫ x, (q x - p x) * (f x - m) ∂μ) =
        (∫ x, q x * f x ∂μ) - (∫ x, p x * f x ∂μ) := by
    have algebra (x : X) :
        (q x - p x) * (f x - m) = (q x * f x - p x * f x) - (q x - p x) * m := by ring
    simp_rw [algebra]
    have h0 := integral_sub (hqf.sub hpf) ((hq.sub hp).mul_const m)
    have h1 := integral_sub hqf hpf
    have h2 := integral_sub hq hp
    simp only [Pi.sub_apply] at h0 h1 h2
    rw [h0, h1, integral_mul_const, h2, p_one, q_one]
    ring
  have htv : (∫ x, |q x - p x| ∂μ) = 2 * (1 - ∫ x, min (p x) (q x) ∂μ) := by
    have ee (x : X) : |q x - p x| = q x + p x - 2 * min (p x) (q x) := by
      rcases le_total (p x) (q x) with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    simp_rw [ee]
    have h0 := integral_sub (hq.add hp) ((hp.inf hq).const_mul 2)
    have h1 := integral_add hq hp
    simp only [Pi.add_apply, Pi.inf_apply] at h0 h1
    rw [h0, h1, integral_const_mul, p_one, q_one]
    ring
  rw [← he]
  calc
    _ ≤ ∫ x, |(q x - p x) * (f x - m)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |q x - p x| * ((hi - lo) / 2) ∂μ := by
      apply integral_mono hd.norm ((hq.sub hp).norm.mul_const _)
      intro x
      change |(q x - p x) * (f x - m)| ≤ |q x - p x| * ((hi - lo) / 2)
      rw [abs_mul]
      have hx := abs_le.mpr (show -( (hi - lo) / 2) ≤ f x - m ∧ f x - m ≤ (hi - lo) / 2
        from ⟨by dsimp [m]; linarith only [(bounds x).1],
          by dsimp [m]; linarith only [(bounds x).2]⟩)
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const, htv]
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_left common 1) (sub_nonneg.mpr range_nonempty)
      linarith only [h]

/-- An integrated match from the two likelihood moments. The construction
allows a small density ratio on a rare part of the input space. -/
theorem overlap_of_likelihood_moments {μ : Measure X} (p r : X → ℝ)
    (hp : Integrable p μ) (hpr : Integrable (fun x => p x * r x) μ)
    (hpinv : Integrable (fun x => p x / r x) μ)
    (p_pos : ∀ x, 0 ≤ p x) (r_pos : ∀ x, 0 < r x)
    (p_mass : ∫ x, p x ∂μ = 1) {M L : ℝ}
    (M_pos : 0 < M) (L_pos : 0 ≤ L)
    (budget : M * (∫ x, p x / r x ∂μ) ≤ L) :
    1 / (1 + L) ≤ ∫ x, min (p x) (p x * r x / M) ∂μ := by
  let lam := (1 + L)⁻¹
  have hl : 0 < 1 + L := by linarith
  have hlam : lam * (1 + L) = 1 := inv_mul_cancel₀ hl.ne'
  have i (x : X) :
      (2 * lam) * p x - lam ^ 2 * (p x + M * (p x / r x)) ≤
        min (p x) (p x * r x / M) := by
    have hr := r_pos x
    have hrM : 0 < r x / M := div_pos hr M_pos
    let t := r x / M
    have ht : 0 < t := hrM
    have hu : 0 < 1 + t⁻¹ := by positivity
    have hpoint : 2 * lam - lam ^ 2 * (1 + t⁻¹) ≤ (1 + t⁻¹)⁻¹ := by
      have hsq : (2 * lam - lam ^ 2 * (1 + t⁻¹)) * (1 + t⁻¹) ≤ 1 := by
        nlinarith only [sq_nonneg (1 - lam * (1 + t⁻¹))]
      simpa only [one_div] using (le_div_iff₀ hu).mpr hsq
    have hone : (1 + t⁻¹)⁻¹ ≤ 1 := (inv_le_one₀ hu).mpr
      (le_add_of_nonneg_right (inv_nonneg.mpr ht.le))
    have ht' : (1 + t⁻¹)⁻¹ ≤ t := by
      have hh : (1 : ℝ) ≤ t * (1 + t⁻¹) := by nlinarith only [ht, mul_inv_cancel₀ ht.ne']
      simpa only [one_div] using (div_le_iff₀ hu).mpr hh
    have hbound := (hpoint.trans (le_min hone ht'))
    apply le_min
    · have h := mul_le_mul_of_nonneg_left (hbound.trans (min_le_left _ _)) (p_pos x)
      dsimp [t] at h
      rw [inv_div] at h
      convert h using 1 <;> ring
    · have h := mul_le_mul_of_nonneg_left (hbound.trans (min_le_right _ _)) (p_pos x)
      dsimp [t] at h
      rw [inv_div] at h
      convert h using 1 <;> ring
  have hg : Integrable (fun x => p x + M * (p x / r x)) μ := hp.add (hpinv.const_mul M)
  have h := integral_mono ((hp.const_mul (2 * lam)).sub (hg.const_mul (lam ^ 2)))
    (hp.inf (hpr.div_const M)) i
  change (∫ x, (2 * lam) * p x - lam ^ 2 * (p x + M * (p x / r x)) ∂μ) ≤ _ at h
  rw [integral_sub (hp.const_mul (2 * lam)) (hg.const_mul (lam ^ 2)),
    integral_const_mul, integral_const_mul, integral_add hp (hpinv.const_mul M),
    integral_const_mul, p_mass] at h
  have hb : 1 + M * (∫ x, p x / r x ∂μ) ≤ 1 + L := add_le_add le_rfl budget
  have hbudget := mul_le_mul_of_nonneg_left hb (sq_nonneg lam)
  change 2 * lam * 1 - lam ^ 2 * (1 + M * (∫ x, p x / r x ∂μ)) ≤
    (∫ x, min (p x) (p x * r x / M) ∂μ) at h
  rw [one_div]
  change lam ≤ _
  linarith only [h, hbudget, show lam ^ 2 * (1 + L) = lam by
    rw [pow_two, mul_assoc, hlam, mul_one]]

def normalized (μ : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ

/-- A bounded difference of scores gives a common mass after both weights
are normalized. The bound compares the actual weights at the two ends. -/
theorem normalized_match_lower (μ : Measure X) (f g : X → ℝ) (d : ℝ)
    (hf : Integrable (fun y => Real.exp (f y)) μ)
    (hg : Integrable (fun y => Real.exp (g y)) μ)
    (hfpos : 0 < ∫ y, Real.exp (f y) ∂μ) (hgpos : 0 < ∫ y, Real.exp (g y) ∂μ)
    (bound : ∀ x, |f x - g x| ≤ d) (x : X) :
    Real.exp (-2 * d) * normalized μ f x ≤ min (normalized μ f x) (normalized μ g x) := by
  have hd := (abs_nonneg _).trans (bound x)
  apply le_min
  · exact mul_le_of_le_one_left (div_nonneg (Real.exp_pos _).le hfpos.le)
      (Real.exp_le_one_iff.mpr (by linarith))
  · let F := ∫ y, Real.exp (f y) ∂μ
    let G := ∫ y, Real.exp (g y) ∂μ
    have hG : G ≤ Real.exp d * F := by
      unfold G F
      rw [← integral_const_mul]
      apply integral_mono hg (hf.const_mul _)
      intro y
      change Real.exp (g y) ≤ Real.exp d * Real.exp (f y)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (bound y)).1])
    have hx : Real.exp (-d) * Real.exp (f x) ≤ Real.exp (g x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (bound x)).2])
    have hc : Real.exp (-2 * d) * Real.exp d = Real.exp (-d) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold normalized
    change Real.exp (-2 * d) * (Real.exp (f x) / F) ≤ Real.exp (g x) / G
    apply (le_div_iff₀ hgpos).mpr
    calc
      _ ≤ Real.exp (-2 * d) * (Real.exp (f x) / F) * (Real.exp d * F) :=
        mul_le_mul_of_nonneg_left hG (by dsimp [F]; positivity)
      _ = Real.exp (-d) * Real.exp (f x) := by
        have he : F ≠ 0 := hfpos.ne'
        field_simp
        simpa only [neg_mul] using hc
      _ ≤ _ := hx

private lemma sqrt_difference_sq {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a - b := by
  have ha := hb.trans h
  have he := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
  nlinarith only [he, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Splitting into the common accepted weight and rejected weight compares the
weighted odd-part test with the test produced by a legal exchange. -/
theorem common_rejection_bound {a b u v t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (Real.sqrt a * u - Real.sqrt b * v) ^ 2 ≤
      (1 + t) * min a b * (u - v) ^ 2 +
        (1 + 1 / t) * ((a - min a b) * u ^ 2 + (b - min a b) * v ^ 2) := by
  have young (x y : ℝ) : (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
    have h := sq_nonneg (t * x - y)
    have h' : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg h ht.le
    have e : (t * x - y) ^ 2 / t =
        (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 - (x + y) ^ 2 := by
      field_simp
      ring
    linarith only [h', e]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, sub_self, zero_mul, zero_add]
    have e : Real.sqrt a * u - Real.sqrt b * v =
        Real.sqrt a * (u - v) + (Real.sqrt a - Real.sqrt b) * v := by ring
    rw [e]
    refine (young _ _).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, ← mul_assoc]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
    rw [show (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 by ring]
    exact sqrt_difference_sq ha hab
  · rw [min_eq_right hba, sub_self, zero_mul, add_zero]
    have e : Real.sqrt a * u - Real.sqrt b * v =
        Real.sqrt b * (u - v) + (Real.sqrt a - Real.sqrt b) * u := by ring
    rw [e]
    refine (young _ _).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hb, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sqrt_difference_sq hb hba) (sq_nonneg u)) (by positivity))

/-- Actual mass accounted for by a common set of representative laws.
Multiplicity enters through the mass assigned to each type on each side. -/
theorem common_type_mass {ι : Type*} [Fintype ι] (p q F G ref : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ ref i)
    (hF : ∀ i, c * ref i ≤ F i) (hG : ∀ i, c * ref i ≤ G i) :
    c * (∑ i, min (p i) (q i) * ref i) ≤
      min (∑ i, p i * F i) (∑ i, q i * G i) := by
  rw [Finset.mul_sum]
  apply le_min
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hc (hr i))).trans
      (mul_le_mul_of_nonneg_left (hF i) (hp i))
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hc (hr i))).trans
      (mul_le_mul_of_nonneg_left (hG i) (hq i))

lemma normalized_sub_constant (μ : Measure X) (f : X → ℝ) (c : ℝ) (x : X) :
    normalized μ (fun y => f y - c) x = normalized μ f x := by
  unfold normalized
  simp only [sub_eq_add_neg]
  simp_rw [Real.exp_add, mul_comm _ (Real.exp (-c))]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- A finite set of readouts suffices for matching normalized messages with
a common modulus. The absolute normalization of a message is immaterial. -/
theorem normalized_probe_match [MetricSpace X] (μ : Measure X) (f g : X → ℝ)
    (x₀ : X) {ι : Type*} (probe : ι → X) {K r e : ℝ}
    (hK : 0 ≤ K)
    (cover : ∀ x, ∃ i, dist x (probe i) ≤ r)
    (lip_f : ∀ x y, |f x - f y| ≤ K * dist x y)
    (lip_g : ∀ x y, |g x - g y| ≤ K * dist x y)
    (readout : ∀ i, |(f (probe i) - f x₀) - (g (probe i) - g x₀)| ≤ e)
    (hf : Integrable (fun y => Real.exp (f y)) μ)
    (hg : Integrable (fun y => Real.exp (g y)) μ)
    (hfpos : 0 < ∫ y, Real.exp (f y) ∂μ)
    (hgpos : 0 < ∫ y, Real.exp (g y) ∂μ) (x : X) :
    Real.exp (-2 * (e + 2 * K * r)) * normalized μ f x ≤ min (normalized μ f x) (normalized μ g x) := by
  let F := fun z => f z - f x₀
  let G := fun z => g z - g x₀
  have hFe (z : X) : Real.exp (F z) = Real.exp (-f x₀) * Real.exp (f z) := by
    unfold F
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have hGe (z : X) : Real.exp (G z) = Real.exp (-g x₀) * Real.exp (g z) := by
    unfold G
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have hF : Integrable (fun z => Real.exp (F z)) μ := by simp_rw [hFe]; exact hf.const_mul _
  have hG : Integrable (fun z => Real.exp (G z)) μ := by simp_rw [hGe]; exact hg.const_mul _
  have hFp : 0 < ∫ z, Real.exp (F z) ∂μ := by
    simp_rw [hFe]
    rw [integral_const_mul]
    exact mul_pos (Real.exp_pos _) hfpos
  have hGp : 0 < ∫ z, Real.exp (G z) ∂μ := by
    simp_rw [hGe]
    rw [integral_const_mul]
    exact mul_pos (Real.exp_pos _) hgpos
  have bound (z : X) : |F z - G z| ≤ e + 2 * K * r := by
    obtain ⟨i, hi⟩ := cover z
    have ha := (lip_f z (probe i)).trans (mul_le_mul_of_nonneg_left hi hK)
    have hb := (lip_g z (probe i)).trans (mul_le_mul_of_nonneg_left hi hK)
    have hc := readout i
    change |(f z - f x₀) - (g z - g x₀)| ≤ _
    rw [abs_le] at ha hb hc ⊢
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  have hr := normalized_match_lower μ F G _ hF hG hFp hGp bound x
  simpa only [F, G, normalized_sub_constant] using hr

end

end Foundations.Spectral.MatchedExchange
