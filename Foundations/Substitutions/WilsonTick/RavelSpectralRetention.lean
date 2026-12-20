import Foundations.Substitutions.WilsonTick.RavelPeriodicTraceMeasure

/-! # Locating spectral weight from separated Wilson samples -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

def periodMode (L : ℕ) (a E : ℝ) (n : ℕ) :=
  Real.exp (-(n*a)*E) + Real.exp (-((L-n:ℕ)*a)*E)

def windowEnergy (a : ℝ) (s t : ℕ) (x y : ℝ) :=
  Real.log (4*x/y) / (((t:ℝ)-s)*a)

private theorem high_mode {L s t : ℕ} {a E R : ℝ} (ha : 0 < a) (he : 0 ≤ E)
    (hst : s < t) (ht : 2*t ≤ L) (h : R ≤ E) :
    periodMode L a E t ≤ (2 * Real.exp (-(((t:ℝ)-s)*a)*R)) * periodMode L a E s := by
  have ts : 0 ≤ ((t:ℝ)-s)*a := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hst.le)) ha.le
  have h1 : Real.exp (-((L-t:ℕ)*a)*E) ≤ Real.exp (-(t*a)*E) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : t ≤ L-t)) ha.le)) he
  have h2 : Real.exp (-(t*a)*E) ≤ Real.exp (-(((t:ℝ)-s)*a)*R) * Real.exp (-(s*a)*E) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h ts]
  unfold periodMode
  linarith [mul_nonneg (Real.exp_pos (-(((t:ℝ)-s)*a)*R)).le
    (Real.exp_pos (-((L-s:ℕ)*a)*E)).le]

theorem low_mode {L t u : ℕ} {a E R : ℝ} (ha : 0 < a) (he : 0 ≤ E)
    (htu : t ≤ u) (h : E ≤ R) :
    Real.exp (-(((u:ℝ)-t)*a)*R) * periodMode L a E t ≤ periodMode L a E u := by
  have ts : 0 ≤ ((u:ℝ)-t)*a := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr htu)) ha.le
  rw [periodMode,periodMode,mul_add,← Real.exp_add,← Real.exp_add]
  apply add_le_add
  · apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left h ts]
  · apply Real.exp_le_exp.mpr
    have b := mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_left htu L)) ha.le)) he
    linarith [mul_nonneg ts (he.trans h)]

theorem window_retention {d L : ℕ} {a : ℝ} (ha : 0 < a) (E w : Fin d → ℝ)
    (he : ∀ i, 0 ≤ E i) (hw : ∀ i, 0 ≤ w i) (C : ℕ → ℝ)
    (eq : ∀ n, 3 ≤ n → n+3 ≤ L → C n = ∑ i, w i * periodMode L a (E i) n)
    {s t : ℕ} (hs : 3 ≤ s) (hst : s < t) (ht : 2*t ≤ L)
    (px : 0 < C s) (py : 0 < C t) :
    let R := windowEnergy a s t (C s) (C t)
    let retained := ∑ i, if E i ≤ R then w i * periodMode L a (E i) t else 0
    C t / 2 ≤ retained ∧
      ∀ u : ℕ, t ≤ u → u+3 ≤ L → Real.exp (-(((u:ℝ)-t)*a)*R) * retained ≤ C u := by
  intro R retained
  have delta : 0 < ((t:ℝ)-s)*a := mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hst)) ha
  let r := 2 * Real.exp (-(((t:ℝ)-s)*a)*R)
  have rp : 0 < r := by unfold r; positivity
  have ratio : r * C s = C t / 2 := by
    unfold r R windowEnergy
    rw [neg_mul,mul_div_cancel₀ _ delta.ne',Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
    ring
  have nn (n : ℕ) i : 0 ≤ w i * periodMode L a (E i) n := by
    unfold periodMode
    exact mul_nonneg (hw i) (by positivity)
  constructor
  · have b : C t ≤ retained + r*C s := by
      rw [eq t (by omega) (by omega),eq s hs (by omega)]
      unfold retained
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · exact le_add_of_nonneg_right (mul_nonneg rp.le (nn _ _))
      · rw [zero_add,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (high_mode ha (he i) hst ht (not_le.mp h).le) (hw i)
    linarith
  · intro u hu fit
    rw [eq u (by omega) fit]
    unfold retained
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (low_mode ha (he i) hu h) (hw i)
    · rw [mul_zero]
      exact nn _ _

/-- The spectral data are chosen once per lattice and field normalization,
before either sample position is chosen. -/
theorem ravel_window_retention {g : GaugeGroup} (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, ∀ Z : ℝ, Z ≠ 0 →
      let L := (ravelLattice g slope N p).val
      let a := ((N:ℝ)+2)⁻¹
      let C := fun n => Z^2 * ravelTwoPoint g slope N p n
      ∃ d : ℕ, ∃ E w : Fin d → ℝ, (∀ i, 0 ≤ E i) ∧ (∀ i, 0 ≤ w i) ∧
        (∀ n, 3 ≤ n → n+3 ≤ L → C n = ∑ i, w i * periodMode L a (E i) n) ∧
        ∀ s t : ℕ, 3 ≤ s → s < t → 2*t ≤ L →
          let R := windowEnergy a s t (C s) (C t)
          let retained := ∑ i, if E i ≤ R then w i * periodMode L a (E i) t else 0
          0 < C t / 2 ∧ C t / 2 ≤ retained ∧
          ∀ u : ℕ, t ≤ u → u+3 ≤ L → Real.exp (-(((u:ℝ)-t)*a)*R) * retained ≤ C u := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  filter_upwards [ravel_trace_strict hg hs,eventually_ge_atTop (1:ℕ)] with N h hn
  intro p Z hz L a C
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨d,E,w,he,hw,eq⟩ := periodic_trace_spectrum W.haar
    (ravel_lattice_even slope N p) (by nlinarith) (ravel_beta_nonneg hs.le N p) ha Z
  have exactC : ∀ n, 3 ≤ n → n+3 ≤ L → C n = ∑ i, w i * periodMode L a (E i) n := eq
  refine ⟨d,E,w,he,hw,exactC,fun s t ls st ht => ?_⟩
  have pos (n) (lo : 2 ≤ n) (hi : n+2 ≤ L) : 0 < C n :=
    mul_pos (sq_pos_of_ne_zero hz) (h p n lo hi).1
  have px := pos s (by omega) (by omega)
  have py := pos t (by omega) (by omega)
  exact ⟨half_pos py, window_retention ha E w he hw C exactC ls st ht px py⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravel_window_retention
