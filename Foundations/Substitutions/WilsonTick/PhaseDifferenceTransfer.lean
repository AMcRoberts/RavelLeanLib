import Foundations.Substitutions.WilsonTick.PhaseLocal

/-! # Full-support phase transfer after subtracting two time translates
An additive constant in the averaged read is allowed. We remove it before
the phase argument. The large translation limit is taken only afterwards.
-/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section

def second (B : ℝ → ℝ) (h t : ℝ) := B t - B (t+h) - (B (t+h) - B (t+h+h))

/-- Real part of a reflected Gram kernel on positive time translates. -/
def Reflected (B : ℝ → ℝ) : Prop :=
  ∃ (H : YM.Hilbert) (v : ℝ → H), ∀ s t : ℝ, 0 < s → 0 < t →
    (inner ℂ (v s) (v t)).re = B (s+t)

theorem reflected_second {B : ℝ → ℝ} (b : Reflected B) {h : ℝ} (hh : 0 ≤ h) :
    Reflected (second B h) := by
  obtain ⟨H,v,e⟩ := b
  refine ⟨H,fun t => v t - v (t+h),fun s t hs ht => ?_⟩
  have sh := add_pos_of_pos_of_nonneg hs hh
  have th := add_pos_of_pos_of_nonneg ht hh
  rw [inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    e s t hs ht,e s (t+h) hs th,e (s+h) t sh ht,e (s+h) (t+h) sh th]
  simp only [second,← add_assoc,add_right_comm s h t]

theorem positive {B : ℝ → ℝ} (b : Reflected B) {t : ℝ} (ht : 0 < t) : 0 ≤ B t := by
  obtain ⟨H,v,e⟩ := b
  have a := e _ _ (half_pos ht) (half_pos ht)
  rw [add_halves] at a
  rw [← a]
  exact (show 0 ≤ (inner ℂ (v (t/2)) (v (t/2))).re by
    change 0 ≤ RCLike.re (inner ℂ (v (t/2)) (v (t/2)))
    rw [inner_self_eq_norm_sq]; positivity)

theorem midpoint {B : ℝ → ℝ} (b : Reflected B) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    B t ^ 2 ≤ B (t-s)*B (t+s) := by
  obtain ⟨H,v,e⟩ := b
  let x := (t-s)/2
  let y := (t+s)/2
  have px : 0 < x := half_pos (sub_pos.mpr ht)
  have py : 0 < y := half_pos (add_pos (hs.trans ht) hs)
  have a := e x y px py
  have c := e x x px px
  have d := e y y py py
  rw [show x+y=t by unfold x y; ring] at a
  rw [show x+x=t-s by unfold x; ring] at c
  rw [show y+y=t+s by unfold y; ring] at d
  rw [← a,← c,← d]
  have cs := (Complex.abs_re_le_norm (inner ℂ (v x) (v y))).trans (norm_inner_le_norm _ _)
  have re (u : H) : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [re,re,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) cs 2

section
open YM YM.OS
theorem of_table {G : Gauge} {L : Register G} {a : Axis} {S : Table L}
    (h : S.Hierarchy) (x : Future L a) :
    Reflected (fun t => (S.gram a x.val (travel x t.toNNReal).val).re) := by
  obtain ⟨X⟩ := schwinger_ready (a := a) h
  refine ⟨X.H,fun t => X.plant (travel x t.toNNReal),fun s t hs ht => ?_⟩
  dsimp only
  rw [X.measure,gram_shift h.translations,Real.toNNReal_add hs.le ht.le]
end


variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsOpenPosMeasure]
  {B : Ω → ℝ → ℝ} {m : ℝ}

/-- The shift is fixed inside the phase argument. Its error and start time
may vary with the shift, because neither survives the ratio comparison. -/
theorem transfer_diff (gram : ∀ i, Reflected (B i))
    (cont : ∀ t, Continuous fun i => B i t) {h C T : ℝ} (hh : 0 ≤ h)
    (avg : ∀ t : ℝ, T ≤ t → (∫ i, second (B i) h t ∂P) ≤ C * Real.exp (-m*t))
    (i : Ω) {s t : ℝ} (hs : 0 < s) (st : s < t) :
    second (B i) h t ≤ Real.exp (-m*(t-s)) * second (B i) h s := by
  exact phase_transfer (F := fun i t => second (B i) h t)
    (fun j _ p => positive (reflected_second (gram j) hh) p)
    (fun j _ _ a b => midpoint (reflected_second (gram j) hh) a b)
    (fun r => ((cont r).sub (cont (r+h))).sub ((cont (r+h)).sub (cont (r+h+h))))
    avg i hs st

theorem transfer_limit (gram : ∀ i, Reflected (B i))
    (cont : ∀ t, Continuous fun i => B i t)
    (avg : ∀ n : ℕ, ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      (∫ i, second (B i) (n:ℝ) t ∂P) ≤ C * Real.exp (-m*t))
    (i : Ω) {c : ℝ} (cluster : Tendsto (B i) atTop (𝓝 c))
    {s t : ℝ} (hs : 0 < s) (st : s < t) :
    B i t - c ≤ Real.exp (-m*(t-s)) * (B i s - c) := by
  have lim (r : ℝ) : Tendsto (fun n : ℕ => second (B i) n r) atTop (𝓝 (B i r - c)) := by
    have a : Tendsto (fun n : ℕ => r + (n:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have b : Tendsto (fun n : ℕ => r + (n:ℝ) + (n:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (Nat.cast_nonneg n)) a
    have h := ((cluster.comp a).const_sub (B i r)).sub ((cluster.comp a).sub (cluster.comp b))
    rw [sub_self,sub_zero] at h
    exact h
  apply le_of_tendsto_of_tendsto (lim t) ((lim s).const_mul _)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨C,T,h⟩ := avg n
  exact transfer_diff gram cont (Nat.cast_nonneg _) h i hs st

omit [P.IsOpenPosMeasure] in
/-- Raw averages may have a time-independent offset. It drops out exactly
before applying full support, even if it differs from the selected vacuum. -/
theorem difference_of_mean (cont : ∀ t, Continuous fun i => B i t)
    {C T b : ℝ} (hm : 0 < m)
    (avg : ∀ t : ℝ, T ≤ t → |(∫ i, B i t ∂P) - b| ≤ C * Real.exp (-m*t))
    {h : ℝ} (hh : 0 ≤ h) {t : ℝ} (ht : T ≤ t) :
    (∫ i, second (B i) h t ∂P) ≤ (4*C) * Real.exp (-m*t) := by
  have hi (r : ℝ) : Integrable (fun i => B i r) P :=
    (cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (avg t ht)) (Real.exp_pos _)
  have bound (r : ℝ) (le : t ≤ r) :=
    abs_le.mp ((avg r (ht.trans le)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr hm.le))) cp))
  have sub (x y : ℝ) : Integrable (fun i => B i x - B i y) P := (hi x).sub (hi y)
  unfold second
  rw [integral_sub (sub t (t+h)) (sub (t+h) (t+h+h)),integral_sub (hi _) (hi _),
    integral_sub (hi _) (hi _)]
  linarith only [(bound t le_rfl).2,(bound (t+h) (by linarith)).1,
    (bound (t+h+h) (by linarith)).2]

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
