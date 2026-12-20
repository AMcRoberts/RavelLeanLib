import Foundations.Substitutions.WilsonTick.RavelPeakCutSignal
import Foundations.Substitutions.WilsonTick.RavelWilsonTraceScale

/-! # Removing opposite energy collars on a common spectral measure -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Set
noncomputable section

def lowRead (μ : Measure ℝ) (R t : ℝ) := ∫ E in Iic R, Real.exp (-t * E) ∂μ
def highRead (μ : Measure ℝ) (R t : ℝ) := ∫ E in Ioi R, Real.exp (-t * E) ∂μ

theorem split_read {μ : Measure ℝ} (cut : HasEnergyCutoffs μ) (R : ℝ)
    {t : ℝ} (ht : 0 < t) : lowRead μ R t + highRead μ R t = energyRead μ t := by
  simpa only [compl_Iic,lowRead,highRead,energyRead] using
    integral_add_compl measurableSet_Iic (energyRead_integrable cut ht) (s := Iic R)

theorem low_read_price {μ : Measure ℝ} (cut : HasEnergyCutoffs μ) (hn : μ (Iio 0) = 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (R : ℝ) :
    lowRead μ R t ≤ Real.exp (s*R) * energyRead μ s := by
  have a := (energyRead_integrable cut hs).const_mul (Real.exp (s*R))
  unfold energyRead
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := Iic R) a
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  apply integral_mono_ae (energyRead_integrable cut ht).integrableOn a.integrableOn
  have pos : ∀ᵐ E : ℝ ∂μ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  filter_upwards [ae_restrict_of_ae pos,ae_restrict_mem measurableSet_Iic] with E he le
  change E ≤ R at le
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem high_read_price {μ : Measure ℝ} (cut : HasEnergyCutoffs μ)
    {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) (R : ℝ) :
    highRead μ R t ≤ Real.exp (-(t-s)*R) * energyRead μ s := by
  have a := (energyRead_integrable cut hs).const_mul (Real.exp (-(t-s)*R))
  unfold energyRead
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := Ioi R) a
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  apply setIntegral_mono_on (energyRead_integrable cut (hs.trans_le ht)).integrableOn
    a.integrableOn measurableSet_Ioi
  intro E he
  change R < E at he
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

variable {μ : ℕ → Measure ℝ} {R s t w : ℕ → ℝ}

theorem physical_high_vanish (cut : ∀ i, HasEnergyCutoffs (μ i))
    (hs : ∀ᶠ i in atTop, 0 < s i ∧ s i ≤ t i)
    (far : Tendsto (fun i => (t i-s i)*R i) atTop atTop)
    {C : ℝ} (cap : ∀ᶠ i in atTop, energyRead (μ i) (s i) ≤ C) :
    Tendsto (fun i => highRead (μ i) (R i) (t i)) atTop (𝓝 0) := by
  have z := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp far)).mul_const C
  rw [zero_mul] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => integral_nonneg fun _ => Real.exp_nonneg _) ?_
  filter_upwards [hs,cap] with i hi ci
  apply (high_read_price (cut i) hi.1 hi.2 (R i)).trans
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left ci (Real.exp_pos _).le

theorem zoom_low_vanish (cut : ∀ i, HasEnergyCutoffs (μ i)) (hn : ∀ i, μ i (Iio 0) = 0)
    (hw : ∀ᶠ i in atTop, 0 ≤ w i) (ht : ∀ᶠ i in atTop, 0 < t i)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℝ, ∃ b < ε,
      (∀ᶠ i in atTop, 0 < u i) ∧ Tendsto (fun i => u i*R i) atTop (𝓝 0) ∧
      Tendsto (fun i => w i * energyRead (μ i) (u i)) atTop (𝓝 b)) :
    Tendsto (fun i => w i * lowRead (μ i) (R i) (t i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨u,b,hb,hu,hz,lim⟩ := thin ε he
  have small := ((Real.continuous_exp.tendsto _).comp hz).mul lim
  rw [Real.exp_zero,one_mul] at small
  filter_upwards [hw,ht,hu,small.eventually (gt_mem_nhds hb)] with i wi ti ui bound
  have n : 0 ≤ lowRead (μ i) (R i) (t i) := integral_nonneg fun _ => Real.exp_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg wi n)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (low_read_price (cut i) (hn i) ui ti (R i)) wi)
  rw [mul_left_comm]
  exact bound

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.physical_high_vanish
#print axioms Foundations.Substitutions.WilsonTick.zoom_low_vanish
