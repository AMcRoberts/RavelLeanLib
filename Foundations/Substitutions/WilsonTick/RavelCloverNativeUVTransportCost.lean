import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVLawCover

/-! # The normalization carried by a common descendant

All branches are integrated on the finest tilted probability law.
The common subdensity and its mass are explicit. The transfer cost
can be compared to the clock before introducing a derivative.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set Doeblin
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {i j n : ℕ}

def common (n i : ℕ) (E : ℝ) := Real.exp ((radius n-radius i)*max E 0)
def retainedMass (ρ : Measure ℝ) (i n : ℕ) := ∫ E, common n i E ∂prob ρ n
def clockMass (i n : ℕ) := zoomWeight (radius n)/zoomWeight (radius i)

theorem common_owned (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0)
    (ij : i ≤ j) (jn : j ≤ n) (E : ℝ) :
    common n i E ≤ branch ρ n j E := by
  obtain ⟨cut,_,_,_,read,_⟩ := R
  have h := (limit_order L hs (radius_positive n) (radius_anti jn)).2
  rw [read _ (radius_positive j),read _ (radius_positive n)] at h
  have e := (one_le_div (read_pos cut nz (radius_positive j))).mpr h
  exact (shared_reference (n := n) ij E).trans (le_mul_of_one_le_left (Real.exp_pos _).le e)

theorem retained_exact (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) (nz : ρ ≠ 0)
    (i n : ℕ) :
    retainedMass ρ i n = energyRead ρ (radius i) / energyRead ρ (radius n) := by
  have b := branch_mass cut hn nz n i
  unfold branch at b
  rw [integral_const_mul] at b
  have p := read_pos cut nz (radius_positive n)
  have q := read_pos cut nz (radius_positive i)
  change _ * retainedMass ρ i n = _ at b
  field_simp at b ⊢
  linarith only [b]

theorem common_composes (i j n : ℕ) (E : ℝ) :
    common n i E = common n j E * common j i E := by
  rw [common,common,common,← Real.exp_add]
  ring_nf

theorem mass_composes (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) (nz : ρ ≠ 0)
    (i j n : ℕ) :
    retainedMass ρ i n = retainedMass ρ i j * retainedMass ρ j n := by
  simp_rw [retained_exact cut hn nz]
  have p := read_pos cut nz (radius_positive j)
  rw [div_mul_div_cancel₀ p.ne']

theorem reaches_iff (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0)
    (fit : radius i ≤ traceRadius) :
    Match G i ↔ retainedMass ρ i (i+1) ≤ clockMass i (i+1) := by
  obtain ⟨cut,hn,_,_,eq,_⟩ := R
  have p := read_pos cut nz (radius_positive i)
  have q := read_pos cut nz (radius_positive (i+1))
  rw [Match,eq _ (radius_positive i),eq _ (radius_positive (i+1)),and_iff_right p,
    retained_exact cut hn nz,clockMass,div_le_div_iff₀ q
      (zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)),mul_comm (energyRead _ _)]

theorem retained_floor
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0)
    (fit : radius i ≤ traceRadius) (le : i ≤ n)
    (no : ∀ j, i ≤ j → j < n → ¬ Match G j) :
    clockMass i n ≤ retainedMass ρ i n := by
  obtain ⟨cut,hn,_,_,eq,_⟩ := R
  have p (j) : 0 < G (radius j) := by
    rw [eq _ (radius_positive j)]
    exact read_pos cut nz (radius_positive _)
  have h := falling no p le_rfl le
  rw [eq _ (radius_positive i),eq _ (radius_positive n)] at h
  rw [clockMass,retained_exact cut hn nz,div_le_div_iff₀
    (zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)) (read_pos cut nz (radius_positive n))]
  exact h.trans_eq (mul_comm _ _)

theorem log_payment (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (fit : radius i ≤ traceRadius) :
    Real.log (clockMass i (i+1)) - Real.log (retainedMass ρ i (i+1)) =
      signed ρ i + reserve ρ i := by
  have ip := (zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)).ne'
  have jp := (zoomWeight_pos (radius_positive (i+1))
    ((radius_anti (Nat.le_succ i)).trans_lt (fit.trans_lt radius_lt))).ne'
  have p := (read_pos cut nz (radius_positive i)).ne'
  have q := (read_pos cut nz (radius_positive (i+1))).ne'
  rw [clockMass,retained_exact cut hn nz,Real.log_div jp ip,Real.log_div p q,
    reserve,tilt,tilt,Real.log_mul jp q,Real.log_mul ip p]
  ring

/-- Only the part of the retained mass exceeding the geometric clock
is charged. On a favorable step this price is zero. -/
def excess (ρ : Measure ℝ) (i : ℕ) :=
  max 0 (Real.log (retainedMass ρ i (i+1)) - Real.log (clockMass i (i+1)))

theorem paid_positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0) (fit : radius i ≤ traceRadius)
    (pay : Summable (fun j => excess ρ (i+j))) :
    ∃ A : ℝ, UVRead G A ∧
      0 < tilt ρ i * Real.exp (-(∑' j, excess ρ (i+j))) ∧
      tilt ρ i * Real.exp (-(∑' j, excess ρ (i+j))) ≤ A := by
  obtain ⟨cut,hn,_,_,read,cap,_⟩ := R
  let D := ∑' j, excess ρ (i+j)
  let cost (k : ℕ) := ∑ j ∈ Finset.range k, excess ρ (i+j)
  let balance (k : ℕ) := Real.log (tilt ρ (i+k)) + cost k
  have mono : Monotone balance := by
    apply monotone_nat_of_le_succ
    intro k
    have h := log_payment cut hn nz ((radius_anti (Nat.le_add_right i k)).trans fit)
    unfold reserve at h
    have d : Real.log (retainedMass ρ (i+k) (i+k+1)) - Real.log (clockMass (i+k) (i+k+1)) ≤
        excess ρ (i+k) := le_max_right _ _
    unfold balance cost
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    linarith only [h,d]
  have cap' (k) : balance k ≤ D := by
    have sm := (radius_anti (Nat.le_add_right i k)).trans fit
    have p := Real.log_nonpos (tilt_pos cut nz sm).le (cap _ (radius_positive _) sm)
    exact (add_le_of_nonpos_left p).trans (pay.sum_le_tsum _ (fun _ _ => le_max_left _ _))
  have bd : BddAbove (range balance) :=
    ⟨D,by rintro _ ⟨k,rfl⟩; exact cap' k⟩
  let M := ⨆ k, balance k
  have conv : Tendsto balance atTop (𝓝 M) := tendsto_atTop_ciSup mono bd
  have p := tilt_pos cut nz fit
  refine ⟨Real.exp (M-D),(all_times hg hs L).mpr ?_,mul_pos p (Real.exp_pos _),?_⟩
  · apply (tendsto_add_atTop_iff_nat i).mp
    refine ((Real.continuous_exp.tendsto _).comp
      (conv.sub pay.hasSum.tendsto_sum_nat)).congr fun k => ?_
    simp only [Function.comp_apply,balance,cost,add_sub_cancel_right]
    rw [Real.exp_log (tilt_pos cut nz ((radius_anti (Nat.le_add_right i k)).trans fit)),
      Nat.add_comm i k,tilt,read _ (radius_positive _)]
  have s : Real.log (tilt ρ i) ≤ M := by
    simpa only [balance,cost,Finset.range_zero,Finset.sum_empty,add_zero,Nat.add_zero] using
      (le_ciSup bd 0 : balance 0 ≤ M)
  rw [sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp p).mp s) (Real.exp_pos _).le

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.paid_positive
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.common_owned

