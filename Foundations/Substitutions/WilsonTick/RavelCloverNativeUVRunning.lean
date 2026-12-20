import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVReserve

/-! # Precision of the one-sided Wilson moment comparison

The inverse logarithm pays the entire accumulated cost of an adverse
second-order term. No rate is imposed on favorable terms.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {C : ℝ}

def depth (i : ℕ) := Real.log (radius i)⁻¹
def fund (C : ℝ) (i : ℕ) := 8*radius i + (2+2*C)*(depth i)⁻¹
def scaledMean (ρ : Measure ℝ) (i : ℕ) := radius i * mean ρ (radius i)

theorem depth_one {i : ℕ} (fit : radius i ≤ traceRadius) : 1 ≤ depth i := by
  have a := Real.log_le_log (inv_pos.mpr radius_pos) (inv_anti₀ (radius_positive i) fit)
  rw [Real.log_inv,traceRadius,Real.log_exp,neg_neg] at a
  exact a

theorem depth_step (i : ℕ) :
    radius (i+1) ≤ depth (i+1) - depth i ∧ depth (i+1) - depth i ≤ radius i := by
  have up : 0 < (i:ℝ)+1 := by positivity
  have vp : 0 < (i:ℝ)+1+1 := by positivity
  have l := Real.log_le_sub_one_of_pos (div_pos up vp)
  have u := Real.log_le_sub_one_of_pos (div_pos vp up)
  rw [Real.log_div up.ne' vp.ne'] at l
  rw [Real.log_div vp.ne' up.ne'] at u
  unfold depth radius
  simp only [inv_inv,Nat.cast_add,Nat.cast_one]
  rw [show ((i:ℝ)+1)/((i:ℝ)+1+1)=1-((i:ℝ)+1+1)⁻¹ by field_simp; ring] at l
  rw [show ((i:ℝ)+1+1)/((i:ℝ)+1)=1+((i:ℝ)+1)⁻¹ by field_simp] at u
  constructor <;> linarith

theorem clock_eq {i : ℕ} (fit : radius i ≤ traceRadius) :
    clockPrice i = 8*(depth (i+1)-depth i) -
      2*(Real.log (depth (i+1))-Real.log (depth i)) := by
  have e (n : ℕ) (h : radius n ≤ traceRadius) :
      Real.log (zoomWeight (radius n)) = -8*depth n + 2*Real.log (depth n) := by
    have a : 0 < depth n := zero_lt_one.trans_le (depth_one h)
    change Real.log (radius n ^ 8 * depth n ^ 2) = _
    rw [Real.log_mul (pow_pos (radius_positive n) 8).ne' (pow_pos a 2).ne',
      Real.log_pow,Real.log_pow]
    unfold depth
    rw [Real.log_inv]
    push_cast
    ring
  rw [clockPrice,e i fit,e _ ((radius_anti (Nat.le_succ i)).trans fit)]
  ring

theorem clock_upper {i : ℕ} (fit : radius i ≤ traceRadius) :
    clockPrice i ≤ (8-2*(depth (i+1))⁻¹)*radius i := by
  have b := depth_one ((radius_anti (Nat.le_succ i)).trans fit)
  have ap := zero_lt_one.trans_le (depth_one fit)
  have bp := zero_lt_one.trans_le b
  have l := Real.log_le_sub_one_of_pos (div_pos ap bp)
  rw [Real.log_div ap.ne' bp.ne',div_eq_mul_inv] at l
  have q : 0 ≤ 8-2*(depth (i+1))⁻¹ := by linarith [inv_le_one_of_one_le₀ b]
  rw [clock_eq fit]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth_step i).2 q)
  linarith only [l,mul_inv_cancel₀ bp.ne']

theorem inverse_step {i : ℕ} (fit : radius i ≤ traceRadius) :
    radius (i+1) * (depth i)⁻¹ ^2 ≤ 2*((depth i)⁻¹ - (depth (i+1))⁻¹) := by
  have a := depth_one fit
  have ap := zero_lt_one.trans_le a
  have bp := zero_lt_one.trans_le (depth_one ((radius_anti (Nat.le_succ i)).trans fit))
  obtain ⟨lo,hi⟩ := depth_step i
  have b : depth (i+1) ≤ 2*depth i := by linarith [radius_lt]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right b (radius_positive (i+1)).le,
    mul_le_mul_of_nonneg_left lo ap.le]

theorem shortfall_paid {i : ℕ} (fit : radius i ≤ traceRadius) (cp : 0 ≤ C)
    (floor : 8 - 2*(depth i)⁻¹ - C*(depth i)⁻¹ ^2 ≤ scaledMean ρ i) :
    shortfall ρ i ≤ fund C i - fund C (i+1) := by
  have q := inverse_step fit
  have p := radius_positive (i+1)
  have le := radius_anti (Nat.le_succ i)
  have dec : 0 ≤ (depth i)⁻¹ - (depth (i+1))⁻¹ := by
    linarith only [q,mul_nonneg p.le (sq_nonneg ((depth i)⁻¹))]
  have eq : radius i-radius (i+1)=radius (i+1)*radius i := by
    unfold radius
    push_cast
    field_simp
    ring
  have bp := zero_lt_one.trans_le (depth_one (le.trans fit))
  rw [shortfall, fund, fund]
  apply max_le
  · linarith only [le,dec,mul_nonneg cp dec]
  rw [eq,mul_assoc]
  unfold scaledMean at floor
  linarith only [clock_upper fit,mul_le_mul_of_nonneg_left floor p.le,
    mul_le_mul_of_nonneg_left q cp,
    mul_nonneg (inv_pos.mpr bp).le (sub_nonneg.mpr le),
    mul_le_of_le_one_left dec (le.trans (fit.trans radius_lt.le))]

theorem running_positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (cp : 0 ≤ C) {i : ℕ} (fit : radius i ≤ traceRadius)
    (floor : ∀ n ≥ i, 8 - 2*(depth n)⁻¹ - C*(depth n)⁻¹ ^2 ≤ scaledMean ρ n) :
    ∃ A : ℝ, UVRead G A ∧ 0 < tilt ρ i * Real.exp (-fund C i) ∧
      tilt ρ i * Real.exp (-fund C i) ≤ A := by
  have price (k) : (∑ j ∈ Finset.range k, shortfall ρ (i+j)) ≤ fund C i := by
    have e (j) := shortfall_paid ((radius_anti (Nat.le_add_right i j)).trans fit) cp
      (floor (i+j) (Nat.le_add_right i j))
    have h := Finset.sum_le_sum (s := Finset.range k) (fun j _ => e j)
    simp only [Nat.add_assoc] at h
    have z := Finset.sum_range_sub' (fun j => fund C (i+j)) k
    rw [z,Nat.add_zero] at h
    have d := zero_lt_one.trans_le (depth_one ((radius_anti (Nat.le_add_right i k)).trans fit))
    exact h.trans (sub_le_self _ (by unfold fund; have := radius_positive (i+k); positivity))
  have h := summable_of_sum_range_le (fun j => show 0 ≤ shortfall ρ (i+j) from le_max_left _ _) price
  have b := le_of_tendsto h.hasSum.tendsto_sum_nat (Eventually.of_forall price)
  obtain ⟨A,_,law,pos,lo⟩ := positive_of_shortfall hg hs L R fit h
  have tp := pos_of_mul_pos_left pos (Real.exp_pos _).le
  exact ⟨A,law,mul_pos tp (Real.exp_pos _),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg b)) tp.le).trans lo⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.running_positive

