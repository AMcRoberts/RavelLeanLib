import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRunning

/-! # From a local match to the full Wilson refinement

A comparison at one pair of radii transports to every smaller radius.
The loss is controlled by the fractional separation of the indices.
The proof uses the same spectral measure on the complete interval.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {C : ℝ} {j k n : ℕ}

/-- A finite comparison of two physical readings. No differentiated
observable or ultraviolet coefficient occurs in this condition. -/
def Match (G : ℝ → ℝ) (j : ℕ) :=
  0 < G (radius j) ∧ zoomWeight (radius j)*G (radius j) ≤
    zoomWeight (radius (j+1))*G (radius (j+1))

def lag (j n : ℕ) := 1-radius n / radius j
def targetMean (j : ℕ) := 8 - 2*(depth j)⁻¹

theorem depth_mono (h : j ≤ n) : depth j ≤ depth n :=
  Real.log_le_log (inv_pos.mpr (radius_positive j)) (inv_anti₀ (radius_positive n) (radius_anti h))

theorem lag_eq (j n : ℕ) : lag j n = ((n:ℝ)-j)*radius n := by
  unfold lag radius
  field_simp
  ring

theorem lag_nn (h : j ≤ n) : 0 ≤ lag j n := by
  rw [lag_eq]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (radius_positive n).le

theorem depth_price (fit : radius j ≤ traceRadius) (h : j ≤ n) :
    targetMean n - 10*lag j n ≤ (radius n / radius j)*targetMean j := by
  let q := radius n/radius j
  have qp : 0 < q := div_pos (radius_positive _) (radius_positive _)
  have qm : q ≤ 1 := (div_le_one (radius_positive _)).mpr (radius_anti h)
  have a := depth_one fit
  have b := depth_mono h
  have ap := zero_lt_one.trans_le a
  have bp := ap.trans_le b
  have sub : (depth j)⁻¹ - (depth n)⁻¹ ≤ depth n-depth j := by
    have eq : (depth j)⁻¹ - (depth n)⁻¹ = (depth n-depth j)/(depth j*depth n) := by
      field_simp
    rw [eq]
    exact div_le_self (sub_nonneg.mpr b) (one_le_mul_of_one_le_of_one_le a (a.trans b))
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr qp)
  have ld : Real.log q⁻¹ = depth n - depth j := by
    unfold q depth
    rw [Real.log_inv,Real.log_div (radius_positive n).ne' (radius_positive j).ne',
      Real.log_inv,Real.log_inv]
    ring
  rw [ld] at l
  have cost := mul_le_mul_of_nonneg_left (sub.trans l) qp.le
  have nn := mul_nonneg (sub_nonneg.mpr qm) (inv_pos.mpr bp).le
  change 8 - 2*(depth n)⁻¹ - 10*(1-q) ≤ q * (8-2*(depth j)⁻¹)
  linarith only [cost,nn,mul_inv_cancel₀ qp.ne']

theorem clock_lower (fit : radius j ≤ traceRadius) :
    targetMean j * radius (j+1) ≤ clockPrice j := by
  have a := depth_one fit
  have ap := zero_lt_one.trans_le a
  have bp := ap.trans_le (depth_mono (Nat.le_succ j))
  have l := Real.log_le_sub_one_of_pos (div_pos bp ap)
  rw [Real.log_div bp.ne' ap.ne',div_eq_mul_inv] at l
  have nn : 0 ≤ targetMean j := by
    unfold targetMean
    linarith [inv_le_one_of_one_le₀ a]
  rw [clock_eq fit]
  apply (mul_le_mul_of_nonneg_left (depth_step j).1 nn).trans
  unfold targetMean
  linarith only [l,mul_inv_cancel₀ ap.ne']

theorem match_slope (R : CloverSplit.Represents G ρ) (fit : radius j ≤ traceRadius)
    (win : Match G j) :
    ρ ≠ 0 ∧ targetMean j ≤ radius j * mean ρ (radius (j+1)) := by
  obtain ⟨cut,hn,_,_,eq,_⟩ := R
  obtain ⟨p,step⟩ := win
  have jp := radius_positive j
  have sp := radius_positive (j+1)
  rw [eq _ jp] at p
  have nz : ρ ≠ 0 := by
    intro z
    rw [z,energyRead,integral_zero_measure] at p
    exact lt_irrefl _ p
  have fit' := (radius_anti (Nat.le_succ j)).trans fit
  rw [eq _ jp,eq _ sp] at step
  have b := Real.log_le_log (mul_pos (zoomWeight_pos jp (fit.trans_lt radius_lt)) p) step
  rw [Real.log_mul (zoomWeight_pos jp (fit.trans_lt radius_lt)).ne' p.ne',
    Real.log_mul (zoomWeight_pos sp (fit'.trans_lt radius_lt)).ne' (read_pos cut nz sp).ne'] at b
  have e : radius j-radius (j+1) = radius j*radius (j+1) := by
    unfold radius
    push_cast
    field_simp
    ring
  have high : clockPrice j ≤ (radius j-radius (j+1))*mean ρ (radius (j+1)) := by
    unfold clockPrice
    linarith only [b,tangent cut hn nz sp jp]
  rw [e] at high
  exact ⟨nz,le_of_mul_le_mul_right ((clock_lower fit).trans
    (high.trans_eq (by ring : radius j*radius (j+1)*mean ρ (radius (j+1)) =
      radius j*mean ρ (radius (j+1))*radius (j+1)))) sp⟩

theorem propagate (R : CloverSplit.Represents G ρ) (fit : radius j ≤ traceRadius)
    (win : Match G j) (later : j < n) :
    targetMean n - 10*lag j n ≤ scaledMean ρ n := by
  obtain ⟨nz,high⟩ := match_slope R fit win
  obtain ⟨cut,hn,_⟩ := R
  have mono := mean_order cut hn nz (radius_positive n) (radius_anti (show j+1 ≤ n from later))
  have jp := radius_positive j
  have np := radius_positive n
  refine (depth_price fit later.le).trans ?_
  have e := mul_le_mul_of_nonneg_left high (div_pos np jp).le
  rw [← mul_assoc,div_mul_cancel₀ _ jp.ne'] at e
  exact e.trans (mul_le_mul_of_nonneg_left mono np.le)

/-- The search radius grows with the level. A fixed delay is a special case. -/
def Covered (G : ℝ → ℝ) (C : ℝ) (n : ℕ) :=
  ∃ j < n, radius j ≤ traceRadius ∧ Match G j ∧ lag j n * depth n ^ 2 ≤ C

theorem covered_positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (cp : 0 ≤ C) {i : ℕ} (fit : radius i ≤ traceRadius)
    (cover : ∀ n ≥ i, Covered G C n) :
    ∃ A : ℝ, UVRead G A ∧ 0 < tilt ρ i * Real.exp (-fund (10*C) i) ∧
      tilt ρ i * Real.exp (-fund (10*C) i) ≤ A := by
  apply running_positive hg hs L R (by positivity) fit
  intro n hi
  obtain ⟨j,lt,valid,win,b⟩ := cover n hi
  have dp := zero_lt_one.trans_le (depth_one ((radius_anti hi).trans fit))
  have small : lag j n ≤ C*(depth n)⁻¹ ^ 2 := by
    rw [inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr b
  have p := propagate R valid win lt
  unfold targetMean at p
  linarith only [small,p]

theorem fixed_delay {K : ℕ} (lt : j < n) (soon : n ≤ j+K) :
    lag j n * depth n ^ 2 ≤ 4*(K:ℝ) := by
  have np := radius_positive n
  have sm : radius n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have l : 0 ≤ depth n := Real.log_nonneg (one_le_inv₀ np |>.mpr sm)
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr np))
  have e : depth n = 2*Real.log (Real.sqrt (radius n))⁻¹ := by
    unfold depth
    rw [← show (Real.sqrt (radius n))^2 = radius n from Real.sq_sqrt np.le,
      Real.log_inv,Real.log_pow]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _),Real.log_inv]
    push_cast
    ring
  have b : depth n ≤ 2*(Real.sqrt (radius n))⁻¹ := by linarith only [a,e]
  have r := pow_le_pow_left₀ l b 2
  rw [mul_pow,inv_pow,Real.sq_sqrt np.le] at r
  have price : radius n * depth n ^ 2 ≤ 4 := by
    apply (mul_le_mul_of_nonneg_left r np.le).trans
    exact le_of_eq (by field_simp; norm_num)
  rw [lag_eq,mul_assoc]
  have h : (n:ℝ) ≤ j+K := by exact_mod_cast soon
  have z : (j:ℝ) ≤ n := by exact_mod_cast lt.le
  exact (mul_le_mul_of_nonneg_left price (sub_nonneg.mpr z)).trans (by linarith)

theorem bounded_delay_positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {K i : ℕ} (fit : radius i ≤ traceRadius)
    (early : ∀ n ≥ i, ∃ j < n, n ≤ j+K ∧ radius j ≤ traceRadius ∧ Match G j) :
    ∃ A : ℝ, UVRead G A ∧ 0 < tilt ρ i * Real.exp (-fund (10*(4*K)) i) ∧
      tilt ρ i * Real.exp (-fund (10*(4*K)) i) ≤ A := by
  apply covered_positive hg hs L R (by positivity) fit
  intro n hi
  obtain ⟨j,lt,soon,valid,win⟩ := early n hi
  exact ⟨j,lt,valid,win,fixed_delay lt soon⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.bounded_delay_positive
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.covered_positive

