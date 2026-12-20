import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonPhase

/-! # Dilation and overlap on a complete first-entry window

The spatial volume and the time interval appear once on each trace leg.
The logarithmic factor belongs to the existing Wilson normalization.
No spatial symmetry of the gauge field is inferred from an alphabet size.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
open scoped InnerProductSpace Classical
noncomputable section
variable {ρ : Measure ℝ} {j n : ℕ}

def legVolume (r : ℝ) := r^3 * r * Real.log r⁻¹

theorem leg_normalization (r : ℝ) : zoomWeight r = legVolume r ^ 2 := by
  unfold zoomWeight legVolume
  ring

theorem leg_mass (cut : HasEnergyCutoffs ρ) (n : ℕ) :
    tilt ρ n = legVolume (radius n)^2 *
      ‖traceState cut (half_pos (radius_positive n))‖^2 := by
  rw [tilt,leg_normalization,traceState_norm,add_halves]

def windowRoom (j n : ℕ) :=
  Real.log (zoomWeight (radius j)) - Real.log (zoomWeight (radius n)) -
    threshold j * (radius j - radius n)

theorem room_step (fit : radius j ≤ traceRadius) (le : j ≤ n) :
    windowRoom j n + 6*((n:ℝ)-j)*tick n ≤ windowRoom j (n+1) := by
  have span := (threshold_span fit le).1
  have lower : threshold n * tick n ≤ clockPrice n := by
    rw [threshold,tick_eq,← mul_assoc,div_mul_cancel₀ _ (radius_positive n).ne']
    exact clock_lower ((radius_anti le).trans fit)
  have paid := (mul_le_mul_of_nonneg_right span (tick_pos n).le).trans lower
  unfold windowRoom
  unfold clockPrice at paid
  simp only [tick] at paid ⊢
  linarith only [paid]

/-- The room grows quadratically in the number of intervening levels,
with the tick at the far end of the window as the common lower weight. -/
theorem room_lower (fit : radius j ≤ traceRadius) (le : j ≤ n) :
    3*((n:ℝ)-j)*((n:ℝ)-j-1)*tick n ≤ windowRoom j n := by
  induction n,le using Nat.le_induction with
  | base => simp [windowRoom]
  | succ n le ih =>
    have nn : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast le)
    have cost := mul_le_mul_of_nonneg_left (adjacent_ticks n).1
      (by positivity : 0 ≤ 3*((n:ℝ)-j+1)*((n:ℝ)-j))
    push_cast
    linarith only [cost,ih,room_step fit le]

def logOverlapLoss (ρ : Measure ℝ) (j n : ℕ) :=
  Real.log (energyRead ρ (radius j)) + Real.log (energyRead ρ (radius n)) -
    2 * Real.log (energyRead ρ (radius j / 2 + radius n / 2))

theorem overlap_gram (cut : HasEnergyCutoffs ρ) (j n : ℕ) :
    let x := traceState cut (half_pos (radius_positive j))
    let y := traceState cut (half_pos (radius_positive n))
    logOverlapLoss ρ j n =
      Real.log (‖x‖^2) + Real.log (‖y‖^2) - 2 * Real.log (⟪x,y⟫_ℂ).re := by
  dsimp only
  rw [traceState_norm,traceState_norm,traceState_gram,add_halves,add_halves,Complex.ofReal_re]
  rfl

theorem overlap_nonneg (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (j n : ℕ) : 0 ≤ logOverlapLoss ρ j n := by
  have p := add_pos (half_pos (radius_positive j)) (half_pos (radius_positive n))
  unfold logOverlapLoss
  linarith only [tangent cut hn nz p (radius_positive j),tangent cut hn nz p (radius_positive n)]

/-- Exact centered exponential remainder at the fine end. -/
def bend (ρ : Measure ℝ) (j n : ℕ) :=
  Real.log (energyRead ρ (radius j)) - Real.log (energyRead ρ (radius n)) +
    (radius j - radius n) * mean ρ (radius n)

theorem overlap_le_bend (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (j n : ℕ) : logOverlapLoss ρ j n ≤ bend ρ j n := by
  have p := add_pos (half_pos (radius_positive j)) (half_pos (radius_positive n))
  unfold logOverlapLoss bend
  linarith only [tangent cut hn nz (radius_positive n) p]

def logDrop (ρ : Measure ℝ) (j n : ℕ) := Real.log (tilt ρ j) - Real.log (tilt ρ n)

theorem window_identity (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0)
    (fit : radius j ≤ traceRadius) (le : j ≤ n) :
    windowRoom j n + bend ρ j n - logDrop ρ j n =
      (radius j - radius n) * (mean ρ (radius n) - threshold j) := by
  unfold logDrop tilt windowRoom bend
  rw [Real.log_mul (zoomWeight_pos (radius_positive j) (fit.trans_lt radius_lt)).ne'
      (read_pos cut nz (radius_positive j)).ne',
    Real.log_mul (zoomWeight_pos (radius_positive n) ((radius_anti le).trans_lt
      (fit.trans_lt radius_lt))).ne' (read_pos cut nz (radius_positive n)).ne']
  ring

theorem exposed_phase (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (fit : radius j ≤ traceRadius) (le : j ≤ n)
    (kept : tilt ρ j < Real.exp (windowRoom j n + logOverlapLoss ρ j n) * tilt ρ n) :
    ∃ v > 0, v * threshold j * energyRead ρ (radius n) < phaseRead ρ (radius n) v := by
  have nz : ρ ≠ 0 := by
    intro z
    simp [z,tilt,energyRead] at kept
  have h := Real.log_lt_log (tilt_pos cut nz fit) kept
  rw [Real.log_mul (Real.exp_pos _).ne'
    (tilt_pos cut nz ((radius_anti le).trans fit)).ne',Real.log_exp] at h
  have pos : 0 < windowRoom j n + bend ρ j n - logDrop ρ j n := by
    unfold logDrop
    linarith only [h,overlap_le_bend cut hn nz j n]
  rw [window_identity cut nz fit le] at pos
  have strict := sub_pos.mp (pos_of_mul_pos_right pos (sub_nonneg.mpr (radius_anti le)))
  apply (phase_iff cut hn (radius_positive _)).mpr
  exact (lt_div_iff₀ (read_pos cut nz (radius_positive n))).mp strict

/-- Cancelling the coarse read gives exactly the midpoint secant.
The overlap term must not be charged a second time. -/
theorem midpoint_identity (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0)
    (fit : radius j ≤ traceRadius) (le : j ≤ n) :
    windowRoom j n + logOverlapLoss ρ j n - logDrop ρ j n =
      2 * (Real.log (energyRead ρ (radius n)) -
        Real.log (energyRead ρ (radius j / 2 + radius n / 2))) -
      threshold j * (radius j - radius n) := by
  have h := window_identity cut nz fit le
  unfold logOverlapLoss
  unfold bend at h
  linarith only [h]

/-- Where the phase test fails, the entire loss has to appear in
the normalized squared norms, even after the midpoint correction. -/
theorem loss_of_miss (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (fit : radius j ≤ traceRadius) (le : j ≤ n)
    (miss : ¬ ∃ v > 0, v * threshold j * energyRead ρ (radius n) <
      phaseRead ρ (radius n) v) :
    3*((n:ℝ)-j)*((n:ℝ)-j-1)*tick n + logOverlapLoss ρ j n ≤ logDrop ρ j n := by
  have e := le_of_not_gt fun h => miss (exposed_phase cut hn fit le h)
  have z := Real.log_le_log (mul_pos (Real.exp_pos _)
    (tilt_pos cut nz ((radius_anti le).trans fit))) e
  rw [Real.log_mul (Real.exp_pos _).ne'
    (tilt_pos cut nz ((radius_anti le).trans fit)).ne',Real.log_exp] at z
  unfold logDrop
  linarith only [room_lower fit le,z]

namespace Forest
variable {P : Target} {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}
variable (F : Forest P) (b : Fin F.roots) (clock : Clock)

/-- A finite initial segment of positive releases eventually covers
the entire reciprocal address at those ranks, on every later cut. -/
theorem rank_floor (i L : ℕ)
    (openings : ∀ d < L, 0 < F.released b clock d) :
    ∀ᶠ k in atTop, L ≤ F.rankAt b clock i k := by
  have low (d : ℕ) (h : d ∈ Finset.range L) :
      ∀ᶠ k in atTop, radius (i+k) ≤ F.released b clock d := by
    filter_upwards [radius_small.eventually
      (gt_mem_nhds (openings d (Finset.mem_range.mp h)))] with k small
    exact (radius_anti (Nat.le_add_left k i)).trans small.le
  filter_upwards [(eventually_ge_atTop L).and
    ((eventually_all_finset (Finset.range L)).mpr low)] with k h
  let ex : ∃ d : ℕ, k < d ∨ F.released b clock d < radius (i+k) :=
    ⟨k+1,Or.inl (Nat.lt_succ_self _)⟩
  change L ≤ Nat.find ex
  by_contra! lt
  exact ((Nat.find_spec ex).resolve_left (lt.le.trans h.1).not_gt).not_ge
    (h.2 _ (Finset.mem_range.mpr lt))

theorem window_length (i L : ℕ)
    (openings : ∀ d < L+2, 0 < F.released b clock d) :
    ∀ᶠ k in atTop, i+(k-F.rankAt b clock i k)+1+L ≤ i+(k-1) := by
  filter_upwards [F.rank_floor b clock i (L+2) openings,eventually_ge_atTop (L+2)]
    with k bound big
  omega

theorem window_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (initial : traceRadius ≤ F.released b clock 0)
    (windows : ∀ᶠ k in atTop, F.fresh b clock i k →
      let j := i+(k-F.rankAt b clock i k)+1
      let n := i+(k-1)
      j ≤ n ∧ tilt S.spectrum j <
        Real.exp (windowRoom j n + logOverlapLoss S.spectrum j n) * tilt S.spectrum n) :
    Starts g slope m o i ∧
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  apply F.real_time_transfer b clock hg hs C fit initial
  obtain ⟨cut,hn,_⟩ := S.pair.spectral
  filter_upwards [windows] with k ok fresh
  obtain ⟨le,kept⟩ := ok fresh
  exact exposed_phase cut hn
    ((radius_anti (show i ≤ i+(k-F.rankAt b clock i k)+1 by omega)).trans fit) le kept

end Forest
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
