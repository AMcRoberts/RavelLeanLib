import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingSurvivors

/-! # Summing the original Wilson first-passage displacements

The payment edge is taken from the original visibility and exponential
inequalities. No auxiliary substitution depth is used as an elapsed time.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
open Survivor ReCut
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ} {ν : History.Law}

namespace PassageSeries

/-- The exit edge is determined uniquely, so its whole duration can
be paid at that occurrence without changing the infinite price. -/
theorem ordered_exit (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {e : ℕ → ℕ} (ex : ∀ j, j ∈ exits C.law i (e j)) :
    Monotone e := by
  intro j k jk
  by_contra! backwards
  have hit := (exits_iff.mp (ex k)).2
  have born := (free_iff.mp (Finset.mem_sdiff.mp (ex k)).1).1
  have same : k + (e k + 1 - k) = e k + 1 := by omega
  have prev := earlier C fit jk (show caught C.law i k (k+(e k+1-k)) by rwa [same])
  rw [same] at prev
  exact (exits_iff.mp (ex j)).1 (carry backwards prev)

def delay (e : ℕ → ℕ) (j : ℕ) := e j + 1 - j

theorem duration_exact {e : ℕ → ℕ} (ex : ∀ j, j ∈ exits ν i (e j)) (j : ℕ) :
    duration ν i j = (delay e j : ℝ) * radius (i+j) * radius (i+e j+1) := by
  have born := (free_iff.mp (Finset.mem_sdiff.mp (ex j)).1).1
  rw [duration_exit (ex j),delay,Nat.cast_sub (by omega)]
  unfold radius
  push_cast
  field_simp
  ring

/-- The radius loss of a long wait persists across all marks born
in the first half of that wait. This is the ordered-row lower count. -/
theorem delay_tail (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {e : ℕ → ℕ} (ex : ∀ j, j ∈ exits C.law i (e j))
    (pay : Summable (duration C.law i)) :
    ∀ᶠ j in atTop, delay e j ≤ i+j+1 := by
  have nn (j) : 0 ≤ duration C.law i j := tsum_nonneg (interval_nn _ _ _)
  have lim := pay.hasSum.tendsto_sum_nat
  have mono := ordered_exit C fit ex
  have close := lim.eventually (lt_mem_nhds
    (show (∑' j, duration C.law i j) - 1/48 < ∑' j, duration C.law i j by linarith))
  filter_upwards [close,eventually_ge_atTop 2] with j near big
  by_contra! long
  let D := i+j+1
  let h := D/2
  have enough : 3 ≤ D := by unfold D; omega
  have many : D ≤ 4*h := by unfold h; omega
  have farther : 2*D ≤ i+e j+1+1 := by unfold D; unfold delay at long; omega
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have each (k) (hk : k ∈ Finset.Ico j (j+h)) :
      1/(6*(D:ℝ)) ≤ duration C.law i k := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    have early : 2*(i+k+1) ≤ 3*D := by unfold h D at *; omega
    have late : 2*D ≤ i+e k+1+1 := by have := mono lo; omega
    have p : 2/(3*(D:ℝ)) ≤ radius (i+k) := by
      unfold radius
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast early
    have q : radius (i+e k+1) ≤ 1/(2*(D:ℝ)) := by
      unfold radius
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast late)
    rw [duration_exit (ex k)]
    have eq : 1/(6*(D:ℝ)) = 2/(3*(D:ℝ)) - 1/(2*(D:ℝ)) := by field_simp; ring
    rw [eq]
    exact sub_le_sub p q
  have area := Finset.sum_le_sum each
  rw [Finset.sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,
    Finset.sum_Ico_eq_sub _ (Nat.le_add_right j h)] at area
  have low : (1:ℝ)/24 ≤ (h:ℝ)*(1/(6*(D:ℝ))) := by
    have c : (D:ℝ) ≤ 4*h := by exact_mod_cast many
    field_simp
    linarith
  have top := pay.sum_le_tsum (Finset.range (j+h)) (fun k _ => nn k)
  linarith only [area,low,top,near]

/-- The comparison has no prescribed depth. The delayed end radius
can be replaced by the birth radius in the series itself. -/
theorem sum_delay (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {e : ℕ → ℕ} (ex : ∀ j, j ∈ exits C.law i (e j)) :
    Summable (duration C.law i) ↔
      Summable (fun j => (delay e j : ℝ) * radius (i+j)^2) := by
  constructor
  · intro pay
    obtain ⟨N,after⟩ := eventually_atTop.1 (delay_tail C fit ex pay)
    apply (summable_nat_add_iff N).mp
    have tail := (summable_nat_add_iff N).mpr (pay.mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ tail
    intro k
    let j := k+N
    have le := after j (Nat.le_add_left _ _)
    change (delay e j : ℝ) * radius (i+j)^2 ≤ 2*duration C.law i j
    have cmp : radius (i+j) ≤ 2 * radius (i+e j+1) := by
      have c : (↑(i+e j+1:ℕ):ℝ)+1 ≤ 2*((↑(i+j:ℕ):ℝ)+1) := by
        unfold delay at le
        exact_mod_cast (show i+e j+1+1 ≤ 2*(i+j+1) by omega)
      unfold radius
      field_simp
      linarith
    rw [duration_exact ex]
    linarith only [mul_le_mul_of_nonneg_left cmp
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (delay e j)) (radius_positive (i+j)).le)]
  · intro price
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg (interval_nn _ _ _)) ?_ price
    intro j
    have born := (free_iff.mp (Finset.mem_sdiff.mp (ex j)).1).1
    rw [duration_exact ex,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (radius_anti (by omega))
      (mul_nonneg (Nat.cast_nonneg _) (radius_positive _).le)

theorem native_series (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (∃ e : ℕ → ℕ, (∀ j, j ∈ exits C.law i (e j)) ∧
      Summable (fun j => (delay e j : ℝ) * radius (i+j)^2)) ↔
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  constructor
  · rintro ⟨e,ex,h⟩
    have full := (swap C.law i).mpr ((sum_delay C fit ex).mpr h)
    obtain ⟨all,pay⟩ := (full_loss C fit).mp full
    exact (native_payment hg hs C fit).mp ⟨(spectral_access C hs fit).mp all,pay⟩
  · rintro ⟨full,_⟩
    have pay := (swap C.law i).mp full
    choose e ex using every_exit C fit pay
    exact ⟨e,ex,(sum_delay C fit ex).mp pay⟩

end PassageSeries
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
