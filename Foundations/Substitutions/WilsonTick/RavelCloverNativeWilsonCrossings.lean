import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonCancellation
/-! # Distinct levels and repeated losses on the selected Wilson intervals -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace GridProduct.Block
variable {g : GaugeGroup} {slope : ℝ} {i : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target} (B : Block P) (F : Forest P) (b : Fin F.roots)

def levels (G : ℝ → ℝ) (i : ℕ) (w : ℕ × ℕ) :=
  Ioc (ends G i w).2 (ends G i w).1

def visited (G : ℝ → ℝ) (i : ℕ) : List (ℕ × ℕ) → Set ℝ
  | [] => ∅
  | w :: L => levels G i w ∪ visited G i L

/-- A level visited m times is counted m-1 times here. -/
def repeats (G : ℝ → ℝ) (i : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | w :: L => volume.real (levels G i w ∩ visited G i L) + repeats G i L

theorem visited_finite (G : ℝ → ℝ) (i : ℕ) (L : List (ℕ × ℕ)) :
    volume (visited G i L) ≠ ⊤ := by
  induction L with
  | nil => simp [visited]
  | cons w L ih =>
    rw [visited]
    exact ne_of_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by unfold levels; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top,lt_top_iff_ne_top.mpr ih⟩))

theorem count_levels (G : ℝ → ℝ) (i : ℕ) (L : List (ℕ × ℕ)) :
    (L.map (drop G i)).sum = volume.real (visited G i L) + repeats G i L := by
  induction L with
  | nil => simp [visited,repeats]
  | cons w L ih =>
    have h := measureReal_union_add_inter' (μ := volume) (s := levels G i w)
      (show MeasurableSet (levels G i w) from measurableSet_Ioc)
      (by unfold levels; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (visited_finite G i L)
    have e : drop G i w = volume.real (levels G i w) := by
      rw [levels,Real.volume_real_Ioc,drop,max_comm]
    rw [List.map_cons,List.sum_cons,ih,e,visited,repeats]
    linarith only [h]

theorem height_ceiling (_C : Record A W S row base rows) (hs : 0 < slope)
    {t : ℝ} (tp : 0 < t) (fit : t ≤ traceRadius) :
    height S.timeRead t ≤ Real.log (zoomWeight traceRadius + 1) := by
  obtain ⟨_,_,_,_,law,cap,_⟩ := S.pair.spectral
  have p := zoomWeight_pos tp (fit.trans_lt radius_lt)
  have q := (limit_order S.pair.axial hs tp le_rfl).1
  rw [height,← Real.log_mul p.ne' (by linarith : 1+S.timeRead t ≠ 0)]
  apply Real.log_le_log (mul_pos p (by linarith))
  rw [mul_add,mul_one,law _ tp]
  exact add_le_add (zoomWeight_mono tp fit le_rfl) (cap t tp fit)

/-- The first use of every level within the available height range
is free of multiplicity. Even the lower endpoint is needed only
at the ends of the selected unpaid windows. -/
theorem distinct_bound (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {z : ℝ} (L : List (ℕ × ℕ))
    (floor : ∀ w ∈ L, z ≤ (ends S.timeRead i w).2) :
    volume.real (visited S.timeRead i L) ≤ max (Real.log (zoomWeight traceRadius+1)-z) 0 := by
  rw [← Real.volume_real_Ioc]
  refine measureReal_mono ?_ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  induction L with
  | nil => simp [visited]
  | cons w L ih =>
    rw [visited]
    apply union_subset _ (ih fun y hy => floor y (List.mem_cons_of_mem _ hy))
    apply Ioc_subset_Ioc (floor w List.mem_cons_self)
    apply height_ceiling C hs (add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _)))
    linarith only [(radius_anti (show i ≤ i+w.1+1 by omega)).trans fit,
      (radius_anti (Nat.le_add_right i (w.1+w.2-2))).trans fit]

theorem crossing_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) {z D c : ℝ} (rate : c < 43/192)
    (floor : ∀ w : ℕ × ℕ, window C.law i w.1 w.2 → 8 ≤ w.2 → z ≤ (ends S.timeRead i w).2)
    (reuse : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      repeats S.timeRead i L ≤ D + c * bill i L) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  let H := max (Real.log (zoomWeight traceRadius+1)-z) 0
  apply pisot_transfer F b hg hs C fit nc (D := H+D+1) rate
  intro L ord ok
  have h := distinct_bound C hs fit L (fun w hw => floor w (ok w hw).1 (ok w hw).2)
  apply Eventually.frequently
  filter_upwards [(block P).matched_upper F b hs C fit nc L (fun w hw => (ok w hw).2) 1 one_pos]
    with a bound
  rw [count_levels] at bound
  unfold H
  linarith only [bound,h,reuse L ord ok]

/-- Eliminate both the first-entry index and the common-grid filter.
No floor on the normalized readings is used here. -/
theorem crossing_horizon (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) :
    ∃ H : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      costAt C.law i K ≤ H + 6 * bill i L ∧
      43/192 * bill i L ≤ radius i + volume.real (visited S.timeRead i L) +
        repeats S.timeRead i L := by
  obtain ⟨H,each⟩ := (block P).horizon F b hg hs C fit nc
  refine ⟨H,fun K => ?_⟩
  obtain ⟨L,ord,ok,cost,lower⟩ := each K
  refine ⟨L,ord,ok,cost,?_⟩
  by_contra! high
  let ε := (43/192 * bill i L -
    (radius i + volume.real (visited S.timeRead i L) + repeats S.timeRead i L))/3
  have ep : 0 < ε := div_pos (sub_pos.mpr high) (by norm_num)
  obtain ⟨_,lo,up⟩ := ((lower ε ep).and ((block P).matched_upper F b hs C fit nc L
    (fun w hw => (ok w hw).2.2) ε ep)).exists
  rw [count_levels] at up
  unfold ε at lo up
  linarith only [high,lo,up]

/-- If the waiting series diverges then the heights must either reach
arbitrarily far down, or be reused beyond every fixed budget. -/
theorem crossing_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b))
    (fail : ¬ Summable (fun k => tick (i+k)*count C.law i k)) :
    (∀ M : ℕ, ∀ ε > (0:ℝ), ∃ w : ℕ × ℕ, window C.law i w.1 w.2 ∧ 8 ≤ w.2 ∧
      M < i+(w.1+w.2-2) ∧
      let s := radius (i+(w.1+w.2-2))
      zoomWeight s * (1+S.timeRead s) < ε) ∨
    (∀ c < (43/192:ℝ), ∀ D : ℝ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      D + c * bill i L < repeats S.timeRead i L) := by
  by_cases low : ∃ z : ℝ, ∀ w : ℕ × ℕ, window C.law i w.1 w.2 → 8 ≤ w.2 →
      z ≤ (ends S.timeRead i w).2
  · obtain ⟨z,floor⟩ := low
    right
    intro c rate D
    by_contra! h
    exact fail (crossing_transfer F b hg hs C fit nc rate floor
      (D := D) (fun L ord ok => h L ord (fun w hw => ok w hw))).2.1
  left
  intro M ε ep
  let J := i+M
  have small := (radius_anti (show i ≤ J by unfold J; omega)).trans fit
  have wp := zoomWeight_pos (radius_positive J) (small.trans_lt radius_lt)
  push Not at low
  obtain ⟨w,win,long,below⟩ := low (Real.log (min ε (zoomWeight (radius J))))
  let n := i+(w.1+w.2-2)
  have rp := radius_positive n
  have sm := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
  have pos := zoomWeight_pos rp (sm.trans_lt radius_lt)
  have nn := (limit_order S.pair.axial hs rp le_rfl).1
  have one : 0 < 1 + S.timeRead (radius n) := by linarith
  change Real.log (zoomWeight (radius n)) + Real.log (1+S.timeRead (radius n)) < _ at below
  rw [← Real.log_mul pos.ne' one.ne',Real.log_lt_log_iff (mul_pos pos one)
    (lt_min ep wp)] at below
  obtain ⟨lt,under⟩ := lt_min_iff.mp below
  refine ⟨w,win,long,?_,lt⟩
  change M < n
  by_contra! earlier
  have cmp := zoomWeight_mono (radius_positive J)
    (radius_anti (earlier.trans (Nat.le_add_left M i))) sm
  exact under.not_ge (cmp.trans (le_mul_of_one_le_right pos.le (by linarith)))

end GridProduct.Block
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
