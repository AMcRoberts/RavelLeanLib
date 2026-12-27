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

end GridProduct.Block
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
