import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingFrame

/-! # The parent comparison on the two original Wilson grids

The upper estimate uses the actual ordered passages at odd addresses.
A payment of mark j+1 forces the payment of j at the next cut on the
same record. The one-cut and one-mark collars are summed exactly.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut UV.Recut.SpectralBalance

namespace Waiting
variable {S : Row g slope m o hm F} {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows} {i : ℕ}

theorem grid_floor (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (j k : ℕ) :
    ∀ᶠ a in nested, Passage.Hit g slope m o i a j k → radius k < size C.law (i+k) := by
  have each (h) (hk : h ∈ Finset.range k) :
      ∀ᶠ a in nested, SpectralBalance.placed g slope m o a (i+j) (i+h) (radius h) →
        radius k < size C.law (i+k) := by
    have lt := Finset.mem_range.mp hk
    have sm := (radius_anti (Nat.le_add_right i h)).trans fit
    have fixed := UV.fixed S.pair.axial (radius_positive (i+h)) (sm.trans_lt radius_lt)
    by_cases strict : S.timeRead (radius (i+h)) < radius h
    · filter_upwards [fixed.eventually (gt_mem_nhds strict)] with a low hit
      exact False.elim (low.not_ge hit.2.1)
    have edge : radius k < radius h :=
      (radius_anti (show h+1 ≤ k from lt)).trans_lt (sub_pos.mp (tick_pos h))
    have ord := (limit_order S.pair.axial hs (radius_positive (i+k))
      (radius_anti (Nat.add_le_add_left lt.le i))).2
    rw [size_eq C]
    exact Eventually.of_forall fun _ _ => edge.trans_le ((le_of_not_gt strict).trans ord)
  filter_upwards [(eventually_all_finset _).mpr each] with a all hit
  obtain ⟨h,hk,_,obs⟩ := hit
  exact all h (Finset.mem_range.mpr hk) obs

theorem grid_parent (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (j k : ℕ) :
    ∀ᶠ a in nested, Passage.Hit g slope m o i a (j+1) k → caught C.law i j (k+1) := by
  filter_upwards [grid_floor C hs fit (j+1) k,
    Passage.inheritance S.pair.axial S.pair.spectral fit (j+1) k] with a floor inherit hit
  have vis := floor hit
  have high := inherit hit
  have le : i+j+1 ≤ i+(j+1)+1 := by omega
  have step := (threshold_span ((radius_anti (show i ≤ i+j+1 by omega)).trans fit) le).1
  have sp := (radius_positive k).trans vis
  have later : j ≤ k := by obtain ⟨h,hk,lo,_⟩ := hit; omega
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have val (b) : size C.law b = energyRead S.spectrum (radius b) := by
    rw [size_eq C,read _ (radius_positive _)]
  have nz : S.spectrum ≠ 0 := by
    intro z
    rw [val,z,energyRead,integral_zero_measure] at sp
    exact lt_irrefl _ sp
  rw [last_edge C hs fit,observed,if_pos vis]
  refine ⟨later,lt_of_lt_of_le ?_ (show speed S.spectrum (i+k) ≤ secant C.law (i+k) from ?_)⟩
  · apply lt_of_lt_of_le _ high
    push_cast at step
    linarith only [step]
  · rw [secant,val,val,le_div_iff₀ (tick_pos _),mul_comm]
    exact tangent cut hn nz (radius_positive _) (radius_positive _)

theorem grid_count (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    ∀ᶠ a in nested, count C.law i (k+1) ≤
      (∑ j ∈ Finset.range (k+1), Passage.unpaid g slope m o i a j k) + 2 := by
  classical
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr
    (fun j _ => grid_parent C hs fit j k)] with a parentHit
  let u := fun j => Passage.unpaid g slope m o i a j k
  let l := fun j => live C.law i j (k+1)
  have compare (j : ℕ) (hj : j ∈ Finset.range k) : l j ≤ u (j+1) := by
    by_cases h : Passage.Hit g slope m o i a (j+1) k
    · simp [l,u,live,Passage.unpaid,h,parentHit j hj h]
    · unfold u
      rw [Passage.unpaid,if_neg h]
      exact (bounds C.law i j (k+1)).2
  have cost := Finset.sum_le_sum compare
  have zero : 0 ≤ u 0 := by unfold u Passage.unpaid; split <;> norm_num
  change (∑ j ∈ Finset.range (k+1+1), l j) ≤ (∑ j ∈ Finset.range (k+1), u j) + 2
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ' u]
  have h1 : l k ≤ 1 := (bounds C.law i k (k+1)).2
  have h2 : l (k+1) ≤ 1 := (bounds C.law i (k+1) (k+1)).2
  linarith only [zero,cost,h1,h2]

theorem grid_collar (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (K : ℕ) :
    ∀ᶠ a in nested, costAt C.law i (K+1) ≤
      Passage.cost g slope m o i K a + 3 * radius i := by
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr
    (fun k _ => grid_count C hs fit k)] with a compare
  have each (k) (hk : k ∈ Finset.range K) :
      tick (i+(k+1))*count C.law i (k+1) ≤
      tick (i+k)*(∑ j ∈ Finset.range (k+1), Passage.unpaid g slope m o i a j k) +
        tick (i+k)*2 := by
    rw [← mul_add,← Nat.add_assoc]
    exact mul_le_mul (adjacent_ticks _).1 (compare k hk)
      (Finset.sum_nonneg fun j _ => (bounds C.law i j (k+1)).1) (tick_pos _).le
  have bill := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at bill
  have tel : ∑ k ∈ Finset.range K, tick (i+k) = radius i-radius (i+K) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
  rw [tel] at bill
  have init : tick (i+0) * count C.law i 0 ≤ radius i := by
    rw [Nat.add_zero]
    have b : count C.law i 0 ≤ 1 := by simpa using elementary C.law i 0
    exact (mul_le_of_le_one_right (tick_pos i).le b).trans
      (sub_le_self _ (radius_positive _).le)
  change (∑ k ∈ Finset.range (K+1), tick (i+k)*count C.law i k) ≤ _
  rw [Finset.sum_range_succ']
  unfold Passage.cost
  linarith only [init,bill,radius_positive (i+K)]

theorem passage_back (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {B : ℝ} (h : Passage.Bound g slope m o i B) :
    BddAbove (Set.range (costAt C.law i)) := by
  refine ⟨max 0 (B+3*radius i),?_⟩
  rintro _ ⟨K,rfl⟩
  cases K with
  | zero => simp [costAt]
  | succ K =>
    obtain ⟨a,b,c⟩ := ((h K).and_eventually (grid_collar C hs fit K)).exists
    exact le_max_of_le_right (c.trans (add_le_add b le_rfl))

end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
