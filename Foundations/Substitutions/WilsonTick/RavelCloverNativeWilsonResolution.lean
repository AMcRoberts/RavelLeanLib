import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonClock

/-! # Why a fixed prefix must precede mesh refinement

Two terminal ticks can carry a stack whose height grows linearly in
the mesh denominator, solely from coincident odd addresses. This
occurs for the original Wilson readings, for any coupling and volume.
The comparison below keeps every occurrence.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open WilsonTicks Passage
noncomputable section
open scoped Classical

theorem odd_three {N j : ℕ} (lo : 2*(j+1) ≤ N+2) (hi : N+2 < 4*(j+1)) :
    oddAddress N (radius j) = 3 := by
  have a : 2*((j:ℝ)+1) ≤ (N:ℝ)+2 := by exact_mod_cast lo
  have b : (N:ℝ)+2 < 4*((j:ℝ)+1) := by exact_mod_cast hi
  have l : 1 ≤ oddScale (radius j) N := by
    apply Nat.le_floor
    unfold radius
    push_cast
    field_simp
    linarith
  have u : oddScale (radius j) N < 2 := by
    unfold oddScale
    rw [Nat.floor_lt (by have := radius_positive j; positivity)]
    unfold radius
    push_cast
    field_simp
    linarith
  unfold oddAddress
  omega

theorem odd_one {N j : ℕ} (h : N+2 < 2*(j+1)) :
    oddAddress N (radius j) = 1 := by
  have a : (N:ℝ)+2 < 2*((j:ℝ)+1) := by exact_mod_cast h
  have u : oddScale (radius j) N < 1 := by
    unfold oddScale
    rw [Nat.floor_lt (by have := radius_positive j; positivity)]
    unfold radius
    push_cast
    field_simp
    linarith
  unfold oddAddress
  omega

theorem constant_band_unpaid (G : Grid) (fit : radius G.start ≤ traceRadius)
    {j k : ℕ} (same : ∀ h, j ≤ h → h ≤ k →
      oddAddress (G.meshOrder G.index.2) (radius (G.start+h)) = 3) :
    ¬ Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index j k := by
  rintro ⟨h,lt,lo,_,above,hit⟩
  let N := G.meshOrder G.index.2
  let p := G.volumeOrder G.index.1
  have e : UV.sample G.group G.slope G.meshOrder G.volumeOrder G.index
      (radius (G.start+h)) = read G.group G.slope N p 3 := by
    rw [UV.sample,atTime,same h lo lt.le]
  have e' : UV.sample G.group G.slope G.meshOrder G.volumeOrder G.index
      (radius (G.start+h+1)) = read G.group G.slope N p 3 := by
    rw [UV.sample,atTime,Nat.add_assoc,same (h+1) (by omega) lt]
  rw [e] at above
  rw [e,e'] at hit
  have positive := (radius_positive h).trans_le above
  have th := threshold_positive
    ((radius_anti (show G.start ≤ G.start+j+1 by omega)).trans fit)
  have gt := Real.one_lt_exp_iff.mpr (mul_pos th (tick_pos (G.start+h)))
  exact hit.not_gt (lt_mul_of_one_lt_left positive gt)

theorem full_grid_stack (G : Grid) (fit : radius G.start ≤ traceRadius)
    (full : G.denominator ≤ G.horizon) (large : 8*(G.start+1) ≤ G.denominator) (r : ℕ) (hr : 8*r ≤ G.denominator) :
    1 ≤ G.layer G.denominator r := by
  let D := G.denominator
  let k := D/2 - (G.start+1)
  have kD : k < D := by unfold k D; omega
  have rk : r ≤ k := by unfold k D; omega
  have same (h : ℕ) (lo : k-r ≤ h) (hi : h ≤ k) :
      oddAddress (G.meshOrder G.index.2) (radius (G.start+h)) = 3 := by
    apply odd_three <;> simp only [k,D,Grid.denominator] at * <;> omega
  have endpt : oddAddress (G.meshOrder G.index.2) (radius (G.start+(k+1))) = 1 := by
    apply odd_one
    simp only [k,D,Grid.denominator] at *
    omega
  let t : G.Tick := ⟨1,by omega⟩
  have band : G.band t k := by
    rw [Grid.band,addr,addr,endpt,same k (by omega) le_rfl]
    exact ⟨le_rfl,by change 1 < 3; decide⟩
  let s : G.State := ⟨t,k,r,band,kD.trans_le full,rk⟩
  have miss : ¬ s.paid := constant_band_unpaid G fit same
  have height : r < G.copies G.denominator t := (Grid.rank_live fit s kD).mpr miss
  let f := fun u : G.Tick => if r < G.copies G.denominator u then (1:ℝ) else 0
  have le := Finset.single_le_sum (f := f) (fun u _ => by unfold f; split <;> norm_num)
    (Finset.mem_univ t)
  exact (show (1:ℝ) = f t by simp [f,height]).trans_le le

/-- Each fixed prefix eventually consists entirely of distinct
successive odd addresses, on precisely the ordered grid filter. -/
theorem prefix_resolves {m : ℕ → ℕ} {i : ℕ} (hm : StrictMono m) (K : ℕ) :
    ∀ᶠ a in nested, ∀ k < K, addr (m a.2) i (k+1) < addr (m a.2) i k := by
  have far : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
      (hm.tendsto_atTop.comp nested_mesh))
  have each (k : ℕ) :
      ∀ᶠ a in nested, addr (m a.2) i (k+1) < addr (m a.2) i k := by
    filter_upwards [(far.const_mul_atTop (tick_pos (i+k))).eventually_gt_atTop 2] with a step
    unfold addr oddAddress
    rw [← Nat.add_assoc]
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold tick at step
    linarith only [step,(oddScale_bounds (radius_positive (i+k)).le (m a.2)).1,
      (oddScale_bounds (radius_positive (i+k+1)).le (m a.2)).2]
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr (fun k _ => each k)] with a h k hk
  exact h k (Finset.mem_range.mpr hk)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
