import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVCoupled

/-! # The raw clover read on two grids including their first resolved ticks -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

def addressAt (N : ℕ) (s : ℝ) := 2*max 1 (oddScale s N)+1

def unscaled (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (s : ℝ) :=
  raw g slope N p (addressAt N s)

def score (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (s : ℝ) :=
  zoomWeight s * (scale g slope N p ^ 2 * unscaled g slope N p s)

theorem resolved (g : GaugeGroup) (slope : ℝ) (N p : ℕ) {s : ℝ}
    (lo : 1 ≤ oddScale s N) :
    score g slope N p s = signal g slope N p s := by
  unfold score unscaled addressAt
  rw [max_eq_right lo]
  rfl

def Regular (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  0 < scale g slope N p ∧
  (∀ s ∈ Ioc (0:ℝ) traceRadius, score g slope N p s ∈ Icc (0:ℝ) 1) ∧
  (∀ b < (1:ℝ), ∃ s ∈ Ioc (0:ℝ) traceRadius,
    1 ≤ oddScale s N ∧ b < score g slope N p s)

theorem regular_grid (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, Regular g slope N p := by
  obtain ⟨_,_,cap⟩ := scale_bounds hg hs
  have small : Tendsto (fun N : ℕ => 2/((N:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [cap,scale_exact hg hs,small.eventually (gt_mem_nhds radius_pos)]
    with N h e ok p
  have sp : 0 < scale g slope N p := by
    have := (h p).2.1
    unfold scale
    positivity
  refine ⟨sp,?_,?_⟩
  · intro s mem
    let D := (N:ℝ)+2
    have dp : 0 < D := by unfold D; positivity
    let t := max s (2/D)
    have st : s ≤ t := le_max_left _ _
    have tp := mem.1.trans_le st
    have fit : t ≤ traceRadius := max_le mem.2 ok.le
    have eq : oddScale t N = max 1 (oddScale s N) := by
      have idx : oddScale (2/D) N = 1 := by
        change ⌊2/D * D /2⌋₊ = 1
        rw [div_mul_cancel₀ _ dp.ne']
        norm_num
      have mono : Monotone (fun x => oddScale x N) := by
        intro a b le
        unfold oddScale
        exact Nat.floor_le_floor (by gcongr)
      unfold t
      rw [mono.map_max,idx,max_comm]
    have k : 1 ≤ oddScale t N := eq.symm ▸ le_max_left _ _
    have hi : oddAddress N t ≤ (p+1)*(N+2) :=
      (address_fit tp fit).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
    have nn : 0 ≤ atTime g slope N p t := (read_order hs.le N p k le_rfl hi).1
    have val : score g slope N p s = zoomWeight s * atTime g slope N p t := by
      rw [atTime,oddAddress,eq]; rfl
    rw [val]
    exact ⟨mul_nonneg (zoomWeight_pos mem.1 (mem.2.trans_lt radius_lt)).le nn,
      (mul_le_mul_of_nonneg_right (zoomWeight_mono mem.1 st fit) nn).trans ((e p).1 t tp fit k)⟩
  intro b bp
  obtain ⟨s,hp,fit,k,hi⟩ := (e p).2 b bp
  exact ⟨s,⟨hp,fit⟩,k,by rw [resolved _ _ _ _ k]; exact hi⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
