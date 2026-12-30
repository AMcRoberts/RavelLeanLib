import Foundations.Substitutions.WilsonTick.RavelCloverNativeAxis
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

/-- A finite positive cell supplies both the first valid tick and the
exact normalization. The unresolved case vanishes at every address. -/
theorem regular_or_zero (hs : 0 ≤ slope) (N p : ℕ) :
    Regular g slope N p ∨ (scale g slope N p = 0 ∧ ∀ i, read g slope N p i = 0) := by
  rcases finite_scale g slope N p with ⟨pe,_⟩ | van
  · left
    have e := scale_at pe
    obtain ⟨j,hj⟩ := UVCells.nonempty pe
    have mem := Finset.mem_Icc.mp hj
    have first : 1 ∈ UVCells.slots N := Finset.mem_Icc.mpr ⟨le_rfl,mem.1.trans mem.2⟩
    have ends := UVCells.endpoints first
    have ok : 2/((N:ℝ)+2) ≤ traceRadius := by
      simpa only [UVCells.edge,Nat.cast_one,one_mul] using ends.2.1.trans ends.2.2.1
    have sp : 0 < scale g slope N p := inv_pos.mpr (Real.sqrt_pos.mpr pe)
    refine ⟨sp,?_,?_⟩
    · intro s mem
      let D := (N:ℝ)+2
      have dp : 0 < D := by unfold D; positivity
      let t := max s (2/D)
      have st : s ≤ t := le_max_left _ _
      have tp := mem.1.trans_le st
      have fit : t ≤ traceRadius := max_le mem.2 ok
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
      have nn : 0 ≤ atTime g slope N p t := (read_order hs N p k le_rfl hi).1
      have val : score g slope N p s = zoomWeight s * atTime g slope N p t := by
        rw [atTime,oddAddress,eq]; rfl
      rw [val]
      exact ⟨mul_nonneg (zoomWeight_pos mem.1 (mem.2.trans_lt radius_lt)).le nn,
        (mul_le_mul_of_nonneg_right (zoomWeight_mono mem.1 st fit) nn).trans (e.1 t tp fit k)⟩
    intro b bp
    obtain ⟨s,hp,fit,k,hi⟩ := e.2 b bp
    exact ⟨s,⟨hp,fit⟩,k,by rw [resolved _ _ _ _ k]; exact hi⟩
  · exact Or.inr van

theorem regular_grid (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, Regular g slope N p := by
  filter_upwards [scale_exact hg hs] with N h p
  rcases regular_or_zero (g := g) hs.le N p with ok | ⟨_,van⟩
  · exact ok
  obtain ⟨s,_,_,_,pos⟩ := (h p).2 0 zero_lt_one
  rw [signal,van,mul_zero] at pos
  exact False.elim (lt_irrefl _ pos)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.regular_or_zero
