import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVBound

/-! # The one-tick defect in every reflected pair disappears at diverging resolution -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


def address (N : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) (t : ℝ) := 2*idx N r i t + 1

def gram (g : GaugeGroup) (slope : ℝ) (N p : ℕ → ℕ) (r : ℕ → ℝ)
    (i : ℕ) (x y : ℝ) :=
  zoomWeight (r i)*read g slope (N i) (p i) (address N r i x + address N r i y + 1)

theorem floor_pair {x y : ℝ} (xp : 0 < x) (yp : 0 < y) {i : ℕ} (rp : 0 < r i) :
    idx N r i (x+y) ≤ idx N r i x + idx N r i y + 1 ∧
    idx N r i x + idx N r i y + 1 ≤ idx N r i (x+y)+1 := by
  have e (t : ℝ) (tp : 0 < t) : (idx N r i t:ℝ) ≤ r i*t*((N i:ℝ)+2)/2 ∧
      r i*t*((N i:ℝ)+2)/2 < (idx N r i t:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have h := e x xp
  have k := e y yp
  have j := e _ (add_pos xp yp)
  constructor
  · apply Nat.lt_succ_iff.mp
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith
  · apply Nat.lt_succ_iff.mp
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith

theorem recut_gap (h : Run g slope N p r) {t : ℝ} (tp : 0 < t) :
    Tendsto (fun i => ((idx N r i t - idx N r i (t/2) + 1 : ℕ):ℝ)) atTop atTop := by
  have b := (idx_limit h tp).sub (idx_limit h (half_pos tp))
  apply tendsto_atTop_mono'
    (f₁ := fun i => t/8 * resolution (N i) (r i))
  · filter_upwards [b.eventually (lt_mem_nhds (by linarith : t/8 < t/2-t/2/2))] with i hi
    rw [← sub_div] at hi
    have rp := (h.domain i).1
    have e := (lt_div_iff₀ (by unfold resolution; positivity :
      0 < resolution (N i) (r i))).mp hi
    have k : idx N r i (t/2) ≤ idx N r i t := Nat.floor_le_floor (by gcongr; linarith)
    rw [Nat.cast_add,Nat.cast_sub k,Nat.cast_one]
    linarith
  exact h.wide.const_mul_atTop (by positivity)

theorem defect (hg : g.IsSimple) (hs : 0 < slope) (h : Run g slope N p r)
    {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    Tendsto (fun i => profile g slope N p r i (x+y) - gram g slope N p r i x y)
      atTop (𝓝 0) := by
  let t := x+y
  have tp : 0 < t := add_pos xp yp
  have low := half_pos tp
  have u := (recut_gap h tp).inv_tendsto_atTop.mul_const (2/(t/2)^8)
  rw [zero_mul] at u
  refine squeeze_zero' ?_ ?_ u
  · filter_upwards [valid h tp] with i good
    obtain ⟨l,b⟩ := floor_pair (N := N) xp yp (h.domain i).1
    rw [profile,gram,← mul_sub,address,address,show
      2*idx N r i x+1+(2*idx N r i y+1)+1 = 2*(idx N r i x+idx N r i y+1)+1 by omega]
    exact mul_nonneg (by unfold zoomWeight; positivity)
      (sub_nonneg.mpr (read_order hs.le _ _ good.1 l (by unfold t at good; omega)).2)
  filter_upwards [valid h tp,valid h low,profile_cap h hg hs low] with i good earlier cap
  let j := idx N r i t
  let a := idx N r i (t/2)
  let b := idx N r i x + idx N r i y + 1
  have rp := (h.domain i).1
  have aj : a ≤ j := Nat.floor_le_floor (by gcongr; linarith)
  have jb : j ≤ b ∧ b ≤ j+1 := floor_pair xp yp rp
  have lim : 2*b+1 ≤ (p i+1)*(N i+2) := by unfold j at jb; omega
  have drop := index_drop (g := g) hs.le (N i) (p i) earlier.1 aj jb.1 lim
  rw [profile,gram,← mul_sub,address,address,show
    2*idx N r i x+1+(2*idx N r i y+1)+1 = 2*b+1 by unfold b; omega]
  refine (mul_le_mul_of_nonneg_left drop (by unfold zoomWeight; positivity :
    0 ≤ zoomWeight (r i))).trans ?_
  rw [mul_left_comm]
  have c : ((b-j:ℕ):ℝ) ≤ 1 := by exact_mod_cast (by omega : b-j ≤ 1)
  have frac : ((b-j:ℕ):ℝ) / ((j-a+1:ℕ):ℝ) ≤ ((j-a+1:ℕ):ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) c
  exact mul_le_mul frac cap.2.1 cap.1 (by positivity : 0 ≤ ((j-a+1:ℕ):ℝ)⁻¹)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
