import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedBudget

import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedPlacement

/-! # Mixed temporal comparison under a fixed physical separation -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


theorem face_cross (hz : 0 < traceNormalization g slope N) (hs : 0 ≤ slope)
    (u : Directions) (sb : Scaled b) (ix : Interior (half N p) x) (iy : Interior (half N p) y)
    {B : ℝ} (by' : cost g slope N p (realRead g slope N p b y) ≤ B) :
    ‖duo g slope N p (plaq u) b x (reflSite y)‖ ≤ 2 * max (((g.n:ℝ)+1)^2) B := by
  rw [duo_integral]
  refine le_trans (le_of_eq (congrArg norm (integral_congr_ae ?_))) (cross_complex hs
    (face_cont g slope N p u x) (real_cont g slope N p b y)
    (fun V => plaqTrace_norm_le u x (recon V 1 1)) by')
  filter_upwards with U
  exact congrArg₂ (· * ·) (face_pos u ix U) (real_mir hz sb iy U)

theorem shift_duo (hs : 0 < slope) (a b : Letter) (x y z : Site L) :
    duo g slope N p a b (x+z) (y+z) = duo g slope N p a b x y := by
  have q : ![x+z,y+z] = fun i => ![x,y] i + z := by funext i; fin_cases i <;> rfl
  unfold duo
  rw [q]
  exact moment_translate hs N p (basis ∘ ![a,b]) ![x,y] z

def Gap (N : ℕ) (r : ℝ) {l : ℕ+} (x y : Site l) :=
  2*((N:ℝ)+2)*r ≤ (tickDistance (x-y) : ℝ)

theorem moving_strip (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ traceRadius →
      2 ≤ ((N:ℝ)+2)*r → ∀ p, ∀ a b : Letter,
      a ≠ some none → Scaled b → ∀ x y : Site (ravelLattice g slope N p),
        Gap N r x y → ‖duo g slope N p a b x y‖ ≤
          2 * max (((g.n:ℝ)+1)^2) (B/(r/2)^8) := by
  obtain ⟨B,bp,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨B,bp,?_⟩
  filter_upwards [cap,env] with N h e r rp fit many p a b ha sb u v gap
  let D := B/(r/2)^8
  have dp : 0 < D := by unfold D; positivity
  unfold Gap at gap
  have wide : 4 ≤ tickDistance (u-v) := by
    have : (4:ℝ) ≤ tickDistance (u-v) := by linarith only [gap,many]
    exact_mod_cast this
  obtain ⟨z,x,y,hx,hy,ix,iy,dx,dy⟩ := cut_sites
    (ravel_lattice_even (g := g) slope N p) u v wide
  have close (w : Site (ravelLattice g slope N p))
      (hw : tickDistance (u-v) ≤ tickDistance (w-reflSite w)+1) :
      r/2 ≤ (tickDistance (w-reflSite w):ℝ)/(2*((N:ℝ)+2)) := by
    have q : (tickDistance (u-v):ℝ) ≤ (tickDistance (w-reflSite w):ℝ)+1 := by exact_mod_cast hw
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [q,gap,many]
  have ycost := h p y iy b sb (r/2) (half_pos rp) ((half_lt_self rp).le.trans fit) (close y dy)
  rw [← shift_duo hs a b u v z,hx,hy]
  rcases canonical ha with sa|⟨w,rfl⟩
  · have xcost := h p x ix a sa (r/2) (half_pos rp) ((half_lt_self rp).le.trans fit) (close x dx)
    rw [duo_reflect e.2.2.1 sa sb ix iy,Complex.norm_real,Real.norm_eq_abs]
    refine (cross_real hs.le (real_cont _ _ _ _ _ _) (real_cont _ _ _ _ _ _) xcost ycost).trans ?_
    change D ≤ _
    linarith only [dp,le_max_right (((g.n:ℝ)+1)^2) D]
  exact face_cross e.2.2.1 hs.le w sb ix iy ycost

theorem mixed_strip (hg : g.IsSimple) (hs : 0 < slope) {r : ℝ}
    (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ p, ∀ a b : Letter,
      a ≠ some none → Scaled b → ∀ x y : Site (ravelLattice g slope N p),
        Gap N r x y → ‖duo g slope N p a b x y‖ ≤ B := by
  obtain ⟨B,bp,cap⟩ := moving_strip hg hs
  let D := B/(r/2)^8
  have dp : 0 < D := by unfold D; positivity
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨2 * max (((g.n:ℝ)+1)^2) D,by positivity,?_⟩
  filter_upwards [cap,(far.atTop_mul_const rp).eventually_ge_atTop 2] with N h large
  exact h r rp fit large

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
