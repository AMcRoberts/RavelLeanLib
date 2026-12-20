import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedPlane

/-! # A periodic cut retaining each diagonal separation up to one tick -/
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


variable {l : ℕ+} {h : ℕ}

theorem ticks_reverse (u v : Site l) :
    tickDistance (u-v) = tickDistance (v-u) := by
  unfold tickDistance siteTime
  rw [← ZMod.valMinAbs_natAbs_eq_min,← ZMod.valMinAbs_natAbs_eq_min,← neg_sub v u,
    Pi.neg_apply,ZMod.natAbs_valMinAbs_neg]

theorem mirror_ticks (hl : l.val = 2*h) (u : Site l) (hu : Interior h u) :
    tickDistance (u-reflSite u) =
      min (2*siteTime u+1) (2*h-(2*siteTime u+1)) := by
  have hi := hu.2
  have t : siteTime (u-reflSite u) = 2*siteTime u+1 := by
    have e : (u-reflSite u) timeAxis = ((2*siteTime u+1:ℕ) : ZMod l.val) := by
      rw [Pi.sub_apply,reflSite_time,siteTime]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [siteTime,e,ZMod.val_natCast_of_lt (by omega)]
  rw [tickDistance,t,hl]

theorem cut_sites (hl : l.val = 2*h) (u v : Site l) (gap : 4 ≤ tickDistance (u-v)) :
    ∃ z x y : Site l, u+z = x ∧ v+z = reflSite y ∧ Interior h x ∧ Interior h y ∧
      tickDistance (u-v) ≤ tickDistance (x-reflSite x)+1 ∧
      tickDistance (u-v) ≤ tickDistance (y-reflSite y)+1 := by
  let t := (siteTime (u-v)-1)/2
  let s := siteTime (u-v)/2
  have lo : 4 ≤ siteTime (u-v) := gap.trans (min_le_left _ _)
  have hi : 4 ≤ l.val-siteTime (u-v) := gap.trans (min_le_right _ _)
  have hs : 1 ≤ s ∧ s+2 ≤ h := by unfold s; omega
  have ht : 1 ≤ t ∧ t+2 ≤ h := by unfold t; omega
  let y := tsite l s
  let z := reflSite y - v
  let x := u + z
  have ty : siteTime y = s := siteTime_tsite (by omega)
  have tx : siteTime x = t := by
    have hd : (u-v) timeAxis = ((t+s+1:ℕ):ZMod l.val) := by
      rw [show t+s+1=siteTime (u-v) by unfold t s; omega,siteTime,ZMod.natCast_zmod_val]
    have e : x timeAxis = (t:ZMod l.val) := by
      rw [show x = (u-v)+reflSite y by unfold x z; abel,Pi.add_apply,hd,
        show y = tsite l s from rfl,reflSite_tsite,Pi.single_eq_same]
      push_cast
      ring
    rw [siteTime,e,ZMod.val_natCast_of_lt (by omega)]
  have ix : Interior h x := by unfold Interior; rw [tx]; exact ht
  have iy : Interior h y := by unfold Interior; rw [ty]; exact hs
  refine ⟨z,x,y,rfl,by unfold z; abel,ix,iy,?_⟩
  rw [mirror_ticks hl x ix,mirror_ticks hl y iy,tx,ty]
  unfold tickDistance t s
  omega

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
