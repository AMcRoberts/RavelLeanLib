import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryRows

/-! # Moving the reflection cut through a complete prefix -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}


def foldBack (c : ℕ) (x : Fin n → Site l) : Fin (n+n) → Site l :=
  Fin.append (fun i => reflSite (x i - tsite l c)) (advance x c)

def attach (c : ℕ) (x : Fin n → Site l) (y : Fin b → Site l) : Fin (n+b) → Site l :=
  Fin.append x (advance y c)

def diag (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  (moment g slope N p (join x x)).re

theorem diag_eq (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (hx : Fits g slope N p x) :
    diag g slope N p x = pairing g slope N p (word g slope N p x) (word g slope N p x) := by
  rw [diag,joined_moment hz hx hx,Complex.ofReal_re]

theorem across (z : Site l) (a d : ℕ) :
    reflSite (z + tsite l (a+d)) + tsite l d = reflSite (z + tsite l a) := by
  funext i
  by_cases h : i = timeAxis
  · subst i
    simp only [Pi.add_apply,reflSite_time,tsite,Pi.single_eq_same,Nat.cast_add]
    ring
  · simp only [Pi.add_apply,reflSite_space _ h,tsite,Pi.single_eq_of_ne h,add_zero]

theorem past (z : Site l) (d : ℕ) :
    reflSite (z + tsite l d) + tsite l d = reflSite z := by
  have e := across z 0 d
  have t : tsite l 0 = 0 := by rw [tsite,Nat.cast_zero,Pi.single_zero]
  simpa only [t,zero_add,add_zero] using e

/-- Recut the product itself, before taking expectations. Each occurrence
of the prefix appears twice. Each occurrence of the tail stays in place
on one side and occurs reflected on the other. -/
theorem product_identity (f : Site l → ℝ) (c : ℕ)
    (x : Fin n → Site l) (y : Fin b → Site l) :
    (∏ i, f (join (attach c x y) (attach c x y) i)) =
    ∏ i, f (advance (join y (attach (c+c) (foldBack c x) y)) c i) := by
  have a (z : Site l) : reflSite (reflSite (z - tsite l c)) + tsite l c = z := by
    rw [reflSite_reflSite,sub_add_cancel]
  unfold join attach foldBack advance
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,a,across,past]
  ring

theorem exchange (hz : 0 < traceNormalization g slope N)
    (c : ℕ) (x : Sites g slope N p n) (y : Sites g slope N p b) :
    moment g slope N p (join (attach c x y) (attach c x y)) =
    moment g slope N p (join y (attach (c+c) (foldBack c x) y)) := by
  rw [← moment_shift hz (join y _) c,field_integral hz,field_integral hz]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with U
  exact product_identity (fun z => scale g slope N p *
    (cloverEnergy z U - sliceMean (law g slope N p))) c x y

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
