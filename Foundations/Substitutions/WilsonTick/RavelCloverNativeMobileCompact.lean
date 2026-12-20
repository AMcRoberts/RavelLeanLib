import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileOpen

/-! # One finite volume threshold controls every larger Wilson box -/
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


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


def Roomy (p : ℕ) (t : WilsonFamily.SeparatedTest d) :=
  ∀ x ∈ tsupport t, ∀ j a, |x j a| ≤ ((p:ℝ)+1)/4

theorem roomy_exists (t : WilsonFamily.SeparatedTest d) :
    ∃ p : ℕ, Roomy p t := by
  obtain ⟨p,h⟩ := (box_eventually (probe t) strictMono_id).exists
  refine ⟨4*(p+1),fun x hx j a => ?_⟩
  have b : -((p:ℝ)+1) < x j a ∧ x j a < (p:ℝ)+1 := h x hx j a
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem roomy_fit (g : GaugeGroup) (slope : ℝ) (h : Roomy p t) :
    (family g slope).suitable p t := by
  rw [box_iff]
  intro y hy j a
  have u := abs_le.mp (h y hy j a)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]

theorem large_end {x : Points d} {r : ℝ} (rp : 0 < r) (h : Roomy p t)
    (hx : x ∈ tsupport t) (a : Axis) (cut : HalfArc i p r (along a x)) :
    EndSlot i r ((p:ℝ)+1) (along a x) := by
  have b (j c) : -((p:ℝ)+1) < along a x j c ∧ along a x j c < (p:ℝ)+1 := by
    have u := abs_le.mp (h x hx j (Equiv.swap timeAxis a c))
    change -((p:ℝ)+1) < x j (Equiv.swap timeAxis a c) ∧ x j (Equiv.swap timeAxis a c) < _
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]
  have small (j) : |deltaTime i j (along a x)| ≤ ((p:ℝ)+1)/2 := by
    unfold deltaTime
    rw [along_time,along_time]
    have l := abs_le.mp (h x hx j a)
    have m := abs_le.mp (h x hx i a)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨_,res,span⟩ := (mobile_iff (i := i) b rp rp.le).mp cut
  by_cases front : ∀ j ≠ i, 0 ≤ deltaTime i j (along a x)
  · left
    intro j ne
    have l := (res j ne).1
    rw [offset,turn,if_neg (not_lt.mpr (front j ne))] at l
    push_cast at l
    change 2*r ≤ deltaTime i j (along a x) ∧ deltaTime i j (along a x) ≤ _
    constructor <;> linarith [(abs_le.mp (small j)).2,Nat.cast_nonneg (α := ℝ) p]
  push Not at front
  obtain ⟨k,nk,neg⟩ := front
  right
  intro j ne
  have hj : deltaTime i j (along a x) < 0 := by
    by_contra! pos
    have u := span k nk j ne
    simp only [offset,turn,if_pos neg,if_neg (not_lt.mpr pos),Int.cast_one,Int.cast_zero] at u
    linarith [(abs_le.mp (small k)).1,(abs_le.mp (small j)).2]
  have q := (res j ne).2
  rw [offset,turn,if_pos hj] at q
  push_cast at q
  have e := (abs_le.mp (small j)).1
  unfold deltaTime at e q
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]

theorem grow_cut {x : Points d} {r : ℝ} (rp : 0 < r) (small : r ≤ traceRadius)
    (h : Roomy p t) (hx : x ∈ tsupport t) (cut : AnyCut v i p r x) {q : ℕ} (le : p ≤ q) :
    AnyCut v i q r x := by
  obtain ⟨a,ha,ok⟩ := cut
  exact ⟨a,ha,end_arc small (add_le_add_left (Nat.cast_le.mpr le) 1)
    (large_end rp h hx a ok)⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
