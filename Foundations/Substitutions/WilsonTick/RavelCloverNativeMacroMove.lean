import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonLaw

/-! # Transferring an insertion back across a signed block -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


variable {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n}

def returnWord (c : ℕ) (x : Site l) (y : Fin n → Site l) :=
  (walk c x (⟨n,y⟩ : Chain l) 2).sites

def firstMass (g : GaugeGroup) (slope : ℝ) (N p c : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) :=
  diag g slope N p (attach c (fun _ : Fin 1 => x) y)

def secondMass (g : GaugeGroup) (slope : ℝ) (N p c : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) :=
  diag g slope N p (returnWord c x y)

def anchor (g : GaugeGroup) (slope : ℝ) (N p c : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) (i : ℕ) :=
  pairing g slope N p (inserted g slope N p c x y i) (inserted g slope N p c x y 0)

theorem anchor_zero (hz : 0 < traceNormalization g slope N)
    (f : Fits g slope N p (attach c (fun _ : Fin 1 => x) y)) :
    anchor g slope N p c x y 0 = firstMass g slope N p c x y := by
  have z : advance y 0 = y := by
    funext i
    simp only [advance,tsite,Nat.cast_zero,Pi.single_zero,add_zero]
  rw [anchor,inserted,z,firstMass,diag_eq hz f]

theorem anchor_moved (hz : 0 < traceNormalization g slope N) {j : ℕ}
    (fx : Fits g slope N p (attach c (fun _ : Fin 1 => x) y))
    (fi : Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y j)))
    (fy : Fits g slope N p (advance y j)) (fr : Fits g slope N p (returnWord c x y)) :
    anchor g slope N p c x y j =
      pairing g slope N p (travel g slope N p y j) (word g slope N p (returnWord c x y)) := by
  have z : advance y 0 = y := by
    funext i
    simp only [advance,tsite,Nat.cast_zero,Pi.single_zero,add_zero]
  let Z := (⟨n,advance y j⟩ : Chain (ravelLattice g slope N p))
  let Y := (⟨n,y⟩ : Chain (ravelLattice g slope N p))
  have h := move_one hz c x Z (push c x Y)
  have a : Fits g slope N p (push c x Z).sites := fi
  have b : Fits g slope N p (push c x Y).sites := fx
  have e : Fits g slope N p (push c (turn c x) (push c x Y)).sites := fr
  rw [overlap,overlap,joined_moment hz a b,joined_moment hz fy e,
    Complex.ofReal_re,Complex.ofReal_re] at h
  unfold anchor inserted
  rw [z]
  exact h

theorem anchor_bound (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {j : ℕ}
    (fx : Fits g slope N p (attach c (fun _ : Fin 1 => x) y))
    (fi : ∀ a ≤ j+1, Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y a)))
    (fy : ∀ a ≤ j+1, Fits g slope N p (advance y a))
    (fr : Fits g slope N p (returnWord c x y)) :
    (anchor g slope N p c x y j - anchor g slope N p c x y (j+1))^2 ≤
      cost g slope N p (traceDiff (travel g slope N p y) 1 j) * secondMass g slope N p c x y := by
  have cv (i) : Continuous (travel g slope N p y i) := word_cont _ _ _ _ _
  have cw := word_cont g slope N p (returnWord c x y)
  rw [anchor_moved hz fx (fi j (by omega)) (fy _ (by omega)) fr,
    anchor_moved hz fx (fi (j+1) le_rfl) (fy _ le_rfl) fr,← pairing_diff_left (cv j) (cv (j+1)) cw,
    secondMass,diag_eq hz fr]
  exact (optimal_cost hs N p ((cv j).sub (cv (j+1)))).1.2 _ cw

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
