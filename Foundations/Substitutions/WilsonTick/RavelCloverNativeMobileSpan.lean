import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileMargin

/-! # The exact spectator span criterion on a periodic time circle -/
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


def deltaTime (i j : Fin d) (y : Points d) := y j timeAxis - y i timeAxis

def turn (i j : Fin d) (y : Points d) : ℤ :=
  if deltaTime i j y < 0 then 1 else 0

def offset (i : Fin d) (p : ℕ) (y : Points d) (j : Fin d) :=
  deltaTime i j y + (turn i j y : ℝ) * (2*((p:ℝ)+1))

def Span (i : Fin d) (p : ℕ) (y : Points d) (δ : ℝ) :=
  ∀ j ≠ i, ∀ k ≠ i, offset i p y j + 2*δ ≤ offset i p y k + ((p:ℝ)+1)

def Reserve (i : Fin d) (p : ℕ) (y : Points d) (r δ : ℝ) :=
  ∀ j ≠ i, r+δ ≤ offset i p y j ∧ offset i p y j + r+δ ≤ 2*((p:ℝ)+1)

theorem mobile_of_span {y : Points d} {r δ : ℝ} (half : 2*r ≤ (p:ℝ)+1)
    (res : Reserve i p y r δ) (span : Span i p y δ) : Mobile i p r δ y := by
  let lower (j : Fin d) := if j = i then r else offset i p y j + δ - ((p:ℝ)+1)
  obtain ⟨j,_,top⟩ := Finset.univ.exists_max_image lower ⟨i,Finset.mem_univ _⟩
  have lo : r ≤ lower j := by simpa [lower] using top i (Finset.mem_univ _)
  have hi : lower j + r ≤ (p:ℝ)+1 := by
    by_cases h : j = i
    · simp only [lower,if_pos h]; linarith
    rw [show lower j = _ from if_neg h]
    linarith [(res j h).2]
  refine ⟨lower j,lo,hi,fun k hk => ⟨turn i k y,?_⟩⟩
  change lower j + δ ≤ offset i p y k ∧ offset i p y k + δ ≤ lower j + ((p:ℝ)+1)
  have u := top k (Finset.mem_univ _)
  rw [show lower k = _ from if_neg hk] at u
  refine ⟨?_,by linarith⟩
  by_cases h : j = i
  · rw [show lower j = _ from if_pos h]; exact (res k hk).1
  rw [show lower j = _ from if_neg h]
  linarith [span j h k hk]

theorem mobile_iff {y : Points d} (box : ∀ j a, -((p:ℝ)+1) < y j a ∧ y j a < (p:ℝ)+1) {r δ : ℝ}
    (rp : 0 < r) (dp : 0 ≤ δ) :
    Mobile i p r δ y ↔ 2*r ≤ (p:ℝ)+1 ∧ Reserve i p y r δ ∧ Span i p y δ := by
  refine ⟨?_,fun h => mobile_of_span h.1 h.2.1 h.2.2⟩
  rintro ⟨a,lo,hi,h⟩
  have pos : 0 < 2*((p:ℝ)+1) := by positivity
  have u (j) (ne : j ≠ i) :
      a+δ ≤ offset i p y j ∧ offset i p y j + δ ≤ a+((p:ℝ)+1) := by
    obtain ⟨q,b,c⟩ := h j ne
    change a+δ ≤ deltaTime i j y + q*(2*((p:ℝ)+1)) at b
    change deltaTime i j y + q*(2*((p:ℝ)+1)) + δ ≤ a+((p:ℝ)+1) at c
    have l : - (2*((p:ℝ)+1)) < deltaTime i j y := by
      unfold deltaTime
      linarith [box i timeAxis,box j timeAxis]
    have m : deltaTime i j y < 2*((p:ℝ)+1) := by
      unfold deltaTime
      linarith [box i timeAxis,box j timeAxis]
    have q0 : -1 < q := by
      have e : (-1:ℝ) < q := lt_of_mul_lt_mul_right (by linarith only [b,m,lo,rp,dp]) pos.le
      exact_mod_cast e
    have q2 : q < 2 := by
      have e : (q:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith only [c,l,hi,rp,dp]) pos.le
      exact_mod_cast e
    have eq : turn i j y = q := by
      unfold turn
      rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
      · push_cast at b
        exact if_neg (by linarith)
      · push_cast at c
        exact if_pos (by linarith)
    unfold offset
    rw [eq]
    exact ⟨b,c⟩
  refine ⟨by linarith,fun j ne => ?_,fun j nj k nk => ?_⟩
  · constructor <;> linarith [u j ne]
  linarith [(u j nj).2,(u k nk).1]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
