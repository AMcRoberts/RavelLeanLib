import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileLift

/-! # Perturbing an extreme spectator past the half-period boundary -/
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


def stepAt (j : Fin d) : Points d :=
  WithLp.toLp 2 fun l => WithLp.toLp 2 fun a => if l = j ∧ a = timeAxis then 1 else 0

theorem delta_step {j : Fin d} (ne : j ≠ i) (y : Points d) (a : ℝ) :
    deltaTime i j (y+a • stepAt j) = deltaTime i j y + a := by
  change y j timeAxis + a * stepAt j j timeAxis -
    (y i timeAxis + a * stepAt j i timeAxis) = y j timeAxis - y i timeAxis + a
  simp [stepAt,ne.symm]
  ring

theorem offset_other {j k : Fin d} (ne : j ≠ i) (diff : j ≠ k) (y : Points d) (a : ℝ) :
    offset i p (y+a • stepAt j) k = offset i p y k := by
  have eq : deltaTime i k (y+a • stepAt j) = deltaTime i k y := by
    change y k timeAxis + a * stepAt j k timeAxis -
      (y i timeAxis + a * stepAt j i timeAxis) = y k timeAxis - y i timeAxis
    simp [stepAt,ne.symm,diff.symm]
  simp only [offset,turn,eq]

theorem offset_extreme {j : Fin d} (ne : j ≠ i) {y : Points d} {a r : ℝ}
    (ha : 0 < a) (small : a < r) (res : Reserve i p y r r) :
    offset i p (y+a • stepAt j) j = offset i p y j + a := by
  have same : turn i j (y+a • stepAt j) = turn i j y := by
    unfold turn
    rw [delta_step ne]
    by_cases h : deltaTime i j y < 0
    · have high := (res j ne).2
      unfold offset turn at high
      rw [if_pos h] at high
      push_cast at high
      rw [if_pos h,if_pos (by linarith)]
    rw [if_neg h,if_neg (by linarith)]
  rw [offset,offset,same,delta_step ne]
  ring

theorem boundary_jump {y : Points d} {r δ : ℝ} (dp : 0 < δ) (small : 2*δ < r)
    (half : 2*r ≤ (p:ℝ)+1) (res : Reserve i p y r r)
    (miss : ¬ Mobile i p r δ y) :
    ∃ j : Fin d, j ≠ i ∧ ¬ Span i p (y+(2*δ) • stepAt j) 0 := by
  have rδ : Reserve i p y r δ := by
    intro j ne
    constructor <;> linarith [res j ne]
  have fail : ¬ Span i p y δ := fun q => miss (mobile_of_span half rδ q)
  unfold Span at fail
  push Not at fail
  obtain ⟨j,nj,k,nk,h⟩ := fail
  have jk : j ≠ k := by
    intro eq
    subst k
    linarith
  refine ⟨j,nj,fun h' => ?_⟩
  have bad := h' j nj k nk
  rw [offset_extreme nj (by positivity) small res,offset_other nj jk] at bad
  linarith

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
