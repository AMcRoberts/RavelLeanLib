import Foundations.Substitutions.Dynamics.LongLoops
import Foundations.Substitutions.WilsonTick.ReturnRefinement

/-! The Pisot placement applied verbatim to the Wilson refined chart.
A coarse chart edge `l = (position, axis)` is the Pisot tile
`(l.2, l.1)`; its refined Wilson route is the descendant row
`positiveWalk (σ.iter m l.2)` from `σ.mat^m *ᵥ l.1`. Family, the
contracted data, `loops_exist`, `Agree` and `copy_tel` are the Pisot
objects and theorems themselves. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Next.Foundations
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation PisotSpec.ResetBranching
  PisotSpec.UnmatchedDecay PisotSpec.RecurrentLoops PisotSpec.LongLoops

noncomputable section

/-- The Pisot tile of a coarse Wilson chart edge. -/
def chartEdgeTile (l : Edge Cover) : PisotSpec.ResetBranching.Tile 4 := (l.2,l.1)

/-- The refined Wilson read of a chart edge is the Pisot descendant row:
its `j`-th fine address is the `j`-th `Below` tile, letter and position. -/
theorem chart_edge_refined_reads_are_below (sigma : PisotSpec.Subst 4) (m : ℕ) (l : Edge Cover)
    (j : Fin (sigma.iter m l.2).length) :
    PisotSpec.ResetBranching.Below sigma m (chartEdgeTile l)
      ((sigma.iter m l.2).get j,
        stop ((sigma.mat^m).mulVec l.1) (positiveWalk ((sigma.iter m l.2).take j.val))) :=
  substitution_occurrence_anchor sigma m (chartEdgeTile l) j

/-- A placed chart edge is a one-member Pisot family over its own
length interval, exactly as in `NoRealTrap.largest_family`. -/
theorem chart_edge_family (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (lengths : sigma.LengthVec beta ell) (l : Edge Cover) :
    Family sigma beta ell (fun a b => a = b)
      (lft ell (chartEdgeTile l)) (rgt ell (chartEdgeTile l)) {chartEdgeTile l} := by
  refine ⟨?_,?_,?_⟩
  · unfold lft rgt
    linarith [lengths.1 (chartEdgeTile l).1]
  · intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    exact ⟨le_rfl,le_rfl⟩
  · intro P hP Q hQ ne
    rw [Finset.mem_singleton] at hP hQ
    exact absurd (hP.trans hQ.symm) ne

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open Matrix PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation PisotSpec.OrderedSourceRefinement
  PisotSpec.StaggeredReturnFamily PisotSpec.OrderedResidueSupport PisotSpec.OrderedShiftTurns
  PisotSpec.ExposedPairExclusion PisotSpec.DigitOccupancy PisotSpec.SignedBlockBudget
  PisotSpec.NormGapPacking PisotSpec.LevelBalance PisotSpec.RareJointZero PisotSpec.ResetBranching
  PisotSpec.ForkPersistence PisotSpec.ForkItinerary PisotSpec.TileChains PisotSpec.SlowSpan
  PisotSpec.UnmatchedDecay PisotSpec.RecurrentLoops PisotSpec.LongLoops PisotSpec.NoRealTrap

/-- A one-tile Pisot family over its own length interval. -/
theorem single_tile_family (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (lengths : sigma.LengthVec beta ell) (P : Tile 4) :
    Family sigma beta ell (fun a b => a = b) (lft ell P) (rgt ell P) {P} := by
  refine ⟨?_,?_,?_⟩
  · unfold lft rgt
    linarith [lengths.1 P.1]
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨le_rfl,le_rfl⟩
  · intro A hA B hB ne
    rw [Finset.mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) ne

theorem word_segment_ab (W : List (Fin 4)) {i j : ℕ} (h : i ≤ j) :
    ab ((W.take j).drop i) = cut W j - cut W i := by
  have e : W.take j = W.take i ++ (W.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (W.take j)]
    rw [List.take_take, min_eq_left h]
  unfold cut
  conv_rhs => rw [e]
  rw [ab_append]
  abel

theorem cut_coord_mono (W : List (Fin 4)) (d : Fin 4) {i j : ℕ} (h : i ≤ j) :
    cut W i d ≤ cut W j d := by
  have e := word_segment_ab W h
  have pos : 0 ≤ ab ((W.take j).drop i) d := by simp [ab]
  have := congrFun e d
  simp only [Pi.sub_apply] at this
  linarith

/-- The two end bands of the shared windows are returns of one common
displacement: both segments have abelianization `v`. This is the
equality of the two boundary terms in `RecurrentLoops.copy_tel`. -/
theorem wilson_agree_end_bands_balanced (W : List (Fin 4)) (v : Fin 4 → ℤ) {i₀ j₀ i₁ j₁ : ℕ}
    (ij₀ : i₀ ≤ j₀) (ij₁ : i₁ ≤ j₁)
    (c₀ : cut W j₀ = cut W i₀ + v) (c₁ : cut W j₁ = cut W i₁ + v) :
    ab ((W.take j₀).drop i₀) = v ∧ ab ((W.take j₁).drop i₁) = v := by
  constructor
  · rw [word_segment_ab W ij₀,c₀]; abel
  · rw [word_segment_ab W ij₁,c₁]; abel

end Foundations.Substitutions.WilsonTick
