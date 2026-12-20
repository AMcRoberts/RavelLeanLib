import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonPlanes

/-! # Exact first moment of the reflected Gram determinants

The terminal step and the changes of the earlier exit fractions are
separate nonnegative contributions. Each change uses a two-by-two
reflection determinant and the second difference from the vacuum leg.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {N p l r : ℕ}

def determinant (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :=
  let X := UV.oddRead g slope N p
  X q * X (q+2) - X (q+1)^2

def secondDiff (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :=
  let X := UV.oddRead g slope N p
  X q - 2*X (q+1) + X (q+2)

def curvature (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :=
  (determinant g slope N p q + secondDiff g slope N p q) /
    (remain g slope N p q * remain g slope N p (q+1))

theorem curvature_split (hs : 0 < slope) {q : ℕ} (lo : 1 ≤ q)
    (hi : 2*(q+2)+1 ≤ (p+1)*(N+2)) :
    0 ≤ determinant g slope N p q ∧ 0 ≤ secondDiff g slope N p q ∧
    hazard g slope N p q - hazard g slope N p (q+1) =
      curvature g slope N p q ∧ 0 ≤ curvature g slope N p q := by
  have u := remain_pos (g := g) hs (N := N) (p := p) lo (by omega)
  have v := remain_pos (g := g) hs (N := N) (p := p) (by omega : 1 ≤ q+1) (by omega)
  have sq := UV.reflect_three (g := g) hs lo (Nat.le_succ q) (Nat.le_succ (q+1)) hi (by omega)
  have dr := UV.drop_order (g := g) hs lo (Nat.le_succ q) hi
  have det : 0 ≤ determinant g slope N p q := sub_nonneg.mpr sq
  have sec : 0 ≤ secondDiff g slope N p q := by
    unfold secondDiff
    linarith only [dr]
  refine ⟨det,sec,?_,div_nonneg (add_nonneg det sec) (mul_pos u v).le⟩
  unfold curvature hazard
  field_simp
  unfold remain determinant secondDiff UV.oddRead
  ring

/-- The vacuum contribution is strictly positive at any genuine drop,
even if the unaugmented reflection determinant vanishes. -/
theorem drop_forces_bend (hs : 0 < slope) {q : ℕ} (lo : 1 ≤ q)
    (hi : 2*(q+2)+1 ≤ (p+1)*(N+2)) :
    let X := UV.oddRead g slope N p
    (X q - X (q+1))^2 ≤ X q * secondDiff g slope N p q := by
  have d := (curvature_split (g := g) hs lo hi).1
  unfold determinant at d
  dsimp only [secondDiff]
  linarith only [d]

def weightedBend (g : GaugeGroup) (slope : ℝ) (N p l r : ℕ) :=
  ∑ q ∈ Finset.Ico l (r-1), ((q+1-l:ℕ):ℝ) * curvature g slope N p q

def endPart (g : GaugeGroup) (slope : ℝ) (N p l r : ℕ) :=
  ((r-l:ℕ):ℝ) * hazard g slope N p (r-1)

theorem strip_exact (hs : 0 < slope) (low : 1 ≤ l) (lr : l < r)
    (hi : 2*r+1 ≤ (p+1)*(N+2)) :
    (∑ q ∈ Finset.Ico l r, hazard g slope N p q) =
      endPart g slope N p l r + weightedBend g slope N p l r := by
  induction r,lr using Nat.le_induction with
  | base => simp [endPart,weightedBend]
  | succ r lr ih =>
    have prev := ih (by omega)
    have e := (curvature_split (g := g) hs
      (by omega : 1 ≤ r-1) (N := N) (p := p) (by omega)).2.2.1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at e
    have split : weightedBend g slope N p l (r+1) =
        weightedBend g slope N p l r + ((r-l:ℕ):ℝ) * curvature g slope N p (r-1) := by
      unfold weightedBend
      rw [Nat.add_sub_cancel]
      have e' := Finset.sum_Ico_succ_top (show l ≤ r-1 by omega)
        (fun q => ((q+1-l:ℕ):ℝ) * curvature g slope N p q)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at e'
      exact e'
    rw [Finset.sum_Ico_succ_top (by omega),prev,split,← e,endPart,endPart,Nat.add_sub_cancel,
      show r+1-l=r-l+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

theorem strip_lower (hs : 0 < slope) (low : 1 ≤ l) (lr : l < r)
    (hi : 2*r+1 ≤ (p+1)*(N+2)) :
    (∑ q ∈ Finset.Ico l (r-1), ((q+1-l:ℕ):ℝ) *
      (determinant g slope N p q / (remain g slope N p q * remain g slope N p (q+1)))) ≤
      ∑ q ∈ Finset.Ico l r, hazard g slope N p q := by
  rw [strip_exact hs low lr hi]
  have terminal : 0 ≤ endPart g slope N p l r := mul_nonneg (by positivity)
    (hazard_range hs (by omega : 1 ≤ r-1) (by omega)).1
  apply le_trans _ (le_add_of_nonneg_left terminal)
  apply Finset.sum_le_sum
  intro q h
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
  have z := (curvature_split (g := g) hs (low.trans a) (N := N) (p := p) (by omega)).2.1
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_add_of_nonneg_right z)
    (mul_pos (remain_pos hs (low.trans a) (by omega))
      (remain_pos hs (by omega : 1 ≤ q+1) (by omega))).le) (Nat.cast_nonneg _)

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
