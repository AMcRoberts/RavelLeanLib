import Foundations.Substitutions.WilsonTick.PhaseDifferenceTable
import Foundations.Substitutions.WilsonTick.PhaseWilsonFamily

/-! # Construct the separated Wilson comparisons for reflected words -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {n : ℕ}


open scoped NNReal
variable (T : Hierarchy C) {G : YM.Gauge} {L : YM.Register G} {a : YM.Axis}
  {ι : Type} [Fintype ι]

/-- The labels refer to the same separated words in the public hierarchy
and the phase tables. No estimate or approximation is included. -/
def Realizes (S : T.Character → YM.Table L) (tag : L.Token → T.Tag) : Prop :=
  ∀ i (w : L.Word), YM.Word.distinct w →
    T.correlation (some i) (tag ∘ YM.Word.tokens w) (YM.Word.positions w) = (S i).expect w

def pairPoint (tag : L.Token → T.Tag) (x y : YM.OS.Future L a) (t : ℝ) (c : ℂ) :
    Point T :=
  let w := YM.Word.reflect x.val a ++ (YM.OS.travel y t.toNNReal).val
  ⟨w.length,tag ∘ YM.Word.tokens w,YM.Word.positions w,
    YM.Word.twoSides x.property (YM.OS.travel y t.toNNReal).property,c⟩

def shiftedPoints (tag : L.Token → T.Tag) (x : ι → YM.OS.Future L a) (c : ι → ℂ)
    (t : ℝ) (k : Fin 3 × ι × ι) : Point T :=
  let s := ![t,t+1,t+1+1] k.1
  let b : ℂ := ![(1:ℂ),-2,1] k.1
  pairPoint T tag (x k.2.1) (x k.2.2) s (b * (star (c k.2.1) * c k.2.2))

variable {S : T.Character → YM.Table L} {tag : L.Token → T.Tag}

theorem eval_point (e : Realizes T S tag) (i : T.Character) (x y : YM.OS.Future L a)
    (t : ℝ) (c : ℂ) :
    (pairPoint T tag x y t c).eval T (some i) =
      c * (S i).gram a x.val (YM.OS.travel y t.toNNReal).val := by
  exact congrArg (c * ·) (e i _ (YM.Word.twoSides x.property (YM.OS.travel y t.toNNReal).property))

theorem eval_shifted (e : Realizes T S tag) (i : T.Character)
    (x : ι → YM.OS.Future L a) (c : ι → ℂ) (t : ℝ) :
    actual T (shiftedPoints T tag x c t) (some i) =
      second (combination (S i) x c) 1 t := by
  let Z := fun u : ℝ => ∑ j, ∑ k, star (c j) * c k *
    (S i).gram a (x j).val (YM.OS.travel (x k) u.toNNReal).val
  have aux (u : ℝ) (b : ℂ) :
      (∑ j, ∑ k, (pairPoint T tag (x j) (x k) u (b * (star (c j) * c k))).eval T (some i)) =
        b * Z u := by
    unfold Z
    simp_rw [eval_point T e,Finset.mul_sum,mul_assoc]
  unfold actual
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type,shiftedPoints,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,aux]
  change ((1:ℂ)*Z t + (-2)*Z (t+1) + 1*Z (t+1+1)).re =
    (Z t).re - (Z (t+1)).re - ((Z (t+1)).re - (Z (t+1+1)).re)
  simp [Complex.mul_re]
  ring

theorem continuous_words (h : T.Reconstructed) (e : Realizes T S tag)
    (w : L.Word) (hw : YM.Word.distinct w) : Continuous fun i => (S i).expect w := by
  simp_rw [← e _ w hw]
  exact h.characterContinuity _ _ hw

omit [Fintype ι] in
theorem placements_exist (h : T.Reconstructed)
    (p : ι → Point T) {r : ℝ} (hr : 0 < r) :
    Nonempty (∀ k, Placement T (p k) r) :=
  ⟨fun k => Classical.choice (place T h (p k) hr)⟩

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
