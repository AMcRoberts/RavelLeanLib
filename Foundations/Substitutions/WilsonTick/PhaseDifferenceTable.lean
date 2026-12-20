import Foundations.Substitutions.WilsonTick.PhaseDifferenceTransfer

/-! # Reflection comparison for finite superpositions of arbitrary future words -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set YM YM.OS YM.Word
open scoped NNReal InnerProductSpace
noncomputable section
variable {G : Gauge} {L : Register G} {a : Axis} {S : Table L}
  {ι : Type} [Fintype ι]

def combination (S : Table L) (x : ι → Future L a) (c : ι → ℂ) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, star (c i) * c j * S.gram a (x i).val (travel (x j) t.toNNReal).val).re

theorem combination_reflected (h : S.Hierarchy) (x : ι → Future L a) (c : ι → ℂ) :
    Reflected (combination S x c) := by
  obtain ⟨X⟩ := schwinger_ready (a := a) h
  let v (t : ℝ) := ∑ i, c i • X.plant (travel (x i) t.toNNReal)
  refine ⟨X.H,v,fun s t hs ht => ?_⟩
  simp only [v,combination,sum_inner,inner_sum,inner_smul_left,inner_smul_right,X.measure,
    Real.toNNReal_add hs.le ht.le,Complex.star_def,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sym_time h.translations a (x i) (travel (x j) t.toNNReal),travel_travel]
  ring

variable {Ω : Type*} [MetricSpace Ω] {T : Ω → Table L}

theorem combination_cont
    (cont : ∀ w : L.Word, distinct w → Continuous fun i => (T i).expect w)
    (x : ι → Future L a) (c : ι → ℂ) (t : ℝ) :
    Continuous (fun i => combination (T i) x c t) := by
  apply Complex.continuous_re.comp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (cont _ (twoSides (x i).property (travel (x j) t.toNNReal).property)).const_mul _

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.combination_reflected
