import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryBoundary

/-! # Normalized correlations at all word lengths on the same probability space -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}

def unitRead (i : ℕ) (x : Cube) := (x i).val / Real.sqrt (budget i)

def normWord (T : Family g slope) (N p i j : ℕ) :=
  readWord T N p i j /
    ((Real.sqrt (1+(readWord T N p i i).re) * Real.sqrt (1+(readWord T N p j j).re) : ℝ) : ℂ)

theorem norm_eq (ν : Law) (i j : ℕ) :
    entry ν i j / (Real.sqrt (budget i) * Real.sqrt (budget j)) =
      ∫ x, unitRead i x * unitRead j x ∂(ν : Measure Cube) := by
  simp only [entry,unitRead,div_mul_div_comm,integral_div]
  rfl

theorem Records.normal {A : Law} {B : ℕ → ℕ → ℝ} {N i j : ℕ} (h : Records A B N)
    (hi : i < N) (hj : j < N) :
    B i j / (Real.sqrt (1+B i i) * Real.sqrt (1+B j j)) =
      entry A i j / (Real.sqrt (budget i) * Real.sqrt (budget j)) := by
  rw [← h.balance hi,← h.balance hj,Real.sqrt_mul (h.finite i hi).le,
    Real.sqrt_mul (h.finite j hj).le,← h.read i hi j hj,decode]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem all_normal (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {T : Family g slope} (v : Ordered (wilson (observe T)) m o row ν) (i j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => normWord T (m a.2) (o a.1) i j)
      nested (𝓝 ((∫ x, unitRead i x * unitRead j x ∂(ν : Measure Cube) : ℝ) : ℂ)) := by
  rw [← norm_eq]
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  have t := (entry_limit v.limit i j).div_const (Real.sqrt (budget i) * Real.sqrt (budget j))
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp t).congr' ?_
  filter_upwards [top.eventually_gt_atTop i,top.eventually_gt_atTop j,
    word_entry hg hs L T i i,word_entry hg hs L T j j,word_entry hg hs L T i j]
    with a hi hj ii jj ij
  simp only [Function.comp_apply,normWord,ij,ii,jj,Complex.ofReal_re,← Complex.ofReal_div]
  exact congrArg Complex.ofReal ((records_wilson (observe T) (m a.2) (o a.1)).normal hi hj).symm

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
