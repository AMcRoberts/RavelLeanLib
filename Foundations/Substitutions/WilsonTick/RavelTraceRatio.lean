import Foundations.Substitutions.WilsonTick.RavelFullPair

/-! # Exact transfer of the four-axis normalization back to the axial normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ}

def pairRatio (g : GaugeGroup) (slope : ℝ) (N : ℕ) := (boxCost g slope N)⁻¹

theorem ratio_range (g : GaugeGroup) (slope : ℝ) (N : ℕ) :
    0 < pairRatio g slope N ∧ pairRatio g slope N ≤ 1 :=
  ⟨inv_pos.mpr (boxCost_pos _ _ _),inv_le_one_of_one_le₀ (boxCost_one _ _ _)⟩

theorem ratio_moment (x : Fin 2 → Site (ravelLattice g slope N p)) :
    (balancedFamily g slope).finiteMoment N p traceLabels x =
    (pairRatio g slope N : ℂ) * (criticalFamily g slope).finiteMoment N p traceLabels x := by
  have e (Z : ℕ → ℝ) : (ravelTraceWilsonFamily g slope Z).finiteMoment N p traceLabels x =
      (traceDisplacement g slope Z N p (x 1-x 0) : ℂ) :=
    (congrArg ((ravelTraceWilsonFamily g slope Z).finiteMoment N p traceLabels)
      (show x = ![x 0,x 1] by funext i; fin_cases i <;> rfl)).trans
        (ravelTraceMoment_at_pair (g := g) slope Z N p (x 0) (x 1))
  refine (e _).trans (Eq.trans ?_ (congrArg ((pairRatio g slope N:ℂ) * ·)
    (e (traceNormalization g slope)).symm))
  unfold traceDisplacement
  dsimp only
  rw [balancedZ_sq,← Complex.ofReal_mul,pairRatio,div_eq_inv_mul,mul_assoc]

theorem ratio_smear (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (t : WilsonFamily.SeparatedTest 2) :
    (balancedFamily g slope).smear N p traceLabels t =
      (pairRatio g slope N:ℂ) * (criticalFamily g slope).smear N p traceLabels t := by
  unfold WilsonFamily.smear
  rw [mul_left_comm (pairRatio g slope N:ℂ)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ratio_moment (g := g) (slope := slope) (N := N) (p := p) x,mul_left_comm]
  rfl

theorem FullTracePair.recover {m o : ℕ → ℕ} {hm : StrictMono m} {G : Points 2 → ℂ}
    (L : FullTracePair g slope (balancedZ g slope) m hm o G)
    {a : ℝ} (ha : 0 < a) (ratio : Tendsto (fun i => pairRatio g slope (m i)) atTop (𝓝 a)) :
    FullTracePair g slope (traceNormalization g slope) m hm o (fun x => G x / a) := by
  refine ⟨(L.1.aemeasurable.div aemeasurable_const).aestronglyMeasurable,fun t => ?_⟩
  obtain ⟨hi,ok,r,h,v⟩ := L.2 t
  have e : (fun x => t x * (G x / (a:ℂ))) = fun x => (t x * G x) / a :=
    funext fun x => (mul_div_assoc _ _ _).symm
  refine ⟨e.symm ▸ (hi.div_const (a:ℂ)),ok,fun p => r p / a,?_,?_⟩
  · intro p hp
    refine ((h p hp).div ((Complex.continuous_ofReal.tendsto _).comp ratio)
      (Complex.ofReal_ne_zero.mpr ha.ne')).congr fun i => ?_
    change (balancedFamily g slope).smear (m i) p traceLabels t / (pairRatio g slope (m i) : ℂ) = _
    rw [ratio_smear,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ratio_range _ _ _).1.ne')]
    rfl
  · rw [e,integral_div]
    exact v.div_const _

theorem ratio_subsequence (g : GaugeGroup) (slope : ℝ) :
    ∃ a ∈ Icc (0:ℝ) 1, ∃ m : ℕ → ℕ, StrictMono m ∧
      Tendsto (fun i => pairRatio g slope (m i)) atTop (𝓝 a) :=
  isCompact_Icc.tendsto_subseq (fun i => show pairRatio g slope i ∈ Icc (0:ℝ) 1 from
    ⟨(ratio_range _ _ _).1.le,(ratio_range _ _ _).2⟩)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.FullTracePair.recover
