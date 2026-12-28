import research.CausalCylinderFourier
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem limit_probability (μ : ℕ → ProbabilityMeasure E)
    (f : E → ℂ) (cont : ContinuousAt f 0)
    (lim : ∀ a, Tendsto (fun n => charFun (μ n : Measure E) a) atTop (𝓝 (f a))) :
    ∃ ν : ProbabilityMeasure E, ∀ a, charFun (ν : Measure E) a = f a := by
  have tight := isTightMeasureSet_of_tendsto_charFun cont lim
  have compact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using tight)
  obtain ⟨ν,_,r,hr,sub⟩ := compact.tendsto_subseq (x := μ)
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨ν,fun a => tendsto_nhds_unique ?_ ((lim a).comp hr.tendsto_atTop)⟩
  exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp sub a

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem weighted_char (μ : Measure E) (w : ℝ≥0) (a : E) :
    charFun (w • μ) a = (w:ℂ) * charFun μ a := by
  rw [charFun_apply,charFun_apply,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul]

theorem limit_measure (μ : ℕ → Measure E) [∀ n, IsFiniteMeasure (μ n)]
    (f : E → ℂ) (cont : ContinuousAt f 0) {m : ℝ} (pos : 0 < m)
    (total : ∀ n, (μ n).real Set.univ = m)
    (lim : ∀ a, Tendsto (fun n => charFun (μ n) a) atTop (𝓝 (f a))) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ ∀ a, charFun ν a = f a := by
  let w : ℝ≥0 := ⟨m,pos.le⟩
  have nz : w ≠ 0 := (show 0 < w from pos).ne'
  have norm (n : ℕ) : IsProbabilityMeasure (w⁻¹ • μ n) := by
    constructor
    have mass : μ n Set.univ = (w : ℝ≥0∞) := by
      rw [← ofReal_measureReal, total]
      exact ENNReal.ofReal_eq_coe_nnreal pos.le
    rw [Measure.smul_apply,mass]
    change (↑w⁻¹ : ℝ≥0∞) * ↑w = 1
    rw [← ENNReal.coe_mul,inv_mul_cancel₀ nz,ENNReal.coe_one]
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨_,norm n⟩
  obtain ⟨ν,h⟩ := limit_probability P (fun a => (↑w⁻¹:ℂ) * f a) (cont.const_mul _)
    (fun a => ((lim a).const_mul (↑w⁻¹:ℂ)).congr fun n => (weighted_char (μ n) w⁻¹ a).symm)
  refine ⟨w • (ν : Measure E),inferInstance,fun a => ?_⟩
  rw [weighted_char,h,← mul_assoc,← Complex.ofReal_mul,← NNReal.coe_mul,mul_inv_cancel₀ nz]
  simp
#print axioms limit_measure

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

