import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryDecode

/-! # Wilson half amplitudes as the coordinates of one observation law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace History
variable {l : ℕ+} {h : ℕ}
  (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem half_cont (β : ℝ) (F : C(Configuration g l,ℝ)) :
    Continuous (halfAmplitude (h := h) haar β F) := by
  let A := fun q : PlaneValues g l h × HalfValues g l h => reconS q.2 1 q.1
  have ca : Continuous A := reconS_continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have ce : Continuous (fun q : PlaneValues g l h × HalfValues g l h => posES q.2 q.1) := by
    unfold posES
    refine continuous_finsetSum _ fun p _ => ?_
    by_cases e : plaqPosS h p
    · simp only [if_pos e]
      exact (plaqEnergy_continuous _ _).comp ca
    · simp only [if_neg e]
      exact continuous_const
  have z := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : PosLinkS (l := l) h => haar)
    (f := fun Z X => Real.exp (-β * posES X Z) * F (reconS X 1 Z))
    ((Real.continuous_exp.comp (ce.const_mul _)).mul (F.continuous.comp ca)) isCompact_univ
  rw [Measure.restrict_univ] at z
  exact z

theorem plane_cont : Continuous (fun Z : PlaneValues g l h => planeES Z) := by
  have ca : Continuous (fun Z : PlaneValues g l h => reconS 1 1 Z) :=
    reconS_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  unfold planeES
  refine continuous_finsetSum _ fun p _ => ?_
  by_cases e : plaqPlaneS h p
  · simp only [if_pos e]
    exact (plaqEnergy_continuous _ _).comp ca
  · simp only [if_neg e]
    exact continuous_const

def amplitude (h : ℕ) (β : ℝ) (F : C(Configuration g l,ℝ)) : C(PlaneValues g l h,ℝ) :=
  ⟨fun Z => Real.sqrt (Real.exp (-β * planeES Z) / wilsonPartition l β haar) *
    halfAmplitude haar β F Z,
    ((Real.continuous_exp.comp (plane_cont.const_mul _)).div_const _).sqrt.mul
      (half_cont haar β F)⟩

def prior (l : ℕ+) (h : ℕ) : Measure (PlaneValues g l h) :=
  Measure.pi fun _ => haar

instance prior_probability (l : ℕ+) (h : ℕ) : IsProbabilityMeasure (prior haar l h) := by
  unfold prior
  infer_instance

theorem plane_gram_eq (h : ℕ) (β : ℝ) (F : ℕ → C(Configuration g l,ℝ)) (i j : ℕ) :
    gram (prior haar l h) (fun a => amplitude haar h β (F a)) i j =
      planeBilinear haar h β (F i) (F j) := by
  unfold gram planeBilinear prior
  apply integral_congr_ae
  filter_upwards with Z
  let a := Real.exp (-β * planeES Z) / wilsonPartition l β haar
  have ha : 0 ≤ a := div_nonneg (Real.exp_pos _).le (wilsonPartition_pos _ _ haar).le
  change Real.sqrt a * halfAmplitude haar β (F i) Z *
    (Real.sqrt a * halfAmplitude haar β (F j) Z) = a * _
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt ha]

abbrev Schedule (g : GaugeGroup) (slope : ℝ) :=
  ∀ N p : ℕ, ℕ → C(Config g slope N p,ℝ)

def wilson (F : Schedule g slope) (N p : ℕ) : Law :=
  let W := ravelWilsonFamily g slope
  letI : IsProbabilityMeasure W.haar := W.probability
  observation (prior W.haar (ravelLattice g slope N p) ((p+1)*(N+2)))
    (fun i => amplitude W.haar ((p+1)*(N+2)) (W.beta N p) (F N p i)) N

def kernel (F : Schedule g slope) (N p i j : ℕ) :=
  plane g slope N p (F N p i) (F N p j)

theorem records_wilson (F : Schedule g slope) (N p : ℕ) :
    Records (wilson F N p) (kernel F N p) N := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have e : kernel F N p = gram (prior W.haar (ravelLattice g slope N p) ((p+1)*(N+2)))
      (fun i => amplitude W.haar ((p+1)*(N+2)) (W.beta N p) (F N p i)) :=
    funext fun i => funext fun j => (plane_gram_eq W.haar _ _ (F N p) i j).symm
  rw [e]
  exact observation_records _ _ _

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
