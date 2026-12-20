import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryExistence

/-! # The physical probability is the limit of the original Wilson pushforwards -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}

abbrev Plane (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  PlaneValues g (ravelLattice g slope N p) ((p+1)*(N+2))

def planeRead (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (U : Config g slope N p) :
    Plane g slope N p := planePart U

theorem planeRead_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    Continuous (planeRead g slope N p) :=
  continuous_pi fun i => continuous_apply i.val

theorem boundary_integral (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (f : C(Plane g slope N p,ℝ)) :
    let W := ravelWilsonFamily g slope
    letI : IsProbabilityMeasure W.haar := W.probability
    (∫ Z, (amplitude W.haar ((p+1)*(N+2)) (W.beta N p)
      (1 : C(Config g slope N p,ℝ)) Z)^2 * f Z
        ∂prior W.haar (ravelLattice g slope N p) ((p+1)*(N+2))) =
      ∫ U, f (planeRead g slope N p U) ∂law g slope N p := by
  intro W
  have prob : IsProbabilityMeasure W.haar := W.probability
  let B := fun U => f (planeRead g slope N p U)
  have cb : Continuous B := f.continuous.comp (planeRead_cont _ _ _ _)
  have hb : PlaneLocal g slope N p B := by
    intro U V e
    exact congrArg f (funext fun z => e z.val (Or.inr z.property))
  refine Eq.trans ?_ (plane_one cb hb)
  unfold plane planeBilinear prior
  apply integral_congr_ae
  filter_upwards with Z
  let l := ravelLattice g slope N p
  let h := (p+1)*(N+2)
  let β := W.beta N p
  let I := fun _ : Config g slope N p => (1:ℝ)
  have half : halfAmplitude W.haar β B Z = halfAmplitude W.haar β I Z * f Z := by
    unfold halfAmplitude
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with X
    have e : planeRead g slope N p (reconS X 1 Z) = Z := by
      funext z
      exact reconS_plane z.property
    unfold B I
    rw [e,mul_one]
  let a := Real.exp (-β * planeES Z) / wilsonPartition l β W.haar
  have ap : 0 ≤ a := div_nonneg (Real.exp_pos _).le (wilsonPartition_pos _ _ W.haar).le
  change (Real.sqrt a * halfAmplitude W.haar β I Z)^2 * f Z =
    a * (halfAmplitude W.haar β B Z * halfAmplitude W.haar β I Z)
  rw [mul_pow,Real.sq_sqrt ap,half]
  ring

def coordinates (T : Family g slope) (N p : ℕ) : C(Plane g slope N p,Cube) :=
  let W := ravelWilsonFamily g slope
  letI : IsProbabilityMeasure W.haar := W.probability
  ⟨_,encode_cont (prior W.haar (ravelLattice g slope N p) ((p+1)*(N+2)))
    (fun i => amplitude W.haar ((p+1)*(N+2)) (W.beta N p) (source T N p i)) N⟩

def sample (T : Family g slope) (N p : ℕ) : C(Config g slope N p,Cube) :=
  (coordinates T N p).comp ⟨_,planeRead_cont _ _ _ _⟩

theorem sample_identity (T : Family g slope) {N : ℕ} (hn : 0 < N) (p : ℕ) (f : C(Cube,ℝ)) :
    (∫ x, vacuum x * f x ∂(wilson (source T) N p : Measure Cube)) =
      ∫ U, f (sample T N p U) ∂law g slope N p := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let μ := prior W.haar (ravelLattice g slope N p) ((p+1)*(N+2))
  let X := fun i => amplitude W.haar ((p+1)*(N+2)) (W.beta N p) (source T N p i)
  have unit : gram μ X 0 0 = 1 :=
    (plane_gram_eq W.haar _ _ (source T N p) 0 0).trans (kernel_zero T N p)
  refine (undo_weight μ X hn unit f).trans ?_
  have e : source T N p 0 = 1 := ContinuousMap.ext fun x => congrFun (source_zero T N p) x
  have e' : X 0 = amplitude W.haar ((p+1)*(N+2)) (W.beta N p) (1 : C(Config g slope N p,ℝ)) :=
    congrArg (amplitude W.haar _ _) e
  rw [e']
  exact boundary_integral g slope N p (f.comp (coordinates T N p))
end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
