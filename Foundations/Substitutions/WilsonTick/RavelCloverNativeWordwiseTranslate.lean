import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseReduction

/-! # Translation covariance of the full Wilson basis -/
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

variable {n : ℕ}

theorem moment_translate {slope : ℝ} (hs : 0 < slope) (N p : ℕ)
    (v : Fin n → Token) (y : Fin n → Site (ravelLattice g slope N p))
    (x : Site (ravelLattice g slope N p)) :
    (family g slope).finiteMoment N p v (fun i => y i + x) =
      (family g slope).finiteMoment N p v y := by
  let C := family g slope
  have : IsProbabilityMeasure C.haar := C.probability
  let F (U : Configuration g (ravelLattice g slope N p)) :=
    ∏ i, C.insertion N p (v i) (y i) U
  have hF : Continuous F := continuous_finsetProd _ fun i _ =>
    (regular g hs).continuous N p (v i) (y i)
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  have ht : (∫ U, F (shiftConf x U) ∂μ) = ∫ U, F U ∂μ := by
    rw [← integral_map (shiftConf_continuous x).measurable.aemeasurable hF.aestronglyMeasurable]
    unfold μ
    rw [wilsonLaw_map_shiftConf]
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  refine Eventually.of_forall fun U => Finset.prod_congr rfl fun i _ => ?_
  change Configuration g (ravelLattice g slope N p) at U
  change C.insertion N p (v i) (y i + x) U = C.insertion N p (v i) (y i) (shiftConf x U)
  have cl (c : ℂ) :
      (cloverFamily g slope).insertion N p (.inr c) (y i + x) U =
      (cloverFamily g slope).insertion N p (.inr c) (y i) (shiftConf x U) := by
    exact congrArg (fun r => c * Complex.ofReal (traceNormalization g slope N *
      (r - sliceMean μ))) (clover_shift (y i) x U).symm
  rcases v i with ((v|c)|c)
  · cases v with
    | zeroInDegree => rfl
    | trace c =>
      change c * ravelTraceInsertion slope (traceNormalization g slope) N p (y i + x) U =
        c * ravelTraceInsertion slope (traceNormalization g slope) N p (y i) (shiftConf x U)
      simp only [ravelTraceInsertion,symE_shift]
    | plaquette c =>
      change (∑ d, c d * plaqTrace d (y i + x) U) = ∑ d, c d * plaqTrace d (y i) (shiftConf x U)
      simp only [plaqTrace,plaquette_shift]
  · exact cl c
  · exact congrArg (fun z => (factor g slope N p : ℂ) * z) (cl c)

theorem relative_full (hs : 0 < slope) (v : Fin (n+1) → Token)
    (t : WilsonFamily.SeparatedTest (n+1)) (N p : ℕ) :
    full g slope v t N p = relativeSmear (family g slope) N p v t :=
  smear_eq_relative _ _ _ _ _ (moment_translate hs N p v)

def orbitWeight (g : GaugeGroup) (slope : ℝ)
    (t : WilsonFamily.SeparatedTest (n+1)) (N p : ℕ) (z : Sites g slope N p n) :=
  ∑ x : Site (ravelLattice g slope N p),
    ‖Recut.testWeights g slope t N p (fun i => traceOffsets z i + x)‖

theorem orbit_nn (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest (n+1))
    (N p : ℕ) (z : Sites g slope N p n) : 0 ≤ orbitWeight g slope t N p z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem supported {t : WilsonFamily.SeparatedTest (n+1)} {z : Sites g slope N p n}
    (h : orbitWeight g slope t N p z ≠ 0) :
    Function.Injective (traceOffsets z) ∧ ∃ x : Site (ravelLattice g slope N p),
      t (locate (family g slope) N p (fun i => traceOffsets z i + x)) ≠ 0 := by
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have non : t (locate (family g slope) N p (fun i => traceOffsets z i + x)) ≠ 0 := by
    intro e
    apply hx
    change ‖((family g slope).mesh N : ℂ)^(4*(n+1)) *
      t (locate (family g slope) N p (fun i => traceOffsets z i + x))‖ = 0
    rw [e,mul_zero,norm_zero]
  refine ⟨?_,x,non⟩
  have inj := t.tsupport_subset (subset_tsupport _ non)
  intro i j e
  apply inj
  change (family g slope).place N p (traceOffsets z i + x) =
    (family g slope).place N p (traceOffsets z j + x)
  rw [e]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
