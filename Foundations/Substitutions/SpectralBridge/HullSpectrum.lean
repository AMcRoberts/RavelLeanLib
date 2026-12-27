import Foundations.Substitutions.SpectralBridge.HullObservables

/-! Pure point spectrum of the actual tiling flow from small mismatch.

`SmallMismatch` is a purely combinatorial statement about tile starts: with bounded
gaps there are translations for which every tiling differs from its translate in few
places, uniformly. It gives pure point `L²` spectrum of the translation flow on the
physical tiling space for every invariant probability measure. -/

namespace SpectralBridge.HullSpectrum

set_option linter.unusedSectionVars false

open Foundations Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory Topology SpectralBridge.HullObservables

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : A → List A} {ell : A → ℝ}

/-- Bounded-gap translations with uniformly few mismatched tile starts. -/
def SmallMismatch (σ : A → List A) (ell : A → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℝ, ∃ τ : ℝ, τ ≤ t ∧ t ≤ τ + L ∧
  ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ (T : PhysicalTiling σ ell) (a : A), ((mismatch τ T a ∩ Set.Icc 0 R).ncard : ℝ) ≤ ε * R

/-- A tent observable as a complex continuous function. -/
noncomputable def tentObs (a : A) (p r : ℝ) : C(PhysicalTiling σ ell,ℂ) :=
  ⟨fun T => (obs a (tent p r) T : ℂ),Complex.continuous_ofReal.comp (obs_continuous a (tent_continuous p r) (tent_supp' p r))⟩

/-- Mean over integer times: invariance of the measure and few mismatches bound the mean-square change. -/
theorem tent_almostPeriodic (pos : ∀ a, 0 < ell a) (small : SmallMismatch σ ell) (μ : Measure (PhysicalTiling σ ell))
    [IsProbabilityMeasure μ] (preserving : ∀ t, MeasurePreserving ((physicalFlow σ ell).act t) μ μ) (a : A) (p r : ℝ) (r0 : 0 ≤ r) :
    AlmostPeriodicFlow.AlmostPeriodic (physicalFlow σ ell) μ (tentObs (σ := σ) (ell := ell) a p r) := by
  have := physical_source_compact σ ell pos
  intro ε ε0
  obtain ⟨w,hw⟩ := exists_nat_ge (2*r)
  obtain ⟨C,hC⟩ := (isCompact_univ (X := PhysicalTiling σ ell)).exists_bound_of_continuousOn
    (f := fun T => obs a (tent p r) T) (obs_continuous a (tent_continuous p r) (tent_supp' p r)).continuousOn
  have C0 : 0 ≤ 2*|C|+1 := by positivity
  obtain ⟨K,hK⟩ : ∃ K, K = (2*|C|+1)*r*(w+1)*(1+2*r)+1 := ⟨_,rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨L,hL⟩ := small (ε/K) (by positivity)
  refine ⟨L,fun t => ?_⟩
  obtain ⟨τ,h₁,h₂,R₀,few⟩ := hL t
  refine ⟨τ,h₁,h₂,?_⟩
  let g : PhysicalTiling σ ell → ℝ := fun T => |obs a (tent p r) ((physicalFlow σ ell).act τ T) - obs a (tent p r) T|^2
  have gc : Continuous g := by
    have c := obs_continuous (σ := σ) (ell := ell) a (tent_continuous p r) (tent_supp' p r)
    have c' := c.comp (physicalFlow_continuous σ ell τ)
    exact ((c'.sub c).abs).pow 2
  have g0 (T) : 0 ≤ g T := sq_nonneg _
  obtain ⟨N,hN⟩ := exists_nat_ge (max (R₀ + 1) 1)
  have N1 : (1:ℝ) ≤ N := (le_max_right _ _).trans hN
  have NR : R₀ ≤ N := by linarith [(le_max_left (R₀+1) 1).trans hN]
  -- one sample
  have one (T : PhysicalTiling σ ell) : g T ≤ (2*|C|+1) * (r * (mismatch τ T a ∩ Set.Icc (p-r) (p+r)).ncard) := by
    have ch := change_le (σ := σ) (ell := ell) a (tent_supp' p r) (b := r)
      (fun s => by rw [abs_of_nonneg (tent_nonneg p r s)]; exact tent_le p r s r0) τ T
    have b₁ := hC ((physicalFlow σ ell).act τ T) (Set.mem_univ _)
    have b₂ := hC T (Set.mem_univ _)
    rw [Real.norm_eq_abs] at b₁ b₂
    have big : |obs a (tent p r) ((physicalFlow σ ell).act τ T) - obs a (tent p r) T| ≤ 2*|C|+1 := by
      have := abs_sub (obs a (tent p r) ((physicalFlow σ ell).act τ T)) (obs a (tent p r) T)
      have := le_abs_self C
      linarith
    simp only [g]
    rw [pow_two]
    exact mul_le_mul big ch (abs_nonneg _) C0
  -- all samples of one tiling
  have all (T : PhysicalTiling σ ell) : ∑ j ∈ Finset.range N, g ((physicalFlow σ ell).act j T) ≤
      (2*|C|+1)*r*(w+1)*(ε/K*(N+2*r)) := by
    have s₁ : ∑ j ∈ Finset.range N, g ((physicalFlow σ ell).act j T) ≤
        ∑ j ∈ Finset.range N, (2*|C|+1) * (r * (mismatch τ T a ∩ Set.Icc ((p-r)+j) ((p+r)+j)).ncard) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := one ((physicalFlow σ ell).act j T)
      rwa [mismatch_move] at this
    refine s₁.trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum]
    have sl := sliding (mismatch τ T a) (p-r) (p+r) w N (by linarith) (mismatch_finite τ T a _ _)
    have total : ((mismatch τ T a ∩ Set.Icc (p-r) (p+r+N)).ncard : ℝ) ≤ ε/K*(N+2*r) := by
      have h := few (N+2*r) (by linarith) ((physicalFlow σ ell).act (p-r) T) a
      rw [mismatch_move] at h
      rwa [zero_add, show (N:ℝ)+2*r+(p-r) = p+r+N by ring] at h
    have sl' : ((∑ j ∈ Finset.range N, (mismatch τ T a ∩ Set.Icc ((p-r)+j) ((p+r)+j)).ncard : ℕ) : ℝ) ≤
        (w+1) * (ε/K*(N+2*r)) := by
      refine (Nat.cast_le.mpr sl).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left total (by positivity)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sl' r0) C0
    refine this.trans (le_of_eq ?_)
    ring
  -- integrate
  have intg : Integrable g μ := by
    refine Integrable.of_bound gc.aestronglyMeasurable ((2*|C|+1)^2) (Filter.Eventually.of_forall fun T => ?_)
    rw [Real.norm_of_nonneg (g0 T)]
    have b₁ := hC ((physicalFlow σ ell).act τ T) (Set.mem_univ _)
    have b₂ := hC T (Set.mem_univ _)
    rw [Real.norm_eq_abs] at b₁ b₂
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_sub (obs a (tent p r) ((physicalFlow σ ell).act τ T)) (obs a (tent p r) T)
    have := le_abs_self C
    linarith
  have inv (j : ℕ) : ∫ T, g ((physicalFlow σ ell).act j T) ∂μ = ∫ T, g T ∂μ := by
    have m := preserving (j:ℝ)
    conv_rhs => rw [← m.map_eq]
    rw [integral_map m.measurable.aemeasurable gc.aestronglyMeasurable]
  have sum : (N:ℝ) * ∫ T, g T ∂μ = ∫ T, ∑ j ∈ Finset.range N, g ((physicalFlow σ ell).act j T) ∂μ := by
    rw [integral_finsetSum]
    · simp only [inv]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro j _
      exact (preserving (j:ℝ)).integrable_comp_of_integrable intg
  have le : ∫ T, ∑ j ∈ Finset.range N, g ((physicalFlow σ ell).act j T) ∂μ ≤ (2*|C|+1)*r*(w+1)*(ε/K*(N+2*r)) := by
    have i : Integrable (fun T => ∑ j ∈ Finset.range N, g ((physicalFlow σ ell).act j T)) μ :=
      integrable_finsetSum _ fun j _ => (preserving (j:ℝ)).integrable_comp_of_integrable intg
    refine (integral_mono i (integrable_const _) all).trans (le_of_eq ?_)
    simp
  have fin : ∫ T, g T ∂μ ≤ ε := by
    have N0 : (0:ℝ) < N := by linarith
    have q : 0 < ε/K := by positivity
    have P0 : 0 ≤ (2*|C|+1)*r*(w+1) := by positivity
    have b : (N:ℝ)+2*r ≤ N*(1+2*r) := by
      linear_combination 2 * mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr (Nat.cast_pos.mp N0)) r0
    have c : (2*|C|+1)*r*(w+1)*(ε/K*(N+2*r)) ≤ N*ε := by
      calc (2*|C|+1)*r*(w+1)*(ε/K*(N+2*r)) ≤ (2*|C|+1)*r*(w+1)*(ε/K*(N*(1+2*r))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b q.le) P0
        _ = N*((ε/K)*((2*|C|+1)*r*(w+1)*(1+2*r))) := by ring
        _ ≤ N*((ε/K)*K) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ q.le) N0.le
            rw [hK]; linarith
        _ = N*ε := by field_simp
    have : (N:ℝ) * ∫ T, g T ∂μ ≤ N*ε := by rw [sum]; exact le.trans c
    exact le_of_mul_le_mul_left this N0
  refine le_trans (le_of_eq ?_) fin
  refine integral_congr_ae (Filter.Eventually.of_forall fun T => ?_)
  simp only [g, tentObs, ContinuousMap.coe_mk]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Pure point `L²` spectrum of the translation flow on the actual physical tiling space,
for every invariant probability measure. -/
theorem pureDiscrete_of_smallMismatch (pos : ∀ a, 0 < ell a) (small : SmallMismatch σ ell)
    (μ : Measure (PhysicalTiling σ ell)) [IsProbabilityMeasure μ]
    (preserving : ∀ t, MeasurePreserving ((physicalFlow σ ell).act t) μ μ) :
    PureDiscreteSpectra (flowProfile (physicalFlow σ ell) μ preserving) := by
  have := physical_source_compact σ ell pos
  have := hull_metrizable (σ := σ) pos
  letI := TopologicalSpace.metrizableSpaceMetric (PhysicalTiling σ ell)
  refine AlmostPeriodicFlow.pureDiscrete (physicalFlow σ ell) (physicalFlow_continuous σ ell) μ preserving
    (physicalFlow_orbit_continuous σ ell) fun T S ne => ?_
  obtain ⟨a,p,r,d⟩ := separate ne
  by_cases r0 : (0:ℝ) ≤ r
  · refine ⟨tentObs a p r,tent_almostPeriodic pos small μ preserving a p r r0,fun e => d ?_⟩
    exact Complex.ofReal_injective e
  · exfalso
    apply d
    have z : ∀ x, tent (p:ℝ) (r:ℝ) x = 0 := fun x => max_eq_left (by linarith [abs_nonneg (x-(p:ℝ))])
    simp [obs, z]

end SpectralBridge.HullSpectrum
