import Implementation.Substitutions.SourceHaarReturnCarrier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Exact overlap probabilities and the beta-dependent linear action

The full Archimedean--adic carrier times physical position has a proved
measure-preserving beta dilation. Construct its complex L2 linear isometry
directly. No outside Wigner theorem, quantum postulate, or finite-original-
module descent is assumed. Window Gram entries are genuine intersection
measures, not geometric approximants.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.Substitutions
open scoped InnerProductSpace ENNReal BoundedContinuousFunction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

abbrev SourceOverlapHilbert (p : SourceData) (μ : Measure (PT p)) :=
  Lp ℂ 2 (μ.prod (volume : Measure ℝ))

noncomputable def sourceJointHilbertAction (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure] : SourceOverlapHilbert p μ →ₗᵢ[ℂ] SourceOverlapHilbert p μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z : PT p × ℝ => (sourceΦ p z.1, p.domain.β*z.2))
    (source_joint_inflate_measurePreserving p μ)

theorem sourceJointHilbert_inner (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (f g : SourceOverlapHilbert p μ) :
    inner ℂ (sourceJointHilbertAction p μ f) (sourceJointHilbertAction p μ g) = inner ℂ f g :=
  (sourceJointHilbertAction p μ).inner_map_map f g

theorem sourceJointHilbert_difference_norm (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (f g : SourceOverlapHilbert p μ) :
    ‖sourceJointHilbertAction p μ f-sourceJointHilbertAction p μ g‖ = ‖f-g‖ := by
  rw [← map_sub, (sourceJointHilbertAction p μ).norm_map]

/-- Homogeneous ray-overlap expression. For unit vectors it is the squared
modulus of the inner product. Zero inputs cause no undefined ray assertion. -/
noncomputable def sourceOverlapProbability {p : SourceData} {μ : Measure (PT p)}
    (f g : SourceOverlapHilbert p μ) : ℝ :=
  ‖inner ℂ f g‖^2 / (‖f‖^2 * ‖g‖^2)

theorem sourceOverlapProbability_nonneg {p : SourceData} {μ : Measure (PT p)}
    (f g : SourceOverlapHilbert p μ) : 0 ≤ sourceOverlapProbability f g :=
  div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem sourceOverlapProbability_le_one {p : SourceData} {μ : Measure (PT p)}
    (f g : SourceOverlapHilbert p μ) : sourceOverlapProbability f g ≤ 1 := by
  by_cases hf : f = 0
  · simp [sourceOverlapProbability,hf]
  by_cases hg : g = 0
  · simp [sourceOverlapProbability,hg]
  have hp : 0 < ‖f‖^2*‖g‖^2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hf) 2) (pow_pos (norm_pos_iff.mpr hg) 2)
  apply (div_le_one hp).mpr
  calc
    ‖inner ℂ f g‖^2 ≤ (‖f‖*‖g‖)^2 := by
      gcongr
      exact norm_inner_le_norm f g
    _ = ‖f‖^2*‖g‖^2 := by ring

theorem sourceJointHilbert_probability (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (f g : SourceOverlapHilbert p μ) :
    sourceOverlapProbability (sourceJointHilbertAction p μ f) (sourceJointHilbertAction p μ g) =
      sourceOverlapProbability f g := by
  simp only [sourceOverlapProbability, sourceJointHilbert_inner,
    (sourceJointHilbertAction p μ).norm_map]

noncomputable def sourceEventVector (p : SourceData) (μ : Measure (PT p))
    (A : Set (PT p × ℝ)) (measurable : MeasurableSet A) (finiteMeasure : (μ.prod (volume : Measure ℝ)) A ≠ ∞) :
    SourceOverlapHilbert p μ := indicatorConstLp 2 measurable finiteMeasure (1 : ℂ)

theorem sourceEventVector_inner (p : SourceData) (μ : Measure (PT p))
    (A B : Set (PT p × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (fA : (μ.prod (volume : Measure ℝ)) A ≠ ∞) (fB : (μ.prod (volume : Measure ℝ)) B ≠ ∞) :
    inner ℂ (sourceEventVector p μ A hA fA) (sourceEventVector p μ B hB fB) =
      ((μ.prod (volume : Measure ℝ)).real (A ∩ B) : ℂ) :=
  L2.inner_indicatorConstLp_one_indicatorConstLp_one hA hB fA fB

theorem sourceEventVector_norm_sq (p : SourceData) (μ : Measure (PT p))
    (A : Set (PT p × ℝ)) (hA : MeasurableSet A) (fA : (μ.prod (volume : Measure ℝ)) A ≠ ∞) :
    ‖sourceEventVector p μ A hA fA‖^2 = (μ.prod (volume : Measure ℝ)).real A := by
  have h := sourceEventVector_inner p μ A A hA hA fA fA
  rw [inner_self_eq_norm_sq_to_K, Set.inter_self] at h
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  simpa only [norm_pow, RCLike.norm_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, abs_of_nonneg measureReal_nonneg] using hn

/-- The precise overlap kernel suggested by the ray-preservation viewpoint.
It uses the full joint Haar intersection, and is preserved by the action above.
No conclusion about original incidence factors follows from this formula alone. -/
theorem sourceEventVector_probability (p : SourceData) (μ : Measure (PT p))
    (A B : Set (PT p × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (fA : (μ.prod (volume : Measure ℝ)) A ≠ ∞) (fB : (μ.prod (volume : Measure ℝ)) B ≠ ∞) :
    sourceOverlapProbability (sourceEventVector p μ A hA fA) (sourceEventVector p μ B hB fB) =
      ((μ.prod (volume : Measure ℝ)).real (A ∩ B))^2 /
        ((μ.prod (volume : Measure ℝ)).real A * (μ.prod (volume : Measure ℝ)).real B) := by
  rw [sourceOverlapProbability, sourceEventVector_inner,
    sourceEventVector_norm_sq, sourceEventVector_norm_sq]
  simp

theorem sourceEventVector_difference_norm_sq (p : SourceData) (μ : Measure (PT p))
    (A B : Set (PT p × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (fA : (μ.prod (volume : Measure ℝ)) A ≠ ∞) (fB : (μ.prod (volume : Measure ℝ)) B ≠ ∞) :
    ‖sourceEventVector p μ A hA fA-sourceEventVector p μ B hB fB‖^2 =
      (μ.prod (volume : Measure ℝ)).real A + (μ.prod (volume : Measure ℝ)).real B -
        2*(μ.prod (volume : Measure ℝ)).real (A ∩ B) := by
  rw [norm_sub_sq (𝕜 := ℂ), sourceEventVector_norm_sq, sourceEventVector_norm_sq,
    sourceEventVector_inner]
  change (μ.prod (volume : Measure ℝ)).real A -
    2*(Complex.ofReal ((μ.prod (volume : Measure ℝ)).real (A ∩ B))).re +
      (μ.prod (volume : Measure ℝ)).real B = _
  rw [Complex.ofReal_re]
  ring

/-- The same beta dilation is an actual homeomorphism of the FULL carrier.
The inverse uses both contracting and expanding coordinates. -/
def sourceJointHomeomorph (p : SourceData) : (PT p × ℝ) ≃ₜ (PT p × ℝ) where
  toFun z := (sourceΦ p z.1, p.domain.β*z.2)
  invFun z := ((sourceΦ p).symm z.1, p.domain.β⁻¹*z.2)
  left_inv := by
    rintro ⟨z,t⟩
    apply Prod.ext
    · exact (sourceΦ p).symm_apply_apply z
    · change p.domain.β⁻¹*(p.domain.β*t) = t
      rw [← mul_assoc, inv_mul_cancel₀ (lt_trans zero_lt_one p.domain.one_lt).ne', one_mul]
  right_inv := by
    rintro ⟨z,t⟩
    apply Prod.ext
    · exact (sourceΦ p).apply_symm_apply z
    · change p.domain.β*(p.domain.β⁻¹*t) = t
      rw [← mul_assoc, mul_inv_cancel₀ (lt_trans zero_lt_one p.domain.one_lt).ne', one_mul]
  continuous_toFun := (sourceΦ_continuous p |>.comp continuous_fst).prodMk
    (continuous_const.mul continuous_snd)
  continuous_invFun := (sourceΦ_symm_continuous p |>.comp continuous_fst).prodMk
    (continuous_const.mul continuous_snd)

abbrev SourceContinuousObservables (p : SourceData) := (PT p × ℝ) →ᵇ ℂ

/-- A directly constructed star-algebra symmetry, stronger than just a
Jordan symmetry. This does not invoke Kadison's theorem as an axiom. -/
def sourceJointObservableAction (p : SourceData) :
    SourceContinuousObservables p ≃⋆ₐ[ℂ] SourceContinuousObservables p where
  toFun f := f.compContinuous (sourceJointHomeomorph p : C(PT p × ℝ, PT p × ℝ))
  invFun f := f.compContinuous ((sourceJointHomeomorph p).symm : C(PT p × ℝ, PT p × ℝ))
  left_inv f := by
    ext z
    exact congrArg f ((sourceJointHomeomorph p).apply_symm_apply z)
  right_inv f := by
    ext z
    exact congrArg f ((sourceJointHomeomorph p).symm_apply_apply z)
  map_mul' _ _ := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  map_star' _ := by ext z; rfl

theorem sourceJointObservable_norm (p : SourceData) (f : SourceContinuousObservables p) :
    ‖sourceJointObservableAction p f‖ = ‖f‖ := by
  apply le_antisymm
  · exact BoundedContinuousFunction.norm_compContinuous_le _ _
  · have h := BoundedContinuousFunction.norm_compContinuous_le
      (sourceJointObservableAction p f) ((sourceJointHomeomorph p).symm : C(PT p × ℝ, PT p × ℝ))
    change ‖(sourceJointObservableAction p).symm (sourceJointObservableAction p f)‖ ≤ _ at h
    rw [(sourceJointObservableAction p).symm_apply_apply] at h
    exact h

/-- In particular the symmetrized observable product is preserved. The
original-count/lattice descent needed by LCP is NOT assumed by this fact. -/
theorem sourceJointObservable_jordan (p : SourceData) (f g : SourceContinuousObservables p) :
    sourceJointObservableAction p ((1/2 : ℂ) • (f*g+g*f)) =
      (1/2 : ℂ) • (sourceJointObservableAction p f * sourceJointObservableAction p g +
        sourceJointObservableAction p g * sourceJointObservableAction p f) := by
  rw [map_smul, map_add, map_mul, map_mul]

/-- The induced bijective linear action on expectation functionals. The
state conditions below are preserved directly, without a Kadison converse. -/
def sourceJointExpectationAction (p : SourceData) :
    Module.Dual ℂ (SourceContinuousObservables p) ≃ₗ[ℂ]
      Module.Dual ℂ (SourceContinuousObservables p) :=
  (sourceJointObservableAction p).toAlgEquiv.toLinearEquiv.dualMap

theorem sourceJointExpectation_affine (p : SourceData)
    (F G : Module.Dual ℂ (SourceContinuousObservables p)) (t : ℝ) :
    sourceJointExpectationAction p ((t : ℂ) • F+(1-(t : ℂ)) • G) =
      (t : ℂ) • sourceJointExpectationAction p F+
        (1-(t : ℂ)) • sourceJointExpectationAction p G := by
  rw [map_add, map_smul, map_smul]

theorem sourceJointExpectation_unital (p : SourceData)
    (F : Module.Dual ℂ (SourceContinuousObservables p)) (unital : F 1 = 1) :
    sourceJointExpectationAction p F 1 = 1 := by
  change F (sourceJointObservableAction p 1) = 1
  rw [map_one, unital]

/-- Positivity on every observable square is retained. This states the
actual positive-functional condition; it does not assert a finite original
letter carrier for that functional. -/
theorem sourceJointExpectation_positive (p : SourceData)
    (F : Module.Dual ℂ (SourceContinuousObservables p))
    (positive : ∀ f, ∃ r : ℝ, 0 ≤ r ∧ F (star f*f) = (r : ℂ))
    (f : SourceContinuousObservables p) :
    ∃ r : ℝ, 0 ≤ r ∧ sourceJointExpectationAction p F (star f*f) = (r : ℂ) := by
  obtain ⟨r,hr,he⟩ := positive (sourceJointObservableAction p f)
  refine ⟨r,hr,?_⟩
  change F (sourceJointObservableAction p (star f*f)) = _
  rw [map_mul, map_star]
  exact he

theorem sourceJointExpectation_unital_iff (p : SourceData)
    (F : Module.Dual ℂ (SourceContinuousObservables p)) :
    sourceJointExpectationAction p F 1 = 1 ↔ F 1 = 1 := by
  change F (sourceJointObservableAction p 1) = 1 ↔ F 1 = 1
  rw [map_one]

theorem sourceJointExpectation_positive_iff (p : SourceData)
    (F : Module.Dual ℂ (SourceContinuousObservables p)) :
    (∀ f, ∃ r : ℝ, 0 ≤ r ∧ sourceJointExpectationAction p F (star f*f) = (r : ℂ)) ↔
      (∀ f, ∃ r : ℝ, 0 ≤ r ∧ F (star f*f) = (r : ℂ)) := by
  constructor
  · intro positive f
    obtain ⟨r,hr,he⟩ := positive ((sourceJointObservableAction p).symm f)
    refine ⟨r,hr,?_⟩
    change F (sourceJointObservableAction p
      (star ((sourceJointObservableAction p).symm f) * (sourceJointObservableAction p).symm f)) = _ at he
    rw [map_mul, map_star, (sourceJointObservableAction p).apply_symm_apply] at he
    exact he
  · exact fun positive f => sourceJointExpectation_positive p F positive f

end

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
