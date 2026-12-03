import Mathlib

/-! The relative-mode penalty is an explicit model law. These operator
identities do not attribute that law to the substitution. -/
namespace Foundations.Substitutions.Model

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable def penalizedRefinement (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E) (penalty : ℝ) : F →L[ℂ] F :=
  J.toContinuousLinearMap.comp (H.comp J.toContinuousLinearMap.adjoint) +
    (penalty:ℂ) • (1-J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint)

theorem refinement_adjoint_embedding (J : E →ₗᵢ[ℂ] F) (x : E) :
    J.toContinuousLinearMap.adjoint (J x)=x := by
  change J.toContinuousLinearMap.adjoint (J.toContinuousLinearMap x)=x
  have h := congrArg (fun T : E →L[ℂ] E => T x) J.adjoint_comp_self
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.one_apply] using h

/-- The coarse spectrum is preserved on the embedded subspace. -/
theorem penalized_intertwines (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E)
    (penalty : ℝ) (x : E) :
    penalizedRefinement J H penalty (J x)=J (H x) := by
  simp [penalizedRefinement,refinement_adjoint_embedding]

/-- Every newly added orthogonal mode has the declared penalty energy. -/
theorem penalized_relative_mode (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E)
    (penalty : ℝ) (x : F) (relative : J.toContinuousLinearMap.adjoint x=0) :
    penalizedRefinement J H penalty x=(penalty:ℂ) • x := by
  simp [penalizedRefinement,relative]

/-- The newly added part is orthogonal to every embedded coarse state. -/
theorem refinement_relative_orthogonal (J : E →ₗᵢ[ℂ] F) (x : F) (y : E) :
    inner ℂ (J y) (x-J (J.toContinuousLinearMap.adjoint x))=0 := by
  rw [inner_sub_right,J.inner_map_map]
  change inner ℂ (J.toContinuousLinearMap y) x-
    inner ℂ y (J.toContinuousLinearMap.adjoint x)=0
  rw [← J.toContinuousLinearMap.adjoint_inner_right,sub_self]

theorem refinement_norm_decomposition (J : E →ₗᵢ[ℂ] F) (x : F) :
    ‖x‖^2=‖J.toContinuousLinearMap.adjoint x‖^2+
      ‖x-J (J.toContinuousLinearMap.adjoint x)‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (J (J.toContinuousLinearMap.adjoint x))
    (x-J (J.toContinuousLinearMap.adjoint x))
    (refinement_relative_orthogonal J x _)
  simpa only [add_sub_cancel,J.norm_map,pow_two] using h

/-- Exact quadratic-form splitting, before taking any spectral bound. -/
theorem penalized_energy_decomposition (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E)
    (penalty : ℝ) (x : F) :
    (inner ℂ x (penalizedRefinement J H penalty x)).re=
      (inner ℂ (J.toContinuousLinearMap.adjoint x)
        (H (J.toContinuousLinearMap.adjoint x))).re+
      penalty*‖x-J (J.toContinuousLinearMap.adjoint x)‖^2 := by
  have orth := refinement_relative_orthogonal J x (J.toContinuousLinearMap.adjoint x)
  have relative : inner ℂ x (x-J (J.toContinuousLinearMap.adjoint x))=
      inner ℂ (x-J (J.toContinuousLinearMap.adjoint x))
        (x-J (J.toContinuousLinearMap.adjoint x)) := by
    conv_lhs => lhs; rw [← add_sub_cancel (J (J.toContinuousLinearMap.adjoint x)) x]
    simp only [inner_add_left,inner_sub_left,orth]
    ring
  simp only [penalizedRefinement,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_add_right,
    inner_smul_right]
  change (inner ℂ x (J.toContinuousLinearMap (H (J.toContinuousLinearMap.adjoint x)))+
    (penalty:ℂ)*inner ℂ x (x-J (J.toContinuousLinearMap.adjoint x))).re=_
  rw [relative]
  rw [← J.toContinuousLinearMap.adjoint_inner_left]
  simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

/-- The penalty law preserves a coercive bound with minimum of the two energies.
For a shifted ground-state Hamiltonian this is applied on the ground-orthogonal
subspace, rather than incorrectly requiring a positive ground energy. -/
theorem penalized_refinement_lower_bound (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E)
    (gap penalty : ℝ)
    (coarse : ∀ y, gap*‖y‖^2 ≤ (inner ℂ y (H y)).re) (x : F) :
    min gap penalty*‖x‖^2 ≤ (inner ℂ x (penalizedRefinement J H penalty x)).re := by
  rw [penalized_energy_decomposition,refinement_norm_decomposition J x,mul_add]
  have hcoarse := coarse (J.toContinuousLinearMap.adjoint x)
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left gap penalty)
    (sq_nonneg ‖J.toContinuousLinearMap.adjoint x‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right gap penalty)
    (sq_nonneg ‖x-J (J.toContinuousLinearMap.adjoint x)‖)
  linarith

/-- Gap transport applies on the orthogonal complement of the extended vacuum,
including every new relative mode. The coarse Hamiltonian may have energy zero. -/
theorem penalized_refinement_ground_gap (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E)
    (ground : E) (gap penalty : ℝ)
    (coarse : ∀ y, inner ℂ ground y=0 → gap*‖y‖^2 ≤ (inner ℂ y (H y)).re)
    (x : F) (orthogonal : inner ℂ (J ground) x=0) :
    min gap penalty*‖x‖^2 ≤ (inner ℂ x (penalizedRefinement J H penalty x)).re := by
  have coarseOrthogonal : inner ℂ ground (J.toContinuousLinearMap.adjoint x)=0 := by
    rw [J.toContinuousLinearMap.adjoint_inner_right]
    exact orthogonal
  rw [penalized_energy_decomposition,refinement_norm_decomposition J x,mul_add]
  have hcoarse := coarse _ coarseOrthogonal
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left gap penalty)
    (sq_nonneg ‖J.toContinuousLinearMap.adjoint x‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right gap penalty)
    (sq_nonneg ‖x-J (J.toContinuousLinearMap.adjoint x)‖)
  linarith

theorem penalized_refinement_vacuum (J : E →ₗᵢ[ℂ] F) (H : E →L[ℂ] E)
    (ground : E) (vacuum : H ground=0) (penalty : ℝ) :
    penalizedRefinement J H penalty (J ground)=0 := by
  rw [penalized_intertwines,vacuum,map_zero]

/-- A positive coarse gap and positive penalty exclude every additional
zero-energy vector orthogonal to the inherited vacuum. -/
theorem penalized_refinement_no_extra_vacuum (J : E →ₗᵢ[ℂ] F)
    (H : E →L[ℂ] E) (ground : E) (gap penalty : ℝ)
    (gapPositive : 0<gap) (penaltyPositive : 0<penalty)
    (coarse : ∀ y, inner ℂ ground y=0 → gap*‖y‖^2 ≤ (inner ℂ y (H y)).re)
    (x : F) (orthogonal : inner ℂ (J ground) x=0)
    (zero : penalizedRefinement J H penalty x=0) : x=0 := by
  have bound := penalized_refinement_ground_gap J H ground gap penalty coarse x orthogonal
  rw [zero,inner_zero_right,Complex.zero_re] at bound
  have positive : 0 < min gap penalty := lt_min gapPositive penaltyPositive
  have normZero : ‖x‖=0 := by
    have squareZero : ‖x‖^2=0 := le_antisymm (nonpos_of_mul_nonpos_right bound positive)
      (sq_nonneg ‖x‖)
    exact (sq_eq_zero_iff).mp squareZero
  exact norm_eq_zero.mp normZero

/-- If the coarse gap is attained and there is a nonzero new relative mode,
the lower bound is sharp: its minimum is an actual excited eigenvalue. -/
theorem penalized_refinement_gap_attained (J : E →ₗᵢ[ℂ] F)
    (H : E →L[ℂ] E) (ground : E) (gap penalty : ℝ)
    (coarseMode : ∃ y : E, y≠0 ∧ inner ℂ ground y=0 ∧ H y=(gap:ℂ) • y)
    (newMode : ∃ z : F, z≠0 ∧ J.toContinuousLinearMap.adjoint z=0) :
    ∃ x : F, x≠0 ∧ inner ℂ (J ground) x=0 ∧
      penalizedRefinement J H penalty x=(min gap penalty:ℝ) • x := by
  rcases le_total gap penalty with coarseFirst | relativeFirst
  · obtain ⟨y,nonzero,orthogonal,eigen⟩ := coarseMode
    refine ⟨J y,?_,?_,?_⟩
    · exact fun h => nonzero (J.injective (by simpa using h))
    · rw [J.inner_map_map,orthogonal]
    · rw [min_eq_left coarseFirst,penalized_intertwines,eigen,map_smul]
      rfl
  · obtain ⟨z,nonzero,relative⟩ := newMode
    refine ⟨z,nonzero,?_,?_⟩
    · change inner ℂ (J.toContinuousLinearMap ground) z=0
      rw [← J.toContinuousLinearMap.adjoint_inner_right,relative,inner_zero_right]
    · rw [min_eq_right relativeFirst,penalized_relative_mode J H penalty z relative]
      rfl

/-- A bounded completion inherits the uniform gap from a dense finite-level
core in the vacuum-orthogonal subspace. Density and compatibility with the
completion's operator are separate input obligations for a chosen tower. -/
theorem ground_gap_of_dense_core (H : E →L[ℂ] E) (ground : E) (gap : ℝ)
    (core : Set E)
    (dense : {x | inner ℂ ground x=0} ⊆ closure core)
    (bound : ∀ x∈core, gap*‖x‖^2 ≤ (inner ℂ x (H x)).re) :
    ∀ x, inner ℂ ground x=0 → gap*‖x‖^2 ≤ (inner ℂ x (H x)).re := by
  have closed : IsClosed {x : E | gap*‖x‖^2 ≤ (inner ℂ x (H x)).re} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have extend : closure core ⊆ {x : E | gap*‖x‖^2 ≤ (inner ℂ x (H x)).re} :=
    closure_minimal bound closed
  intro x orthogonal
  exact extend (dense orthogonal)

section Tower

variable {Space : ℕ → Type*} [∀ n, NormedAddCommGroup (Space n)]
  [∀ n, InnerProductSpace ℂ (Space n)] [∀ n, CompleteSpace (Space n)]

/-- The same strictly positive bound works at every finite level of the
declared penalty model, even when the Hilbert spaces change with depth. -/
theorem penalized_refinement_uniform_gap
    (J : ∀ n, Space n →ₗᵢ[ℂ] Space (n+1))
    (H : ∀ n, Space n →L[ℂ] Space n) (ground : ∀ n, Space n)
    (gap penalty : ℝ)
    (law : ∀ n, H (n+1)=penalizedRefinement (J n) (H n) penalty)
    (groundLaw : ∀ n, ground (n+1)=J n (ground n))
    (base : ∀ x, inner ℂ (ground 0) x=0 → gap*‖x‖^2 ≤ (inner ℂ x (H 0 x)).re) :
    ∀ n x, inner ℂ (ground n) x=0 →
      min gap penalty*‖x‖^2 ≤ (inner ℂ x (H n x)).re := by
  intro n
  induction n with
  | zero =>
      intro x orthogonal
      exact (mul_le_mul_of_nonneg_right (min_le_left gap penalty) (sq_nonneg ‖x‖)).trans
        (base x orthogonal)
  | succ n inductionHypothesis =>
      intro x orthogonal
      rw [groundLaw] at orthogonal
      rw [law]
      simpa only [min_assoc,min_self] using
        penalized_refinement_ground_gap (J n) (H n) (ground n) (min gap penalty)
          penalty inductionHypothesis x orthogonal

end Tower

end Foundations.Substitutions.Model
