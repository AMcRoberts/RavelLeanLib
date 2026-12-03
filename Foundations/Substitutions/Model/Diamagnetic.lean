import Foundations.Substitutions.Model.TwistedEscape
import Foundations.Substitutions.Model.SpectralQuadratic

/-! Diamagnetic transfer of every neutral quadratic lower bound. The proof
uses the finite escape maximum principle, not an assumed inverse comparison. -/
namespace Foundations.Substitutions.Model

open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Node Act Edge : Type*} [Fintype Node] [Nonempty Node] [Fintype Edge]

theorem escaping_subsolution_nonpositive (K : Kernel Node Act Edge) (a : Act)
    (reachable : ∀ s, ReachesAbsorption K a s) (f : Node → ℝ)
    (subsolution : ∀ s, f s ≤ K.transfer a f s) : ∀ s, f s ≤ 0 := by
  classical
  obtain ⟨h,q,_,strict,escape⟩ := reachable_gives_uniform_block K a reachable
  obtain ⟨s,_,largest⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have iterLower (n : ℕ) : ∀ t, f t ≤ ((K.transfer a)^[n]) f t := by
    induction n with
    | zero => intro t; exact le_rfl
    | succ n inductionHypothesis =>
        intro t
        rw [Function.iterate_succ_apply']
        exact (subsolution t).trans (K.transfer_mono a inductionHypothesis t)
  have maxNonpositive : f s ≤ 0 := by
    by_contra failure
    have positive : 0 < f s := lt_of_not_ge failure
    have upper := K.transfer_iterate_le_survival a h (f s) f
      (fun t => largest t (Finset.mem_univ t)) s
    have lower := iterLower h s
    have loss := mul_le_mul_of_nonneg_left (escape s) positive.le
    nlinarith
  intro t
  exact (largest t (Finset.mem_univ t)).trans maxNonpositive

theorem twisted_residual_norm_bound (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1) (f : Node → ℂ) (s : Node) :
    ‖f s‖ ≤ K.transfer a (fun t => ‖f t‖) s+
      ‖f s-twistedTransfer K phase a f s‖ := by
  calc
    _ = ‖twistedTransfer K phase a f s+(f s-twistedTransfer K phase a f s)‖ := by congr 1; abel
    _ ≤ ‖twistedTransfer K phase a f s‖+‖f s-twistedTransfer K phase a f s‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (twisted_norm_domination K phase a phaseBound f s) le_rfl

/-- Every nonnegative coercive lower bound for the neutral Gram operator
is also a lower bound for every norm-bounded complex phase twist. Taking
the best neutral Rayleigh bound yields diamagnetic monotonicity. -/
theorem twisted_diamagnetic_quadratic_bound (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1)
    (reachable : ∀ s, ReachesAbsorption K a s) (gap : ℝ) (gapNonnegative : 0 ≤ gap)
    (neutralBound : ∀ z : Node → ℝ,
      gap*(∑ s, (z s)^2) ≤ ∑ s, (z s-K.transfer a z s)^2)
    (f : Node → ℂ) :
    gap*(∑ s, ‖f s‖^2) ≤ ∑ s, ‖f s-twistedTransfer K phase a f s‖^2 := by
  let residual := fun s => ‖f s-twistedTransfer K phase a f s‖
  obtain ⟨z,equation⟩ := (boundary_invertible_of_reachable K a reachable).2 residual
  have poisson : z-K.transfer a z=residual := equation
  have subsolution : ∀ s, (fun t => ‖f t‖-z t) s ≤
      K.transfer a (fun t => ‖f t‖-z t) s := by
    intro s
    have bound := twisted_residual_norm_bound K phase a phaseBound f s
    have point := congrFun poisson s
    have transfer := congrFun ((kernelLinearTransfer K a).map_sub (fun t => ‖f t‖) z) s
    change K.transfer a (fun t => ‖f t‖-z t) s=
      K.transfer a (fun t => ‖f t‖) s-K.transfer a z s at transfer
    rw [transfer]
    change z s-K.transfer a z s=‖f s-twistedTransfer K phase a f s‖ at point
    linarith
  have comparison := escaping_subsolution_nonpositive K a reachable (fun s => ‖f s‖-z s) subsolution
  have squareBound : (∑ s, ‖f s‖^2) ≤ ∑ s, (z s)^2 := by
    apply Finset.sum_le_sum
    intro s _
    have ordered : ‖f s‖ ≤ z s := sub_nonpos.mp (comparison s)
    nlinarith [norm_nonneg (f s)]
  calc
    _ ≤ gap*(∑ s, (z s)^2) := mul_le_mul_of_nonneg_left squareBound gapNonnegative
    _ ≤ ∑ s, (z s-K.transfer a z s)^2 := neutralBound z
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have point := congrFun poisson s
      change z s-K.transfer a z s=‖f s-twistedTransfer K phase a f s‖ at point
      rw [point]

section Spectral

variable [DecidableEq Node]

noncomputable def kernelNeutralBoundary (K : Kernel Node Act Edge) (a : Act) : Matrix Node Node ℝ :=
  LinearMap.toMatrix' ((1 : Module.End ℝ (Node → ℝ))-kernelLinearTransfer K a)

noncomputable def kernelNeutralGroundEnergy (K : Kernel Node Act Edge) (a : Act) : ℝ :=
  leastEigenvalue ((kernelNeutralBoundary K a).transpose*kernelNeutralBoundary K a)
    (Matrix.posSemidef_conjTranspose_mul_self (kernelNeutralBoundary K a) |>.isHermitian)

theorem kernel_neutral_ground_nonnegative (K : Kernel Node Act Edge) (a : Act) :
    0 ≤ kernelNeutralGroundEnergy K a := by
  unfold kernelNeutralGroundEnergy leastEigenvalue
  apply Finset.le_inf' Finset.univ_nonempty
  intro i _
  exact (Matrix.posSemidef_conjTranspose_mul_self (kernelNeutralBoundary K a)).eigenvalues_nonneg i

/-- Here the neutral coefficient is the actual least eigenvalue, with its
quadratic bound derived from the spectral theorem. The conclusion is the
operator-form version of E_twisted ≥ E_neutral. -/
theorem twisted_diamagnetic_ground_energy (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1)
    (reachable : ∀ s, ReachesAbsorption K a s) (f : Node → ℂ) :
    kernelNeutralGroundEnergy K a*(∑ s, ‖f s‖^2) ≤
      ∑ s, ‖f s-twistedTransfer K phase a f s‖^2 := by
  apply twisted_diamagnetic_quadratic_bound K phase a phaseBound reachable _
    (kernel_neutral_ground_nonnegative K a) _ f
  intro z
  have bound := gram_leastEigenvalue_quadratic_bound (kernelNeutralBoundary K a) z
  have coordinates : (kernelNeutralBoundary K a).mulVec z=z-K.transfer a z :=
    LinearMap.toMatrix'_mulVec _ z
  rw [coordinates] at bound
  exact bound

theorem kernel_neutral_ground_zero_of_not_reachable (K : Kernel Node Act Edge) (a : Act)
    (notReachable : ¬ ∀ s, ReachesAbsorption K a s) : kernelNeutralGroundEnergy K a=0 := by
  have nonnegative := kernel_neutral_ground_nonnegative K a
  apply le_antisymm _ nonnegative
  by_contra failure
  have energyPositive : 0 < kernelNeutralGroundEnergy K a := lt_of_not_ge failure
  have gramPositive : ((kernelNeutralBoundary K a).transpose*kernelNeutralBoundary K a).PosDef :=
    (leastEigenvalue_pos_iff _ _).mp energyPositive
  have determinant := ((Matrix.isUnit_iff_isUnit_det _).mp gramPositive.isUnit).ne_zero
  rw [Matrix.det_mul,Matrix.det_transpose] at determinant
  have boundaryUnit : IsUnit (kernelNeutralBoundary K a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ((mul_ne_zero_iff.mp determinant).1))
  have matrixInjective := Matrix.mulVec_injective_iff_isUnit.mpr boundaryUnit
  have injective : Function.Injective ((1 : Module.End ℝ (Node → ℝ))-kernelLinearTransfer K a) := by
    intro f g equal
    apply matrixInjective
    simpa only [kernelNeutralBoundary,LinearMap.toMatrix'_mulVec] using equal
  have surjective := (LinearMap.injective_iff_surjective).mp injective
  have closed := (closed_class_iff_not_all_reachable K a).mpr notReachable
  exact closed_class_forbids_boundary_surjective K a closed surjective

/-- Diamagnetic comparison, including the neutral zero-energy case. -/
theorem twisted_diamagnetic_ground_energy_all (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1) (f : Node → ℂ) :
    kernelNeutralGroundEnergy K a*(∑ s, ‖f s‖^2) ≤
      ∑ s, ‖f s-twistedTransfer K phase a f s‖^2 := by
  classical
  by_cases reachable : ∀ s, ReachesAbsorption K a s
  · exact twisted_diamagnetic_ground_energy K phase a phaseBound reachable f
  · rw [kernel_neutral_ground_zero_of_not_reachable K a reachable,zero_mul]
    exact Finset.sum_nonneg (fun s _ => sq_nonneg _)

end Spectral

end Foundations.Substitutions.Model
