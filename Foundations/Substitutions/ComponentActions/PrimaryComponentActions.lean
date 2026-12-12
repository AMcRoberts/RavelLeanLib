import Foundations.Substitutions.ComponentActions.IrreducibleOperator
import Foundations.WordSubstitution

/-! Polynomial-component actions retain both affine digits and the routing
of occurrence actions. Distinct primary projectors are polynomial actions of
the aggregate operator; individual occurrence actions can mix their images.
No spectral obstruction or project acceptance law is assumed. -/
namespace Foundations.Substitutions.ComponentActions.PrimaryComponentActions
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem polynomial_action_commutes (M : Module.End K V) (p : K[X]) :
    (aeval M p)*M = M*(aeval M p) := by
  have mapped := congrArg (aeval M) (mul_comm p (X : K[X]))
  simpa only [map_mul,aeval_X] using mapped

/-- Actual chronological prefix transport in each polynomial component.
The common choice of occurrence drives all projected digit coordinates. -/
theorem projected_affine_step (M : Module.End K V) (p : K[X]) (x digit : V) :
    (aeval M p) (M x+digit) = M ((aeval M p) x)+(aeval M p) digit := by
  rw [map_add]
  have commute := congrArg (fun f : Module.End K V => f x) (polynomial_action_commutes M p)
  exact congrArg (fun y => y+(aeval M p) digit) commute

/-- Outward ancestor extension uses the old prefix plus an expanded digit,
not a forward substitution of the retained leaf. Each factor keeps this
reading order and its own action on the expanded digit. -/
theorem projected_outward_step (M : Module.End K V) (p : K[X]) (x digit : V) (n : ℕ) :
    (aeval M p) (x+(M^n) digit) = (aeval M p) x+(M^n) ((aeval M p) digit) := by
  rw [map_add]
  have commute := congrArg (aeval M) (mul_comm p ((X : K[X])^n))
  simp only [map_mul,map_pow,aeval_X] at commute
  have applied := congrArg (fun f : Module.End K V => f digit) commute
  exact congrArg (fun y => (aeval M p) x+y) applied

variable {D F : Type*} [Fintype D] [Fintype F]

def occurrenceBlock (target source : Module.End K V) (action : Module.End K V) :
    Module.End K V := target*action*source

theorem occurrence_blocks_sum (M : Module.End K V) (actions : D → Module.End K V)
    (total : ∑ d, actions d = M) (target source : Module.End K V) :
    (∑ d, occurrenceBlock target source (actions d)) = target*M*source := by
  simp only [occurrenceBlock]
  rw [← Finset.sum_mul,← Finset.mul_sum,total]

/-- Aggregate cross-component transport is zero even when some occurrence
blocks are nonzero. The vanishing sum must not replace the individual blocks. -/
theorem cross_component_sum_zero (M : Module.End K V) (actions : D → Module.End K V)
    (total : ∑ d, actions d = M) (target source : K[X])
    (orthogonal : (aeval M target)*(aeval M source) = 0) :
    (∑ d, occurrenceBlock (aeval M target) (aeval M source) (actions d)) = 0 := by
  rw [occurrence_blocks_sum M actions total,polynomial_action_commutes,
    mul_assoc,orthogonal,mul_zero]

/-- Two ordered occurrence actions route through every intermediate primary
component. Keeping only aggregate or diagonal blocks discards these terms. -/
theorem ordered_two_step_routing (projector : F → Module.End K V)
    (complete : ∑ f, projector f = 1)
    (target source first second : Module.End K V) :
    target*(second*first)*source =
      ∑ middle, target*second*projector middle*first*source := by
  calc
    target*(second*first)*source = target*second*1*first*source := by simp [mul_assoc]
    _ = target*second*(∑ middle, projector middle)*first*source := by rw [complete]
    _ = ∑ middle, target*second*projector middle*first*source := by
      simp only [Finset.mul_sum,Finset.sum_mul]

#print axioms projected_affine_step
#print axioms ordered_two_step_routing
end Foundations.Substitutions.ComponentActions.PrimaryComponentActions
