import Foundations.Substitutions.ComponentActions.PrimaryComponentActions

/-! Rational components have integral compatibility conditions. A split
integral lift contains actual component vectors. The canonical producer uses
the supplied projectors; no existence proof chooses its component values. -/
namespace Foundations.Substitutions.ComponentActions.IntegralComponentGluing
variable {F V : Type*} [Fintype F] [AddCommGroup V] [Module ℚ V]

structure IntegralLift (lattice : AddSubgroup V) (projector : F → Module.End ℚ V) (target : V) where
  part : F → V
  integral : ∀ i, part i ∈ lattice
  fixed : ∀ i, projector i (part i) = part i
  reassembly : ∑ i, part i = target

theorem IntegralLift.part_eq_projection {lattice : AddSubgroup V}
    {projector : F → Module.End ℚ V} {target : V}
    (orthogonal : ∀ i j, i ≠ j → projector i * projector j = 0)
    (lift : IntegralLift lattice projector target) (i : F) :
    projector i target = lift.part i := by
  classical
  calc
    projector i target = projector i (∑ j, lift.part j) :=
      congrArg (projector i) lift.reassembly.symm
    _ = ∑ j, projector i (lift.part j) := by rw [map_sum]
    _ = projector i (lift.part i) := by
      apply Finset.sum_eq_single i
      · intro j _ distinct
        rw [← lift.fixed j]
        change (projector i * projector j) (lift.part j) = 0
        rw [orthogonal i j distinct.symm]
        rfl
      · intro absent
        exact False.elim (absent (Finset.mem_univ i))
    _ = lift.part i := lift.fixed i

/-- Direct projection is the actual component producer. Its inputs certify
the integral constraints on those same computed vectors. -/
def projectedLift (lattice : AddSubgroup V) (projector : F → Module.End ℚ V)
    (complete : ∑ i, projector i = 1)
    (idempotent : ∀ i, projector i * projector i = projector i)
    (target : V) (integral : ∀ i, projector i target ∈ lattice) :
    IntegralLift lattice projector target where
  part i := projector i target
  integral := integral
  fixed i := congrArg (fun f : Module.End ℚ V => f target) (idempotent i)
  reassembly := by
    have applied := congrArg (fun f : Module.End ℚ V => f target) complete
    simpa only [LinearMap.sum_apply,Module.End.one_apply] using applied

def scaledLift (lattice : AddSubgroup V) (projector : F → Module.End ℚ V)
    (complete : ∑ i, projector i = 1)
    (idempotent : ∀ i, projector i * projector i = projector i)
    (scale : ℤ) (x : V) (cleared : ∀ i, scale • projector i x ∈ lattice) :
    IntegralLift lattice projector (scale • x) :=
  projectedLift lattice projector complete idempotent (scale • x)
    (fun i => by simpa only [map_zsmul] using cleared i)

/-- Clearing the component denominators is exactly the condition that the
scaled vector admits an integral split. This identifies the finite gluing
exponent, rather than treating rational decomposition as integral splitting. -/
theorem scaled_lift_iff_cleared_components (lattice : AddSubgroup V)
    (projector : F → Module.End ℚ V) (complete : ∑ i, projector i = 1)
    (idempotent : ∀ i, projector i * projector i = projector i)
    (orthogonal : ∀ i j, i ≠ j → projector i * projector j = 0)
    (scale : ℤ) (x : V) :
    Nonempty (IntegralLift lattice projector (scale • x)) ↔
      ∀ i, scale • projector i x ∈ lattice := by
  constructor
  · rintro ⟨lift⟩ i
    have integral := lift.integral i
    rw [← lift.part_eq_projection orthogonal i] at integral
    simpa only [map_zsmul] using integral
  · intro cleared
    exact ⟨scaledLift lattice projector complete idempotent scale x cleared⟩

#print axioms scaled_lift_iff_cleared_components
end Foundations.Substitutions.ComponentActions.IntegralComponentGluing
