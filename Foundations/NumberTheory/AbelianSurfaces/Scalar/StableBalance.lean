/- Ravel Project, various models
The exact first stable quotient is the additive cokernel of the
saturated action algebra reduced modulo p. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ThreeDirections
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "R" => integralDual d.basis (action A)
local notation "S" => readable (R) (H)
local notation "P" => matrixPoints A d.basis
local notation "Q" => projectOrbit A d.basis (H)

theorem point_digit {X Y : Four ℤ_[p]} (e : (residueMap p).mapMatrix X = (residueMap p).mapMatrix Y) :
    (P) 1 X = (P) 1 Y := by
  obtain ⟨U,t⟩ := divide_reduction (X-Y) (by
    change (residueMap p).mapMatrix (X-Y) = 0
    rw [map_sub,e,sub_self])
  apply sub_eq_zero.mp
  rw [show (P) 1 X - (P) 1 Y = (P) 1 (X-Y) by
    funext i
    change _ = (Tate.synth d.basis (X i - Y i)).val 1
    rw [map_sub]; rfl,t]
  funext i
  change (Tate.synth d.basis ((p : ℤ_[p]) • U i)).val 1 = 0
  rw [map_smul,Tate.eval_nat]
  simpa only [pow_one] using Tate.torsion (Tate.synth d.basis (U i)) 1

def stableDigit : Four (ZMod p) →+ stableLayer A d 1 where
  toFun X := ⟨stableRead A d ((P) 1 (liftDigit X)),_,
    show p^1 • (P) 1 (liftDigit X) = 0 from
      funext fun i => Tate.torsion (Tate.synth d.basis (liftDigit X i)) 1,rfl⟩
  map_zero' := by
    apply Subtype.ext
    change stableRead A d ((P) 1 (liftDigit 0)) = 0
    rw [point_digit A d ((reduce_lift 0).trans (map_zero (residueMap p).mapMatrix).symm),
      show (P) 1 0 = 0 by funext i; change (Tate.synth d.basis 0).val 1 = 0; rw [map_zero]; rfl,
      map_zero]
  map_add' X Y := by
    apply Subtype.ext
    change stableRead A d ((P) 1 (liftDigit (X+Y))) =
      stableRead A d ((P) 1 (liftDigit X)) + stableRead A d ((P) 1 (liftDigit Y))
    rw [← map_add,point_digit A d (show (residueMap p).mapMatrix (liftDigit (X+Y)) =
      (residueMap p).mapMatrix (liftDigit X + liftDigit Y) by rw [map_add,reduce_lift,reduce_lift,reduce_lift])]
    congr 1
    funext i
    change (Tate.synth d.basis (liftDigit X i + liftDigit Y i)).val 1 = _
    rw [map_add]; rfl

theorem stable_onto : Function.Surjective (stableDigit A d) := by
  rintro ⟨x,y,hy,rfl⟩
  change p^1 • y = 0 at hy
  rw [pow_one] at hy
  obtain ⟨X,rfl⟩ := killed_tuple A d y hy
  refine ⟨(residueMap p).mapMatrix X,Subtype.ext ?_⟩
  exact congrArg (stableRead A d) (point_digit A d (reduce_lift ((residueMap p).mapMatrix X)))

theorem stable_kernel : (stableDigit A d).ker = (S).toAddSubgroup := by
  ext X
  change stableDigit A d X = 0 ↔ X ∈ (S)
  rw [Subtype.ext_iff]
  change stableRead A d ((P) 1 (liftDigit X)) = 0 ↔ _
  change QuotientAddGroup.mk' (eventualKernel A d) _ = 0 ↔ _
  rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨Y,t,e⟩ := mem_of_hit A d.basis (H) (m := n) (k := 1) (liftDigit X)
      (kernel_mono A d.basis (H) (Nat.le_succ n) h)
    exact ⟨Y,t,(show (residueMap p).mapMatrix Y = (residueMap p).mapMatrix (liftDigit X) from
      congrArg ((ZMod.ringEquivCongr (pow_one p)).toRingHom.mapMatrix) e).trans (reduce_lift X)⟩
  · rintro ⟨Y,hy,rfl⟩
    rw [point_digit A d (reduce_lift ((residueMap p).mapMatrix Y))]
    obtain ⟨m,hm⟩ := hits_of_mem A d.basis (H) Y (by rw [← action_span]; exact hy)
    exact ⟨_,hm 1⟩

theorem stable_balance :
    Nat.card (stableLayer A d 1) * Nat.card (S) = p^16 := by
  have c := (stableDigit A d).ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (stable_onto A d),
    stable_kernel, Nat.card_congr AddSubgroup.topEquiv.toEquiv] at c
  refine c.trans ?_
  change Nat.card (Index → Index → ZMod p) = _
  simp [Index,Nat.card_eq_fintype_card,ZMod.card,← pow_mul]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
