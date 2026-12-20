/- Ravel Project, various models
Two depth schedules on the canonical frame. At fixed input depth it is
absorbed. Along the diagonal its phases are those of exact order p^t. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PlacedCoefficient
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "T" => strand A d.basis

theorem frame_absorbed (t m : ℕ) (le : t ≤ m) : (Q) m ((T) t) = 0 :=
  (project_zero A d.basis (H) _ _).mpr
    (kernel_mono A d.basis (H) le (orbit_base A d.basis (H) t))

theorem frame_first_live : (T) 1 ≠ 0 := by
  intro z
  let i : Index := Sum.inl 0
  obtain ⟨y,h⟩ := (Tate.kernel (d.basis i) 1).mp (congrFun z i)
  rw [pow_one] at h
  have e := congrArg (fun x : Integral A p => d.basis.repr x i) h
  change d.basis.repr ((p:ℤ_[p]) • y) i = d.basis.repr (d.basis i) i at e
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self,Finsupp.single_eq_same] at e
  have q := congrArg (residueMap p) e
  simp at q

theorem frame_diagonal_order (m k : ℕ) :
    addOrderOf ((Q) m ((T) (m+(k+1)))) = p^(k+1) := by
  apply addOrderOf_eq_prime_pow
  · rw [← map_nsmul]
    intro z
    have h := orbit_killed A d.basis (H) m _ ((project_zero A d.basis (H) m _).mp z)
    rw [← mul_smul,← pow_add,show m+(k+1) = 1+(m+k) by omega,
      strand_drop] at h
    exact frame_first_live A d h
  · rw [← map_nsmul,strand_drop]
    exact frame_absorbed A d m m le_rfl

theorem frame_diagonal_back (m k j : ℕ) :
    backRead A d m j ((Q) (m+j) ((T) (m+j+k))) = (Q) m ((T) (m+k)) := by
  rw [back_read,show m+j+k = m+k+j by omega,strand_drop]

theorem phase_eq_of_order {n : ℕ} (b : Fin n) (y : List (Fin n))
    {G J : Type} [AddCommGroup G] [AddCommGroup J] (z : G) (w : J)
    (h : addOrderOf z = addOrderOf w) :
    returnPhase b y z = returnPhase b y w := by
  funext v
  have e : v b • z = PisotSpec.Subst.ab y b • z ↔ v b • w = PisotSpec.Subst.ab y b • w := by
    rw [← sub_eq_zero,← sub_smul,← sub_eq_zero (a := v b • w),← sub_smul,
      ← addOrderOf_dvd_iff_zsmul_eq_zero,← addOrderOf_dvd_iff_zsmul_eq_zero,h]
  unfold returnPhase
  split <;> split <;> first | rfl | tauto

theorem all_phase_equality {n : ℕ} (b : Fin n) (y : List (Fin n))
    (bad : ¬ uniformFrames A d.basis) :
    ∃ x : Index → Integral A p, ∀ m k : ℕ,
      returnPhase b y ((Q) m (strand A x (k+1))) =
        returnPhase b y ((Q) m ((T) (m+(k+1)))) := by
  obtain ⟨x,t⟩ := strand_order A d bad
  exact ⟨x,fun m k => phase_eq_of_order b y _ _ ((t m k).trans (frame_diagonal_order A d m k).symm)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
