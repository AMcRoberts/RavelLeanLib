/- Ravel Project, various models
An arithmetic phase for the fixed pair. The compatibility with the actual
backward maps holds for every depth, including primes dividing the return count. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FixedReturnPair
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (a b : Fin n)
open scoped Classical in
def returnPhase {G : Type} [AddCommGroup G] (y : List (Fin n)) (z : G)
    (v : Fin n → ℤ) : ℝ := if (v b) • z = ab y b • z then 1 else 0

theorem return_phase_bound {G : Type} [AddCommGroup G] (y : List (Fin n)) (z : G)
    (v : Fin n → ℤ) : |returnPhase b y z v| ≤ 1 := by
  unfold returnPhase; split <;> simp

theorem phase_selects {G : Type} [AddCommGroup G] (ne : a ≠ b) (y : List (Fin n))
    (z : G) (live : y.count b • z ≠ 0) (c : Fin n) :
    ev (returnPhase b y z) (returnPair a y c) = if c = a then 1 else 0 := by
  have nz : ab y b • z ≠ 0 := by simpa [ab] using live
  have t : ((ab y + ab y) b) • z ≠ ab y b • z := by
    rw [Pi.add_apply,add_smul]
    intro e
    exact nz (add_left_cancel (e.trans (add_zero _).symm))
  have inv (v : Fin n → ℤ) : returnPhase b y z (Pi.single a 1 + v) = returnPhase b y z v := by
    have u : ((Pi.single a 1 : Fin n → ℤ) + v) b = v b := by rw [Pi.add_apply,Pi.single_eq_of_ne ne.symm,zero_add]
    unfold returnPhase
    rw [u]
  rw [paired_evaluation a y (returnPhase b y z) inv]
  have u : returnPhase b y z (ab y) = 1 := if_pos rfl
  have v : returnPhase b y z (ab y + ab y) = 0 := if_neg t
  rw [u,v,sub_zero]

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)

theorem strand_order (bad : ¬ uniformFrames A d.basis) :
    ∃ x : Index → Integral A p, ∀ m k : ℕ,
      addOrderOf ((Q) m (strand A x (k+1))) = p^(k+1) := by
  obtain ⟨i,j,x,hx,ord,_,_⟩ := surviving_thread A d bad
  refine ⟨x,fun m k => ?_⟩
  let e := geometricGroupEquiv A d (H) m
  rw [← e.addOrderOf_eq]
  exact ord m k

theorem phase_lift (bad : ¬ uniformFrames A d.basis) (y : List (Fin n)) (hy : b ∈ y) :
    ∃ (x : Index → Integral A p) (t : ℕ),
      (∀ m : ℕ, y.count b • (Q) m (strand A x t) ≠ 0) ∧
      (∀ m j : ℕ, ∀ v : Fin n → ℤ,
        backRead A d m j (v b • (Q) (m+j) (strand A x (t+j))) =
          v b • (Q) m (strand A x t)) := by
  obtain ⟨x,ord⟩ := strand_order A d bad
  let h := y.count b
  have lt : h < p^(h+1) := h.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le h).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ _)))
  refine ⟨x,h+1,fun m e => ?_,fun m j v => ?_⟩
  · have dvd := addOrderOf_dvd_of_nsmul_eq_zero e
    rw [ord] at dvd
    exact lt.not_ge (Nat.le_of_dvd (List.count_pos_iff.mpr hy) dvd)
  · rw [map_zsmul,back_read,strand_drop]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
