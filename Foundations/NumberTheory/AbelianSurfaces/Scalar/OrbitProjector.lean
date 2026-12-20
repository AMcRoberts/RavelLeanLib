/- Ravel Project, various models
Transport the Taylor average itself. Its image on the marked
representation is precisely descent from the preceding level. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitIntertwining
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface ArithmeticDiagram
open scoped CategoryTheory.MonObj Classical
noncomputable section
local instance projectorDecidableX (A : Variety) [GrpObj A] : DecidableEq (Index → Points A) := Classical.typeDecidableEq _

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Galois →* Module.End ℂ M)
    (n : ℕ)

abbrev H := oldPart A b n ℂ ()
abbrev move (g : Galois) := (stageAction A b (n+1) g)⁻¹.permMatrix ℂ

theorem commutes (g : Galois) :
    H A b n * move A b n g = move A b n g * H A b n :=
  average_comm (invisible A b n) (fineOp A b n ℂ) (reciprocal A b n ℂ)
    ((pairMove A b n).rangeRestrict g)

theorem coarse_fixed (g : Galois) (hg : stageAction A b n g = 1) :
    move A b n g * H A b n = H A b n :=
  average_fixed (invisible A b n) (fineOp A b n ℂ) (reciprocal A b n ℂ)
    ⟨(pairMove A b n).rangeRestrict g,hg⟩

theorem delta_move (g : Galois) (i : Stage A b (n+1)) :
    Pi.single (stageAction A b (n+1) g i) (1:ℂ) =
      move A b n g *ᵥ Pi.single i 1 := by
  unfold move
  rw [permMatrix_mulVec]
  funext j
  simp only [Function.comp_apply,Pi.single_apply]
  have eq : (stageAction A b (n+1) g)⁻¹ j = i ↔ j = stageAction A b (n+1) g i :=
    (Equiv.symm_apply_eq _)
  simp only [eq]

theorem push_average :
    projOp A b n ℂ * H A b n = projOp A b n ℂ :=
  average_push (invisible A b n) _ _ _ (pair_inter A b n ℂ)
    (invisible_coarse A b n ℂ) _ (reciprocal_law A b n ℂ)

def averageFamily (u : marks A b ρ (n+1)) : marks A b ρ (n+1) :=
  ⟨fun i => send A b ρ _ u (H A b n *ᵥ Pi.single i 1),by
    intro g i
    dsimp only
    rw [delta_move,mulVec_mulVec,commutes,← mulVec_mulVec]
    exact send_action A b ρ _ u g _⟩

theorem average_descends (u : marks A b ρ (n+1)) :
    ∃ v, pull A b ρ n v = averageFamily A b ρ n u := by
  apply (descent_iff A b ρ n _).mpr
  intro g hg
  let i := mark A b (n+1) 1
  change ρ g (send A b ρ _ u (H A b n *ᵥ Pi.single i 1)) =
    send A b ρ _ u (H A b n *ᵥ Pi.single i 1)
  rw [← send_action,mulVec_mulVec,coarse_fixed A b n g hg]

theorem average_pull (v : marks A b ρ n) :
    averageFamily A b ρ n (pull A b ρ n v) = pull A b ρ n v := by
  apply Subtype.ext; funext i
  change send A b ρ _ (pull A b ρ n v) (H A b n *ᵥ Pi.single i 1) = _
  rw [send_down,mulVec_mulVec,push_average,← send_down,send_point]

theorem average_idempotent (u : marks A b ρ (n+1)) :
    averageFamily A b ρ n (averageFamily A b ρ n u) = averageFamily A b ρ n u := by
  obtain ⟨v,hv⟩ := average_descends A b ρ n u
  rw [← hv,average_pull]

theorem survives_iff (u : marks A b ρ (n+1)) :
    (∃ y, projOp A b n ℂ *ᵥ y = 0 ∧ H A b n *ᵥ y = 0 ∧ send A b ρ _ u y ≠ 0) ↔
      (base A b ρ (n+1) u).val ∉ slice A b ρ n := by
  constructor
  · rintro ⟨y,dy,_,live⟩ h
    obtain ⟨v,rfl⟩ := (descent_iff A b ρ n u).mpr h
    exact live (by rw [send_down,dy,map_zero])
  · intro h
    have ne : averageFamily A b ρ n u ≠ u := by
      intro e
      apply h
      apply (descent_iff A b ρ n _).mp
      rw [← e]
      exact average_descends A b ρ n u
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (averageFamily A b ρ n u).val ≠ u.val
      from fun e => ne (Subtype.ext e))
    let y : Stage A b (n+1) → ℂ := Pi.single i 1
    have idm : H A b n * H A b n = H A b n :=
      average_idem _ _ _ (reciprocal_law A b n ℂ)
    refine ⟨H A b n *ᵥ y - y,?_,?_,?_⟩
    · rw [mulVec_sub,mulVec_mulVec,push_average,sub_self]
    · rw [mulVec_sub,mulVec_mulVec,idm,sub_self]
    · unfold y
      rw [map_sub,send_point]
      exact sub_ne_zero.mpr hi

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
