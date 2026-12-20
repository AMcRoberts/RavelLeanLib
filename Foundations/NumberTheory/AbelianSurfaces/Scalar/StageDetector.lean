/- Ravel Project, various models
An explicit pair of markings in one transition fibre. The normalization
recovers eigenvectors with coefficient one in every target module. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeterminantCharacter
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface
open scoped CategoryTheory.MonObj Classical
noncomputable section
local instance pairDec (A : Variety) [GrpObj A] : DecidableEq (Index → Points A) := Classical.typeDecidableEq _
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem kernel_le {n m : ℕ} (le : n ≤ m) (g : Galois) (e : stageAction A b m g = 1) :
    stageAction A b n g = 1 := by
  induction m,le using Nat.le_induction with
  | base => exact e
  | succ m _ ih => exact ih (down_trivial A b m g e)

def trivialAt (χ : FiniteGL →* ℂ) (n : ℕ) :=
  ∀ g : Galois, stageAction A b n g = 1 → χ (act A b g) = 1

theorem first_motion (χ : FiniteGL →* ℂ) (L : Subgroup FiniteGL)
    (op : IsOpen (L : Set FiniteGL)) (tr : ∀ t ∈ L, χ t = 1)
    (N : ℕ) (live : ¬ trivialAt A b χ N) :
    ∃ n ≥ N, trivialAt A b χ (n+1) ∧
      ∃ h, stageAction A b n h = 1 ∧ χ (act A b h) ≠ 1 := by
  obtain ⟨k,hk⟩ := stage_in_open A b L op
  have ex : ∃ n, trivialAt A b χ n := ⟨k,fun g hg => tr _ (hk g hg)⟩
  have gt : N < Nat.find ex := by
    by_contra! le
    exact live (fun g hg => Nat.find_spec ex g (kernel_le A b le g hg))
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) gt))
  refine ⟨n,by omega,by have he := Nat.find_spec ex; rw [e] at he; exact he,?_⟩
  have fail : ¬ trivialAt A b χ n := Nat.find_min ex (by omega)
  unfold trivialAt at fail
  push Not at fail
  exact fail

def pairVector (n : ℕ) (h : Galois) (a : ℂ) : Stage A b (n+1) → ℂ :=
  let i := mark A b (n+1) 1
  (a-1)⁻¹ • (Pi.single (stageAction A b (n+1) h i) 1 - Pi.single i 1)

theorem pair_new (n : ℕ) (h : Galois) (a : ℂ) (e : stageAction A b n h = 1) :
    H A b n *ᵥ pairVector A b n h a = 0 := by
  unfold pairVector
  dsimp only
  rw [mulVec_smul,mulVec_sub,delta_move,mulVec_mulVec,commutes,coarse_fixed A b n h e,
    sub_self,smul_zero]

theorem pair_closed (n : ℕ) (h : Galois) (a : ℂ) (e : stageAction A b n h = 1) :
    projOp A b n ℂ *ᵥ pairVector A b n h a = 0 := by
  have v := congrArg (fun M => M *ᵥ pairVector A b n h a) (push_average A b n)
  exact v.symm.trans (by rw [← mulVec_mulVec,pair_new A b n h a e,mulVec_zero])

theorem pair_read {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Galois →* Module.End ℂ M) (n : ℕ) (h : Galois) (a : ℂ) (ne : a ≠ 1)
    (u : marks A b ρ (n+1))
    (eig : ρ h (base A b ρ (n+1) u).val = a • (base A b ρ (n+1) u).val) :
    send A b ρ (n+1) u (pairVector A b n h a) = (base A b ρ (n+1) u).val := by
  unfold pairVector
  dsimp only
  rw [map_smul,map_sub,send_point,send_point,u.property]
  let z := (base A b ρ (n+1) u).val
  change (a-1)⁻¹ • (ρ h z - z) = z
  rw [show ρ h z = a • z from eig,show a • z - z = (a-1) • z by rw [sub_smul,one_smul],inv_smul_smul₀ (sub_ne_zero.mpr ne)]

variable {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F)) (v : Away F p bad)
    (polar : (localMatrix A b (placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      localMatrix A b (placesFrob F p bad) v = (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])

include polar in
theorem detector_above (N : ℕ) :
    ∃ (χ : FiniteGL →* ℂ) (L : Subgroup FiniteGL), IsOpen (L : Set FiniteGL) ∧
      (∀ r, χ (finiteGL r) = 1) ∧ (∀ k ∈ L, χ k = 1) ∧ (∀ t, ‖χ t‖ = 1) ∧
      ∃ n ≥ N, trivialAt A b χ (n+1) ∧
        ∃ h, stageAction A b n h = 1 ∧ χ (act A b h) ≠ 1 := by
  obtain ⟨k,_,fixed,det⟩ := deep_motion A b (placesFrob F p bad v) (placesNorm F p bad v)
    (cardinal_gt_one F v.val) (Spin.multiplier_det _ _ (by exact_mod_cast (positive F p bad v).ne') polar) N
  obtain ⟨ξ,L,op,rat,tr,ne,norm⟩ := detects A b _ det
  let χ := ξ.comp detGL
  refine ⟨χ,L,op,rat,tr,fun g => norm (detGL g),?_⟩
  exact first_motion A b χ L op tr N (fun h => ne (h _ fixed))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
