/- Ravel Project, various models
The part of a marked orbit represented by symplectic similitudes.
Two lifts give the same value because their ratio fixes the marking. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SymplecticLevels
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface NumberField
open scoped CategoryTheory.MonObj Classical
noncomputable section
local instance symDec (A : Variety) [GrpObj A] : DecidableEq (Index → Points A) := Classical.typeDecidableEq _
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : FinitePart ℚ →* Module.End ℂ M) (n : ℕ)

def supported (i : Stage A b n) :=
  ∃ g : Galois, ∃ t : FinitePart ℚ, mark A b n g = i ∧ forgetFinite t = act A b g

def symValue (w : M) (i : Stage A b n) :=
  if h : supported A b n i then π h.choose_spec.choose w else 0

theorem sym_value (w : M) (hw : atSymLevel A b π n w)
    (g : Galois) (t : FinitePart ℚ) (ht : forgetFinite t = act A b g) :
    symValue A b π n w (mark A b n g) = π t w := by
  have h : supported A b n (mark A b n g) := ⟨g,t,rfl,ht⟩
  let k := h.choose
  let u := h.choose_spec.choose
  have e : mark A b n k = mark A b n g := h.choose_spec.choose_spec.1
  have m : forgetFinite u = act A b k := h.choose_spec.choose_spec.2
  have q : π (t⁻¹*u) w = w := hw (g⁻¹*k) (t⁻¹*u)
    (by rw [map_mul,map_inv,ht,m,map_mul,map_inv])
    (by rw [map_mul,map_inv,(mark_faithful A b n k g).mp e,inv_mul_cancel])
  rw [symValue,dif_pos h]
  have a := congrArg (fun z => π t z) q
  simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] using a

def symSend (w : M) : (Stage A b n → ℂ) →ₗ[ℂ] M where
  toFun y := ∑ i, y i • symValue A b π n w i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum]

theorem sym_point (w : M) (i : Stage A b n) :
    symSend A b π n w (Pi.single i 1) = symValue A b π n w i := by
  simp [symSend,Pi.single_apply,ite_smul]

theorem sym_equivariant (w : M) (hw : atSymLevel A b π n w)
    (g : Galois) (t : FinitePart ℚ) (ht : forgetFinite t = act A b g)
    (i : Stage A b n) :
    symValue A b π n w (stageAction A b n g i) = π t (symValue A b π n w i) := by
  by_cases h : supported A b n i
  · obtain ⟨a,u,rfl,hu⟩ := h
    rw [← mark_mul,sym_value A b π n w hw _ (t*u) (by rw [map_mul,ht,hu,map_mul]),
      sym_value A b π n w hw _ u hu,map_mul,Module.End.mul_apply]
  · have no : ¬ supported A b n (stageAction A b n g i) := by
      rintro ⟨a,u,e,hu⟩
      exact h ⟨g⁻¹*a,t⁻¹*u,by rw [mark_mul,e,map_inv]; exact Equiv.symm_apply_apply _ _,
        by rw [map_mul,map_inv,ht,hu,map_mul,map_inv]⟩
    rw [symValue,dif_neg no,symValue,dif_neg h,map_zero]

theorem sym_action (w : M) (hw : atSymLevel A b π n w)
    (g : Galois) (t : FinitePart ℚ) (ht : forgetFinite t = act A b g)
    (y : Stage A b n → ℂ) :
    symSend A b π n w ((stageAction A b n g)⁻¹.permMatrix ℂ *ᵥ y) =
      π t (symSend A b π n w y) := by
  let e := stageAction A b n g
  rw [permMatrix_mulVec]
  change (∑ i, y (e.symm i) • symValue A b π n w i) = π t (∑ i, y i • symValue A b π n w i)
  rw [map_sum,← Equiv.sum_comp e (fun i => y (e.symm i) • symValue A b π n w i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply,map_smul]
  exact congrArg (fun z => y i • z) (sym_equivariant A b π n w hw g t ht i)

theorem read_pair (w : M) (hw : atSymLevel A b π (n+1) w)
    (g : Galois) (t : FinitePart ℚ) (ht : forgetFinite t = act A b g)
    (a : ℂ) (ne : a ≠ 1) (hit : π t w = a • w) :
    symSend A b π (n+1) w (pairVector A b n g a) = w := by
  unfold pairVector; dsimp only
  rw [map_smul,map_sub,sym_point,sym_point,sym_equivariant A b π _ w hw _ t ht,
    sym_value A b π _ w hw 1 1 (by rw [map_one,map_one]),map_one,Module.End.one_apply,hit,
    show a • w - w = (a-1) • w by rw [sub_smul,one_smul],inv_smul_smul₀ (sub_ne_zero.mpr ne)]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
