import Foundations.NaturalExtensionDynamics
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Finite-level character coordinates on the companion solenoid.
The lattice is the power-basis integer lattice, not the alphabet return
lattice (which can be top). Translation frequencies are distinct from the
inflation eigenvalue. No Parry measure-conjugacy is assumed here. -/

namespace Foundations.Spectral.CompanionSolenoid
open Foundations
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators
variable {n : ℕ}
abbrev Torus (n : ℕ) := Fin n → UnitAddCircle

def torusEnd (A : Matrix (Fin n) (Fin n) ℤ) (x : Torus n) : Torus n :=
  fun i => ∑ j, A i j • x j

theorem torusEnd_add (A : Matrix (Fin n) (Fin n) ℤ) (x y : Torus n) :
    torusEnd A (x+y) = torusEnd A x + torusEnd A y := by
  funext i
  simp [torusEnd,zsmul_add,Finset.sum_add_distrib]

theorem torusEnd_real (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    torusEnd A (fun i => (v i : UnitAddCircle)) =
      fun i => (((A.map (Int.castRingHom ℝ)).mulVec v) i : UnitAddCircle) := by
  funext i
  change (∑ j, A i j • (v j : UnitAddCircle)) =
    ((∑ j, (A i j : ℝ)*v j : ℝ) : UnitAddCircle)
  simp only [← QuotientAddGroup.mk_zsmul,zsmul_eq_mul]
  rw [← QuotientAddGroup.mk_sum]

abbrev Solenoid (A : Matrix (Fin n) (Fin n) ℤ) := NaturalExtension (torusEnd A)

/-- A structural expanding direction; row constructors must supply its
eigenvector equation from the actual relation. -/
structure Direction (A : Matrix (Fin n) (Fin n) ℤ) where
  beta : ℝ
  beta_ne_zero : beta ≠ 0
  vector : Fin n → ℝ
  eigen : (A.map (Int.castRingHom ℝ)).mulVec vector = beta • vector

noncomputable def shift (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A)
    (t : ℝ) (x : Solenoid A) : Solenoid A where
  coord k := x.coord k + fun i => (((D.beta^k)⁻¹*t*D.vector i : ℝ) : UnitAddCircle)
  bond k := by
    rw [torusEnd_add,x.bond,torusEnd_real]
    congr 1
    funext i
    congr 1
    change ((A.map (Int.castRingHom ℝ)).mulVec (((D.beta^(k+1))⁻¹*t) • D.vector)) i = _
    rw [Matrix.mulVec_smul,D.eigen]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [pow_succ,mul_inv_rev]
    field_simp [D.beta_ne_zero]

noncomputable def translationFlow (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) :
    RealFlow (Solenoid A) where
  act := shift A D
  zero_act := by intro x; apply NaturalExtension.ext_coord; intro k; ext i; simp [shift]
  add_act := by
    intro s t x
    apply NaturalExtension.ext_coord
    intro k
    ext i
    simp only [shift,Pi.add_apply]
    rw [add_assoc,← QuotientAddGroup.mk_add]
    congr 1
    ring

noncomputable def phase (A : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (m : Fin n → ℤ) (x : Solenoid A) : UnitAddCircle :=
  ∑ i, m i • x.coord k i

noncomputable def frequency (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A)
    (k : ℕ) (m : Fin n → ℤ) : ℝ := ∑ i, (m i : ℝ)*(D.beta^k)⁻¹*D.vector i

theorem phase_shift (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A)
    (k : ℕ) (m : Fin n → ℤ) (t : ℝ) (x : Solenoid A) :
    phase A k m (shift A D t x) = phase A k m x + (frequency A D k m*t : UnitAddCircle) := by
  simp only [phase,shift,Pi.add_apply,zsmul_add,Finset.sum_add_distrib]
  congr 1
  simp only [← QuotientAddGroup.mk_zsmul,zsmul_eq_mul]
  rw [← QuotientAddGroup.mk_sum]
  congr 1
  simp only [frequency,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Finite character coordinates separate inverse-limit points; in particular
no finite-place or non-unit branch is discarded by this coordinate system. -/
theorem phases_separate (A : Matrix (Fin n) (Fin n) ℤ) (x y : Solenoid A)
    (h : ∀ k m, phase A k m x = phase A k m y) : x = y := by
  classical
  apply NaturalExtension.ext_coord
  intro k
  funext i
  have hi := h k (Pi.single i 1)
  simpa [phase] using hi

noncomputable def character (A : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (m : Fin n → ℤ) (x : Solenoid A) : ℂ := fourier 1 (phase A k m x)

theorem character_eigenfunction (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A)
    (k : ℕ) (m : Fin n → ℤ) :
    IsFlowEigenfunction (translationFlow A D) (frequency A D k m) (character A k m) := by
  intro t x
  change fourier 1 (phase A k m (shift A D t x)) = _
  rw [phase_shift]
  have hadd : ∀ a b : UnitAddCircle, fourier 1 (a+b) = fourier 1 a * fourier 1 b := by
    intro a b
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [hadd,fourier_coe_apply]
  simp only [Int.cast_one,Complex.ofReal_one,one_mul,div_one,character,circleCharacter,Complex.ofReal_mul]
  ac_rfl

theorem characters_separate (A : Matrix (Fin n) (Fin n) ℤ) (x y : Solenoid A)
    (h : ∀ k m, character A k m x = character A k m y) : x = y := by
  apply phases_separate A x y
  intro k m
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [character,fourier_apply,one_zsmul] using h k m

theorem character_norm (A : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (m : Fin n → ℤ) (x : Solenoid A) : ‖character A k m x‖ = 1 := by
  exact Circle.norm_coe _

theorem phase_refine (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    (m : Fin n → ℤ) (x : Solenoid A) :
    phase A k m x = phase A (k+1) (A.transpose.mulVec m) x := by
  simp only [phase,← x.bond k,torusEnd,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

end Foundations.Spectral.CompanionSolenoid
