/- Ravel Project, various models
A canonical reverse arrow for each pair of depths. Multiplication by
p^k on the source descends over a gap k. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrincipalDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "q" => forwardOver A d (H)
local notation "Y" => principalOrbit A d
local notation "P" => totalObject A

theorem depth_drop (m k : ℕ) (x : Quad A) :
    x ∈ (K) m ↔ ∃ y ∈ (K) (m+k), p^k • y = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,ih]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (kernel_drop A d (m+k) y).mp hy
      exact ⟨z,hz,by rw [pow_succ,mul_smul]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨p • y,(kernel_drop A d (m+k) _).mpr ⟨y,hy,rfl⟩,by rw [pow_succ,mul_smul]⟩

theorem coords_power {S : ClosedVariety} (x : S ⟶ P) (k : ℕ) :
    sourceCoords A S (x^k) = k • sourceCoords A S x := by
  induction k with
  | zero =>
    rw [pow_zero,zero_smul]
    have h := congrArg (sourceCoords A S) (mul_one x)
    rw [tuple_mul,plusFour,Equiv.apply_symm_apply] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  | succ k ih => rw [pow_succ,tuple_mul,plusFour,Equiv.apply_symm_apply,ih,add_smul,one_smul]

theorem exists_backward (m k : ℕ) :
    ∃ f : (Y) (m+k) ⟶ (Y) m, (q) (m+k) ≫ f = ((q) m)^(p^k) := by
  apply descend_over
  intro S x y e
  apply test_shift A d (H) (m+k) x y e
  intro U z g h
  let t : (K) m := ⟨p^k • g.val,(depth_drop A d m k _).mpr ⟨g.val,g.property,rfl⟩⟩
  have pow : ((z ≫ y) ≫ shiftOver A d (H) (m+k) g)^(p^k) =
      ((z ≫ y)^(p^k)) ≫ shiftOver A d (H) m t := by
    apply (sourceCoords A U).injective
    rw [coords_power,read_shift,read_shift,coords_power,smul_add]
    exact congrArg (_ + ·) (map_nsmul (restrictFour A (testBase U)) (p^k) g.val).symm
  rw [← Category.assoc,← Category.assoc,h,MonObj.comp_pow,MonObj.comp_pow,
    ← MonObj.pow_comp _ _ ((q) m),← MonObj.pow_comp _ _ ((q) m),pow,shift_cancel]

def backward (m k : ℕ) := (exists_backward A d m k).choose

theorem backward_eval (m k : ℕ) :
    (q) (m+k) ≫ backward A d m k = ((q) m)^(p^k) :=
  (exists_backward A d m k).choose_spec

theorem backward_on_test (m k : ℕ) {S : ClosedVariety} (x : S ⟶ P) :
    (x ≫ (q) (m+k)) ≫ backward A d m k = (x ≫ (q) m)^(p^k) := by
  rw [Category.assoc,backward_eval,MonObj.comp_pow]

instance backward_hom (m k : ℕ) : IsMonHom (backward A d m k) := by
  apply group_map_test
  apply binary_ext A d (H) (m+k)
  intro S x y
  rw [← Category.assoc,← Category.assoc _ (_ ⊗ₘ _),lift_map]
  change ((x ≫ (q) (m+k)) * (y ≫ (q) (m+k))) ≫ backward A d m k =
    ((x ≫ (q) (m+k)) ≫ backward A d m k) * ((y ≫ (q) (m+k)) ≫ backward A d m k)
  rw [← MonObj.mul_comp,backward_on_test,backward_on_test,backward_on_test,MonObj.mul_comp,mul_pow]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
