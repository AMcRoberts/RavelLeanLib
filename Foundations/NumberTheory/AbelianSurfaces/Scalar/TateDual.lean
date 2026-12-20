/- Ravel Project, various models
Dual Tate action and rational reversal of integral isogenies. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate
noncomputable section
variable (p : ℕ) [Fact p.Prime]
    {M N G : Type*} [AddCommGroup M] [AddCommGroup N] [Group G]

abbrev Dual (M : Type*) [AddCommGroup M] := ModuleAt p M →ₗ[ℤ_[p]] ℚ_[p]

def pull (f : M →+ N) : Dual p N →ₗ[ℚ_[p]] Dual p M where
  toFun φ := φ.comp (map p f)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def dualAction (ρ : G →* AddMonoid.End M) : G →* Module.End ℚ_[p] (Dual p M) where
  toFun g := pull p (ρ g⁻¹)
  map_one' := by rw [inv_one,map_one]; rfl
  map_mul' g h := by rw [mul_inv_rev,map_mul]; rfl

theorem pairing (ρ : G →* AddMonoid.End M) (g : G) (φ : Dual p M) (x : ModuleAt p M) :
    dualAction p ρ g φ (action p ρ g x) = φ x := by
  change φ (action p ρ g⁻¹ (action p ρ g x)) = _
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem residue_iff (ρ : G →* AddMonoid.End M) (g h : G) (x : ModuleAt p M) (n : ℕ) :
    ρ g (x.val n) = ρ h (x.val n) ↔
      ∃ y : ModuleAt p M, (p : ℤ_[p])^n • y = action p ρ g x - action p ρ h x := by
  rw [← kernel,← sub_eq_zero]
  rfl

theorem pull_intertwines (ρ : G →* AddMonoid.End M) (σ : G →* AddMonoid.End N)
    (u : M →+ N) (eq : ∀ g x, u (ρ g x) = σ g (u x)) (g : G) (φ : Dual p N) :
    pull p u (dualAction p σ g φ) = dualAction p ρ g (pull p u φ) := by
  apply LinearMap.ext
  intro x
  change φ (map p (σ g⁻¹) (map p u x)) = φ (map p u (map p (ρ g⁻¹) x))
  exact congrArg φ (Subtype.ext (funext fun n => (eq g⁻¹ (x.val n)).symm))

theorem pull_composite (u : M →+ N) (v : N →+ M)
    (m : ℕ) (h : ∀ x, v (u x) = m • x) (φ : Dual p M) :
    pull p u (pull p v φ) = (m : ℚ_[p]) • φ := by
  apply LinearMap.ext
  intro x
  have e : map p v (map p u x) = m • x := Subtype.ext (funext fun n => h (x.val n))
  change φ (map p v (map p u x)) = (m : ℚ_[p]) • φ x
  rw [e,map_nsmul,Nat.cast_smul_eq_nsmul]

def isogenyEquiv (u : M →+ N) (v : N →+ M) (m : ℕ) (nz : m ≠ 0)
    (l : ∀ x, v (u x) = m • x) (r : ∀ x, u (v x) = m • x) :
    Dual p N ≃ₗ[ℚ_[p]] Dual p M where
  toLinearMap := pull p u
  invFun φ := (m : ℚ_[p])⁻¹ • pull p v φ
  left_inv φ := by
    change (m : ℚ_[p])⁻¹ • pull p v (pull p u φ) = φ
    rw [pull_composite p v u m r,inv_smul_smul₀ (by exact_mod_cast nz)]
  right_inv φ := by
    change pull p u ((m : ℚ_[p])⁻¹ • pull p v φ) = φ
    rw [map_smul,pull_composite p u v m l,inv_smul_smul₀ (by exact_mod_cast nz)]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate
