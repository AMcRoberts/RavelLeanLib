/- Ravel Project, various models
For a full Tate frame, the stabilizer of one point already fixes the
whole finite orbit. Identify its transition kernel with congruence. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitGrowth
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry Matrix Betti
open scoped CategoryTheory.MonObj Classical
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

def mark (n : ℕ) (g : Galois) : Stage A b n := ⟨_,g,rfl⟩

theorem mark_surj (n : ℕ) : Function.Surjective (mark A b n) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

theorem mark_mul (n : ℕ) (g h : Galois) :
    mark A b n (g*h) = stageAction A b n g (mark A b n h) :=
  Subtype.ext (funext (snapshot_mul A b n g h))

theorem mark_down (n : ℕ) (g : Galois) :
    down A b n (mark A b (n+1) g) = mark A b n g :=
  Subtype.ext (funext (snapshot_down A b n g))

theorem dual_mul (n : ℕ) (g h : Galois) :
    dualAt A b n (g*h) = dualAt A b n g * dualAt A b n h := by
  unfold dualAt
  rw [map_mul,Matrix.map_mul]

theorem mark_eq_iff (n : ℕ) (g h : Galois) :
    mark A b n g = mark A b n h ↔ dualAt A b n g⁻¹ = dualAt A b n h⁻¹ := by
  rw [← snapshot_iff_dual,inv_inv,inv_inv]
  exact Subtype.ext_iff

theorem mark_faithful (n : ℕ) (g h : Galois) :
    mark A b n g = mark A b n h ↔ stageAction A b n g = stageAction A b n h := by
  constructor
  · intro e
    apply Equiv.ext
    intro y
    obtain ⟨a,rfl⟩ := mark_surj A b n y
    rw [← mark_mul,← mark_mul,mark_eq_iff,_root_.mul_inv_rev,_root_.mul_inv_rev,
      dual_mul,dual_mul,(mark_eq_iff A b n g h).mp e]
  · intro e
    have h₁ := mark_mul A b n g 1
    have h₂ := mark_mul A b n h 1
    rw [mul_one,e] at h₁
    rw [mul_one] at h₂
    exact h₁.trans h₂.symm

theorem congruence_iff (n : ℕ) (g h : Galois) :
    stageAction A b n g = stageAction A b n h ↔ dualAt A b n g = dualAt A b n h := by
  rw [← _root_.inv_inj,← map_inv,← map_inv,← mark_faithful,mark_eq_iff,inv_inv,inv_inv]

theorem fibre_motion (n : ℕ) (i j : Stage A b (n+1)) :
    down A b n i = down A b n j ↔
    ∃ g : Galois, stageAction A b n g = 1 ∧ stageAction A b (n+1) g i = j := by
  constructor
  · obtain ⟨a,rfl⟩ := mark_surj A b _ i
    obtain ⟨c,rfl⟩ := mark_surj A b _ j
    rw [mark_down,mark_down,mark_faithful]
    intro eq
    refine ⟨c*a⁻¹,?_,?_⟩
    · rw [map_mul,map_inv,eq,mul_inv_cancel]
    · rw [← mark_mul,inv_mul_cancel_right]
  · rintro ⟨g,h,rfl⟩
    rw [equivariant_down,h]; rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
