/- Ravel Project, various models
The signed Tate image of fine markings in one coarse fibre, and the
signed column operation on actual Galois word columns. Two markings
over the same coarse point differ by a depth-one tuple read from the
first congruence layer. A word combination whose old rows cancel
modulo pⁿ places its normalized layer in the orbit span at depth n+1. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TorsionSaturation
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SingleReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)
local notation "O" => ℤ_[p]
local notation "Δ" => integralDual b (action A)

/-- Matrix points at a fixed depth, as an additive map. -/
def pointsHom (n : ℕ) : Four O →+ Quad A where
  toFun := matrixPoints A b n
  map_zero' := by
    funext i; change (Tate.synth b 0).val n = 0; rw [map_zero]; rfl
  map_add' X Y := by
    funext i; change (Tate.synth b (X i + Y i)).val n = _; rw [map_add]; rfl

/-- **Signed image of a fibre difference.** If `k` acts trivially on the
frame at depth `n`, the two fine markings `g` and `g k` at depth `n+1`
differ by the depth-one tuple of `Δ g * Z`, where `Δ k = 1 + pⁿ Z`. -/
theorem fibre_image (n : ℕ) (g k : Galois)
    (fix : matrixPoints A b n (Δ k) = matrixPoints A b n 1) :
    ∃ Z : Four O, Δ k = 1 + (p : O)^n • Z ∧
      matrixPoints A b (n+1) (Δ (g * k)) - matrixPoints A b (n+1) (Δ g) =
        matrixPoints A b 1 (Δ g * Z) := by
  obtain ⟨Z,hZ⟩ := matrix_congruence A b fix
  refine ⟨Z,hZ,?_⟩
  have e : Δ (g * k) = Δ g + (p : O)^n • (Δ g * Z) := by
    rw [map_mul,hZ,mul_add,mul_one,mul_smul_comm]
  have add := (pointsHom A b (n+1)).map_add (Δ g) ((p : O)^n • (Δ g * Z))
  change matrixPoints A b (n+1) (Δ g + (p : O)^n • (Δ g * Z)) =
    matrixPoints A b (n+1) (Δ g) + matrixPoints A b (n+1) ((p : O)^n • (Δ g * Z)) at add
  rw [e,add,add_sub_cancel_left,shift_points A b (Δ g * Z) 1 n]

/-- **Signed column cancellation on word columns.** For words in `H`
whose integer combination cancels the old rows modulo `pⁿ`, the
normalized layer `Z` gives a depth-one tuple in the orbit span at depth
`n+1`. It is literally the signed sum of the word markings. -/
theorem signed_column (n : ℕ) {m : ℕ} (w : Fin m → H) (c : Fin m → ℤ) (Z : Four O)
    (cancel : ∑ i, c i • Δ (w i) = (p : O)^n • Z) :
    matrixPoints A b 1 Z = ∑ i, c i • snapshot A b (n+1) (w i : Galois)⁻¹ ∧
      matrixPoints A b 1 Z ∈ orbitKernel A b H (n+1) := by
  have sum : matrixPoints A b (n+1) (∑ i, c i • Δ (w i)) =
      ∑ i, c i • snapshot A b (n+1) (w i : Galois)⁻¹ := by
    change pointsHom A b (n+1) (∑ i, c i • Δ (w i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    exact congrArg (fun q => c i • q) (matrix_orbit A b (n+1) (w i))
  have top : matrixPoints A b (n+1) (∑ i, c i • Δ (w i)) = matrixPoints A b 1 Z := by
    rw [cancel]; exact shift_points A b Z 1 n
  refine ⟨top.symm.trans sum,?_⟩
  rw [← top]
  apply words_at A b H (n+1)
  refine Submodule.sum_mem _ fun i _ => ?_
  have mem : Δ (w i) ∈ integralWords A b H :=
    Submodule.subset_span ⟨w i,rfl⟩
  exact Submodule.smul_of_tower_mem _ (c i) mem

/-- **Second-order signed cancellation.** For two elements trivial on the
frame at depth `n`, the inclusion–exclusion of the four fine markings
`g`, `g k₁`, `g k₂`, `g k₁ k₂` at depth `2n+1` is the depth-one tuple of
the product of the two normalized layers. -/
theorem product_image (n : ℕ) (g k₁ k₂ : Galois)
    (fix₁ : matrixPoints A b n (Δ k₁) = matrixPoints A b n 1)
    (fix₂ : matrixPoints A b n (Δ k₂) = matrixPoints A b n 1) :
    ∃ Z₁ Z₂ : Four O, Δ k₁ = 1 + (p : O)^n • Z₁ ∧ Δ k₂ = 1 + (p : O)^n • Z₂ ∧
      matrixPoints A b (2*n+1) (Δ (g * k₁ * k₂) - Δ (g * k₁) - Δ (g * k₂) + Δ g) =
        matrixPoints A b 1 (Δ g * (Z₁ * Z₂)) := by
  obtain ⟨Z₁,h₁⟩ := matrix_congruence A b fix₁
  obtain ⟨Z₂,h₂⟩ := matrix_congruence A b fix₂
  refine ⟨Z₁,Z₂,h₁,h₂,?_⟩
  have e : Δ (g * k₁ * k₂) - Δ (g * k₁) - Δ (g * k₂) + Δ g =
      (p : O)^(2*n) • (Δ g * (Z₁ * Z₂)) := by
    simp only [map_mul,h₁,h₂,mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,
      smul_add,smul_smul,mul_assoc,two_mul,pow_add]
    abel
  rw [e]
  exact shift_points A b _ 1 (2*n)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.product_image
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fibre_image
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.signed_column
