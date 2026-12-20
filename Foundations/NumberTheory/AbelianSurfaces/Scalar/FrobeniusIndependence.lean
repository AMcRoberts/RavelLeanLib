/- Ravel Project, various models
Different choices of prolongation of a place give conjugate arithmetic
actions modulo inertia. The argument works over the full Galois group. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AbsoluteFrobenius
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Frobenius
open Matrix
open scoped Pointwise

variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    [Algebra.IsInvariant A B G]

theorem compare (P : Ideal A) (Q Q' : Ideal B) [Q.IsPrime] [Q'.IsPrime]
    [Q.LiesOver P] [Q'.LiesOver P] (g h : G)
    (hg : IsArithFrobAt A g Q) (hh : IsArithFrobAt A h Q') :
    ∃ u : G, (u*g*u⁻¹)*h⁻¹ ∈ Q'.inertia G := by
  obtain ⟨u,hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := A) (G := G) Q Q' ((Ideal.over_def Q P).symm.trans (Ideal.over_def Q' P))
  have e := IsArithFrobAt.conj hg u
  rw [← hu] at e
  exact ⟨u,IsArithFrobAt.mul_inv_mem_inertia e hh⟩

theorem same_charpoly {K I : Type} [CommRing K] [Fintype I] [DecidableEq I]
    (P : Ideal A) (Q Q' : Ideal B) [Q.IsPrime] [Q'.IsPrime]
    [Q.LiesOver P] [Q'.LiesOver P] (g h : G)
    (hg : IsArithFrobAt A g Q) (hh : IsArithFrobAt A h Q')
    (ρ : G →* Matrix I I K) (unramified : ∀ i ∈ Q'.inertia G, ρ i = 1) :
    (ρ g⁻¹).charpoly = (ρ h⁻¹).charpoly := by
  obtain ⟨u,hu⟩ := compare P Q Q' g h hg hh
  have eq := unramified _ hu
  have e : ρ h⁻¹ = ρ (u*g⁻¹*u⁻¹) := by
    calc
      _ = ρ (u*g⁻¹*u⁻¹) * ρ (u*g*u⁻¹*h⁻¹) := by rw [← map_mul]; congr 1; group
      _ = _ := by rw [eq,mul_one]
  rw [e,map_mul,map_mul,charpoly_mul_comm,← Matrix.mul_assoc,← map_mul ρ u⁻¹ u,
    inv_mul_cancel,map_one,one_mul]
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Frobenius
