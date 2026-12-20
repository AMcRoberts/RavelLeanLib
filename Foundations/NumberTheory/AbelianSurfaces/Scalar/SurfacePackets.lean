/- Ravel Project, various models
Specialize the packet argument to the geometric contravariant action.
Record what an apparent 2+2 match at all good places would force. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AbsolutePacketTests
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry Matrix Betti
open scoped CategoryTheory.MonObj
noncomputable section
variable (F : Type) [Field F] [NumberField F]
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

abbrev baseAction := (matrixAction b (action A)).comp (baseSubgroup F).subtype

def goodElement (bad : Finset (Place F)) (v : Away F p bad) : baseSubgroup F :=
  ⟨placesFrob F p bad v,frob_over_base F v.val⟩

set_option maxHeartbeats 550000 in
theorem split_packet_trace {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (emb : ℚ_[p] →+* E) (cont : Continuous emb)
    (bad : Finset (Place F)) (σ τ : baseSubgroup F →* Spin.Two E)
    (cs : Continuous σ) (ct : Continuous τ) :
    (¬ IsSemisimpleModule (MonoidAlgebra ℚ_[p] (baseSubgroup F))
      (Spin.Space (baseAction F A b))) ∨
    (∃ L : Spin.Intertwiners (baseAction F A b), ∀ c : ℚ_[p], ∃ x, L x ≠ c • x) ∨
    (∃ v : Away F p bad, emb (localMatrix A b (placesFrob F p bad) v).trace ≠
      (σ (goodElement F bad v)).trace + (τ (goodElement F bad v)).trace) ∨
    ∃ U : Set (baseSubgroup F), U.Nonempty ∧ IsOpen U ∧
      (∀ g ∈ U, ∀ u : baseSubgroup F, u*g*u⁻¹ ∈ U) ∧
      (∀ v : Away F p bad, goodElement F bad v ∉ U) ∧
      (∀ g ∈ U, emb (baseAction F A b g).trace ≠ (σ g).trace + (τ g).trace) := by
  classical
  let ρ := matrixAction b (action A)
  rcases Spin.absolute_tests ρ (baseSubgroup F) with h | h | ⟨a,tests⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  let U := Spin.mismatch (Spin.extend ρ emb) (baseSubgroup F) σ τ
  have c : Continuous (Spin.extend ρ emb) := by
    apply continuous_matrix
    intro i j
    exact cont.comp ((continuous_rational A b).matrix_elem i j)
  obtain ⟨ne,op,stable⟩ := Spin.open_mismatch (Spin.extend ρ emb) (baseSubgroup F)
    a (tests emb) c σ τ cs ct
  have read (g : baseSubgroup F) (hg : g ∈ U) :
      emb (baseAction F A b g).trace ≠ (σ g).trace + (τ g).trace := by
    rw [AddMonoidHom.map_trace]
    exact hg
  by_cases hit : ∃ v : Away F p bad, goodElement F bad v ∈ U
  · obtain ⟨v,hv⟩ := hit
    exact Or.inl ⟨v,read (goodElement F bad v) hv⟩
  · exact Or.inr ⟨U,ne,op,stable,not_exists.mp hit,read⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
