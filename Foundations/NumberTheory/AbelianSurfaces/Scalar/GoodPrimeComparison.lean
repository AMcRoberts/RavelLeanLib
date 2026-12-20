/- Ravel Project, various models
Pass from full good-place polynomials to all traces. In particular the
split packet can no longer hide on an open set missed by Frobenius. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicCoverage
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section
variable (F : Type) [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (bad : Finset (Place F))
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
attribute [local instance] absoluteGalois

theorem good_power_density {D : Type} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (q : baseSubgroup F →* D) (cq : Continuous q) (onto : Function.Surjective q) (x : D) :
    ∃ v : Away F p bad, ∃ n : ℕ, IsConj (q (goodElement F bad v)^n) x := by
  let := Fintype.ofFinite D
  exact frobenius_powers F p bad q onto
    (fun H => (isOpen_discrete (H : Set D)).preimage cq) x

theorem trace_from_good (ρ σ : baseSubgroup F →* Four E) (c : Continuous ρ) (d : Continuous σ)
    (eq : ∀ v : Away F p bad, (ρ (goodElement F bad v)).charpoly =
      (σ (goodElement F bad v)).charpoly) (g : baseSubgroup F) :
    (ρ g).trace = (σ g).trace := by
  have : CompactSpace (baseSubgroup F) := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen _ (base_open F)).isCompact
  by_contra ne
  exact no_omission F p bad (Spin.omitted_of_polynomials _ ρ σ c d eq ⟨g,ne⟩)

theorem power_trace_from_good (ρ σ : baseSubgroup F →* Four E)
    (c : Continuous ρ) (d : Continuous σ)
    (eq : ∀ v : Away F p bad, (ρ (goodElement F bad v)).charpoly =
      (σ (goodElement F bad v)).charpoly) (g : baseSubgroup F) (n : ℕ) :
    (ρ g ^ n).trace = (σ g ^ n).trace := by
  rw [← map_pow,← map_pow]
  exact trace_from_good F bad ρ σ c d eq _

omit [IsTopologicalRing E] [T2Space E] in
theorem continuous_blocks (σ τ : baseSubgroup F →* Spin.Two E)
    (cs : Continuous σ) (ct : Continuous τ) :
    Continuous (Spin.blocks σ τ) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun g => fromBlocks (σ g) 0 0 (τ g) i j)
  cases i <;> cases j <;> rename_i i j
  · exact cs.matrix_elem i j
  · exact continuous_const
  · exact continuous_const
  · exact ct.matrix_elem i j

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

set_option maxHeartbeats 650000 in
theorem split_good_prime (emb : ℚ_[p] →+* E) (ce : Continuous emb)
    (σ τ : baseSubgroup F →* Spin.Two E) (cs : Continuous σ) (ct : Continuous τ) :
    (¬ IsSemisimpleModule (MonoidAlgebra ℚ_[p] (baseSubgroup F))
      (Spin.Space (baseAction F A b))) ∨
    (∃ L : Spin.Intertwiners (baseAction F A b), ∀ c : ℚ_[p], ∃ x, L x ≠ c • x) ∨
    ∃ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb ≠
      (Spin.blocks σ τ (goodElement F bad v)).charpoly := by
  classical
  let r := matrixAction b (action A)
  rcases Spin.absolute_tests r (baseSubgroup F) with h | h | ⟨a,tests⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  obtain ⟨i,j,ne⟩ := (tests emb).1 σ τ
  let ρ := (Spin.extend r emb).comp (baseSubgroup F).subtype
  have c : Continuous ρ := by
    apply continuous_matrix
    intro i j
    exact ce.comp (((continuous_rational A b).matrix_elem i j).comp continuous_subtype_val)
  by_contra! eq
  have he (v : Away F p bad) : (ρ (goodElement F bad v)).charpoly =
      (Spin.blocks σ τ (goodElement F bad v)).charpoly := by
    rw [← eq v,← Matrix.charpoly_map]
    rfl
  have e := trace_from_good F bad ρ (Spin.blocks σ τ) c (continuous_blocks F σ τ cs ct) he
    (a i * a j)
  rw [Spin.blocks_trace] at e
  exact ne e

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
