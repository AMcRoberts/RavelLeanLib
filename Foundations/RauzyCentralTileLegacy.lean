import Foundations.RauzyCentralTile

/-! Legacy classification-specific wrappers retained outside the active method closure. -/
namespace Foundations
namespace RauzyCentralTile

structure SiegelPisotSubstitution (A : Type*) [Fintype A] [DecidableEq A]
    extends SiegelSubstitutionData A where
  primitive : Matrix.IsPrimitive (incidence.map (fun n => (n : ℝ)))
  dominantEigenvalue : ℝ
  dominant_gt_one : 1 < dominantEigenvalue
  dominant_is_eigenvalue :
    ∃ v : A → ℝ, v ≠ 0 ∧
      (incidence.map (fun n => (n : ℝ))) *ᵥ v = dominantEigenvalue • v
  conjugates : Set ℂ
  conjugates_contract : ∀ γ ∈ conjugates, ‖γ‖ < 1
  algebraicNorm : ℚ
  unit : algebraicNorm = 1 ∨ algebraicNorm = -1
  irreducible : (minpoly ℚ dominantEigenvalue).natDegree = Fintype.card A

structure CentralTileTheoremBlock (A E : Type*) [Fintype A] [DecidableEq A]
    [TopologicalSpace E] where
  data : SiegelPisotSubstitution A
  tile : Set E
  subtile : A → Set E
  compact : IsCompact tile
  compact_subtile : ∀ a, IsCompact (subtile a)
  closure_interior : ∀ a, IsClosed (subtile a)
  prefix_suffix_equation : ∀ a, subtile a ⊆ tile

end RauzyCentralTile
end Foundations
