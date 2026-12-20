import Implementation.Substitutions.ParrySingletonSpectrum
import Implementation.Substitutions.SourceCoordinateArtifacts
import Implementation.Substitutions.SourceNeighborNonUnitRows

/-! Computed relation -> configuration-hierarchy coordinates for the integer
row. No frozen certificate or supplied law proof is substituted for execution. -/
namespace Implementation.Substitutions.SourceCoordinates.SingletonExamples
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable MeasureTheory
open Foundations.Substitutions.ParryReturn
set_option maxRecDepth 100000

def three : ParrySourceParam :=
  Implementation.Substitutions.SourceNeighborCertifiedRows.integerThree

theorem three_beta : three.domain.β = 3 := by
  have h := three.domain.root
  change three.domain.β ^ 1 = ∑ i : Fin 1, (([3] : List ℤ).getD i.val 0 : ℝ) * three.domain.β ^ i.val at h
  simpa [Fin.sum_univ_succ] using h

theorem three_singleton : three.scan.N = 1 := by
  classical
  rw [three.scan_N_eq]
  have hz : greedyState three.domain 1 = 0 := by
    rw [show (1 : ℕ) = 0+1 from rfl,greedyState_succ,greedyState_zero,three_beta]
    norm_num [Int.fract]
  have hle : greedyCut three.domain ≤ 1 := Nat.find_min' (greedyState_cut_exists three.domain) (Or.inl hz)
  have hp := greedyCut_pos three.domain
  omega

theorem three_digit : three.scan.digits.getD 0 0 = 3 := by
  have h := singleton_beta three three_singleton
  rw [three_beta] at h
  exact_mod_cast h.symm

noncomputable def threeFactor := singletonHierarchyFactor three three_singleton
noncomputable def threeInverse := singletonHierarchyInverse three three_singleton

theorem three_factor_inverse (z : PhaseSpace three) : threeFactor (threeInverse z) = z :=
  (singletonHierarchyEquiv three three_singleton).apply_symm_apply z

theorem three_configuration_inverse (C : SingletonTilingHierarchy three three_singleton) :
    threeInverse (threeFactor C) = C :=
  (singletonHierarchyEquiv three three_singleton).symm_apply_apply C

theorem three_translation (C : SingletonTilingHierarchy three three_singleton) (t : ℝ) :
    threeFactor ((singletonHierarchyFlow three three_singleton).act t C) =
      (flow three).act t (threeFactor C) := singleton_factor_translation _ _ _ _

theorem three_factor_measure (ν : Measure (PhaseSpace three)) :
    MeasurePreserving threeFactor (singletonHierarchyMeasure three three_singleton ν) ν :=
  singleton_factor_measurePreserving _ _ _

/-- Translation frequency 1/3, not inflation eigenvalue 3. -/
theorem three_frequency_one_third :
    IsFlowEigenfunction (singletonHierarchyFlow three three_singleton) (1/3)
      (character three ⟨1,[1]⟩ ∘ threeFactor) := by
  have h := singleton_coordinate_eigenfunction three three_singleton ⟨1,[1]⟩
  rw [singleton_frequency three three_singleton,three_beta] at h
  norm_num at h
  exact h

/-- The general conjugacy theorems, at the row `[3]`. -/
noncomputable def threeConjugacy := singletonConjugacy three three_singleton

theorem three_coordinates_complete :
    (Submodule.span ℂ (Set.range threeConjugacy.characterL2)).topologicalClosure = ⊤ :=
  threeConjugacy.characters_complete

/-- An actual row spectral theorem, for its Barge inflation-hierarchy tiling flow with the proved
invariant probability measure; an instance of the general `SourceConfigurationConjugacy` theorem. -/
theorem three_pureDiscreteSpectra :
    Foundations.Substitutions.Geometry.PureDiscreteSpectra threeConjugacy.koopman :=
  threeConjugacy.pureDiscreteSpectra

theorem three_profile_is_translation (t : Multiplicative ℝ) (u : Lp ℂ 2 threeConjugacy.μ) :
    threeConjugacy.koopman.action t u =
      Lp.compMeasurePreserving (threeConjugacy.realFlow.act t.toAdd)
        (threeConjugacy.translation_mp t.toAdd) u :=
  threeConjugacy.koopman_is_translation t u

-- #eval (three.rel,three.scan.digits,three.scan.N,three.scan.wrap)
-- #eval exactFrequency three ⟨1,[1]⟩
-- #eval seedCharacterAngle three ⟨[1/7],[[1],[2]]⟩ ⟨2,[1]⟩
#print axioms three_pureDiscreteSpectra
#print axioms three_profile_is_translation

end Implementation.Substitutions.SourceCoordinates.SingletonExamples
