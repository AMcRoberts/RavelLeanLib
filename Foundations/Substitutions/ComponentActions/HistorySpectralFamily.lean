import Foundations.Substitutions.ComponentActions.HistoryCharacters
import Foundations.Substitutions.Geometry.SpectralFactorPullback

/-! A complete source character family yields a complete nonzero physical
eigenfunction family through the actual spectral factor. Invisible source
characters may have zero image; they are excluded from the emitted family.
No multiplicity-one or invertibility assumption is made. Physical factor
coverage remains an input to be proved by the realization producer. -/
namespace Foundations.Substitutions.ComponentActions.HistorySpectralFamily
open Foundations.Substitutions.Geometry

variable {Time H K Index : Type*} [Group Time]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : SpectralProfile Time H} {Q : SpectralProfile Time K}

def SurvivingIndex (F : SpectralFactor P Q) (e : Index → H) :=
  {i : Index // F.map (e i) ≠ 0}

def survivingFamily (F : SpectralFactor P Q) (e : Index → H) : SurvivingIndex F e → K :=
  fun i => F.map (e i.val)

theorem survivingFamily_eigenfunction (F : SpectralFactor P Q) (e : Index → H)
    (eigen : ∀ i, P.IsEigenfunction (e i)) (i : SurvivingIndex F e) :
    Q.IsEigenfunction (survivingFamily F e i) :=
  F.eigenfunction_of_image_ne_zero (eigen i.val) i.property

/-- Filtering zero images loses no vector from the closed physical span. -/
theorem survivingFamily_span (F : SpectralFactor P Q) (e : Index → H) :
    Submodule.span ℂ (Set.range (survivingFamily F e)) =
      Submodule.span ℂ (Set.range (fun i => F.map (e i))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_mono
    rintro v ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    change F.map (e i) ∈ Submodule.span ℂ (Set.range (survivingFamily F e))
    by_cases zero : F.map (e i) = 0
    · rw [zero]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i,zero⟩,rfl⟩

/-- The emitted, nonzero family remains complete. This is stronger than
merely producing some physical eigenfunctions or proving zero entropy. -/
theorem survivingFamily_complete (F : SpectralFactor P Q) (e : Index → H)
    (complete : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range (survivingFamily F e))).topologicalClosure = ⊤ := by
  rw [survivingFamily_span]
  exact F.completeFamily e complete

/-- A character that already agrees on the physical history fibres has an
explicit physical evaluation. Its transported vector is that evaluation,
rather than an unspecified Hilbert-space image. -/
theorem transported_vector_eq_descended_evaluation
    (pullback : K →ₗᵢ[ℂ] H)
    (equivariant : ∀ t v, pullback (Q.action t v) = P.action t (pullback v))
    (source : H) (physical : K) (history_agreement : pullback physical = source) :
    (SpectralFactor.ofIsometricPullback P Q pullback equivariant).map source = physical := by
  rw [← history_agreement]
  have h := congrArg (fun A : K →L[ℂ] K => A physical) pullback.adjoint_comp_self
  simpa only [SpectralFactor.ofIsometricPullback, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap] using h

theorem descended_evaluation_is_eigenfunction
    (pullback : K →ₗᵢ[ℂ] H)
    (equivariant : ∀ t v, pullback (Q.action t v) = P.action t (pullback v))
    (source : H) (physical : K) (eigen : P.IsEigenfunction source)
    (history_agreement : pullback physical = source) : Q.IsEigenfunction physical := by
  have nonzero : physical ≠ 0 := by
    intro zero
    apply eigen.1
    rw [← history_agreement, zero]
    exact map_zero _
  let F := SpectralFactor.ofIsometricPullback P Q pullback equivariant
  have evaluation : F.map source = physical :=
    transported_vector_eq_descended_evaluation pullback equivariant source physical history_agreement
  have image_nonzero : F.map source ≠ 0 := by rw [evaluation]; exact nonzero
  have h := F.eigenfunction_of_image_ne_zero eigen image_nonzero
  simpa only [evaluation] using h

/-- For a one-dimensional source eigenline (as in an ergodic rotation), a
surviving character is exactly reproduced by physical pullback. Thus its
physical evaluation is determined by the original source character, not a
new arbitrary eigenvector. The eigenline condition concerns the source model;
it does not assume a physical spectral conclusion. -/
theorem surviving_character_pullback
    (pullback : K →ₗᵢ[ℂ] H)
    (equivariant : ∀ t v, pullback (Q.action t v) = P.action t (pullback v))
    (source : H) (frequency : Time →* ℂ)
    (eigen : ∀ t, P.action t source = frequency t • source)
    (source_eigenline : ∀ v : H,
      (∀ t, P.action t v = frequency t • v) → ∃ c : ℂ, v = c • source)
    (nonzero : (SpectralFactor.ofIsometricPullback P Q pullback equivariant).map source ≠ 0) :
    pullback ((SpectralFactor.ofIsometricPullback P Q pullback equivariant).map source) = source := by
  let F := SpectralFactor.ofIsometricPullback P Q pullback equivariant
  let v := pullback (F.map source)
  have v_eigen : ∀ t, P.action t v = frequency t • v := by
    intro t
    change P.action t (pullback (F.map source)) = _
    rw [← equivariant, ← F.intertwines, eigen, F.map.map_smul, pullback.map_smul]
  obtain ⟨c,scalar⟩ := source_eigenline v v_eigen
  have reproduced : F.map v = F.map source :=
    transported_vector_eq_descended_evaluation pullback equivariant v (F.map source) rfl
  have scalar_image : c • F.map source = F.map source := by
    rw [← F.map.map_smul, ← scalar]
    exact reproduced
  have difference : (c-1) • F.map source = 0 := by
    rw [sub_smul, one_smul, scalar_image, sub_self]
  have one : c = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp difference).resolve_right nonzero)
  rw [one, one_smul] at scalar
  exact scalar

#print axioms survivingFamily_eigenfunction
#print axioms survivingFamily_complete
#print axioms transported_vector_eq_descended_evaluation
#print axioms descended_evaluation_is_eigenfunction
#print axioms surviving_character_pullback
end Foundations.Substitutions.ComponentActions.HistorySpectralFamily
