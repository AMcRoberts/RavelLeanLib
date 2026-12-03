import Foundations.Substitutions.Geometry.SpectralProfile

/-! Pure discrete spectrum and complete character families pass through a continuous
linear spectral factor. An image character may vanish; it is not reported as an
eigenfunction unless its image is nonzero. No inverse or equality of targets is needed. -/
namespace Foundations.Substitutions.Geometry

open Topology
variable {Time H K : Type*} [Group Time]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure SpectralFactor (P : SpectralProfile Time H) (Q : SpectralProfile Time K) where
  map : H →L[ℂ] K
  dense_range : DenseRange map
  intertwines : ∀ t v, map (P.action t v) = Q.action t (map v)

namespace SpectralFactor
variable {P : SpectralProfile Time H} {Q : SpectralProfile Time K}
  (F : SpectralFactor P Q)

theorem eigenfunction_of_image_ne_zero {v : H} (hv : P.IsEigenfunction v)
    (hne : F.map v ≠ 0) : Q.IsEigenfunction (F.map v) := by
  obtain ⟨_, χ, hχ, hv⟩ := hv
  refine ⟨hne, χ, hχ, fun t => ?_⟩
  rw [← F.intertwines, hv, F.map.map_smul]

theorem image_eigenfunction_or_zero {v : H} (hv : P.IsEigenfunction v) :
    F.map v = 0 ∨ Q.IsEigenfunction (F.map v) := by
  classical
  by_cases h : F.map v = 0
  · exact Or.inl h
  · exact Or.inr (F.eigenfunction_of_image_ne_zero hv h)

include F in
theorem pureDiscrete (hP : PureDiscreteSpectra P) : PureDiscreteSpectra Q := by
  have hd := F.dense_range.dense_image F.map.continuous hP
  apply hd.mono
  rintro _ ⟨v, hv, rfl⟩
  change F.map v ∈ Submodule.span ℂ {w : K | Q.IsEigenfunction w}
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases F.image_eigenfunction_or_zero hv with hz | he
    · rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span he
  | zero => simpa only [map_zero] using (Submodule.zero_mem
      (Submodule.span ℂ {w : K | Q.IsEigenfunction w}))
  | add v w hv hw ihv ihw =>
    simpa only [map_add] using Submodule.add_mem _ ihv ihw
  | smul c v hv ih =>
    simpa only [map_smul] using Submodule.smul_mem _ c ih

/-- The transported family remains complete, with its zero members harmless in the span. -/
theorem completeFamily {I : Type*} (e : I → H)
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range (fun i => F.map (e i)))).topologicalClosure = ⊤ := by
  have h := F.dense_range.topologicalClosure_map_submodule he
  rw [Submodule.map_span] at h
  change (Submodule.span ℂ (F.map '' Set.range e)).topologicalClosure = ⊤ at h
  have hs : F.map '' Set.range e = Set.range (fun i => F.map (e i)) := by
    ext v
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, ⟨i, rfl⟩, rfl⟩
  simpa only [hs] using h

end SpectralFactor
end Foundations.Substitutions.Geometry
