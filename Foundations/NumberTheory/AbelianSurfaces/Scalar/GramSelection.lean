/- Ravel Project, various models
The central Gram choice and the single shrink in dmt:identify.
References in docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix Module Topology
noncomputable section

variable {K n I : Type} [Field K] [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I]

theorem gram_nonzero (A : I → Matrix n n K)
    (span : Submodule.span K (Set.range A) = ⊤)
    (independent : LinearIndependent K A) : (gram A).det ≠ 0 := by
  intro zero
  obtain ⟨x,nz,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  rw [← recover] at h
  have v : synth A x = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro M
    obtain ⟨y,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (show M ∈ Submodule.span K (Set.range A) by rw [span]; trivial)
    rw [zero_mul,trace_zero,Finset.mul_sum,trace_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (synth A x * A j).trace = 0 := congrFun h j
    rw [mul_smul_comm,trace_smul,hj,smul_zero]
  exact nz (funext ((Fintype.linearIndependent_iff.mp independent) x v))

theorem select_words {G : Type} (ρ : G → Matrix n n K)
    (span : Submodule.span K (Set.range ρ) = ⊤) :
    ∃ a : Fin (Fintype.card n * Fintype.card n) → G, (gram (ρ ∘ a)).det ≠ 0 := by
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range ρ)
  rw [span,finrank_top,Module.finrank_matrix,Module.finrank_self,mul_one] at h
  obtain ⟨A,mem,full,indep⟩ := h
  choose a ha using mem
  refine ⟨a,?_⟩
  rw [show ρ ∘ a = A from funext ha]
  exact gram_nonzero _ full indep

section
variable [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]

/-- Keep the central test words fixed throughout a single neighborhood. -/
theorem select_nearby {G X : Type} [TopologicalSpace X] (o : X)
    (ρ : X → G → Matrix n n K)
    (span : Submodule.span K (Set.range (ρ o)) = ⊤)
    (cont : ∀ g, Continuous (fun y => ρ y g)) :
    ∃ a : Fin (Fintype.card n * Fintype.card n) → G,
      ∀ᶠ y in 𝓝 o, (gram (ρ y ∘ a)).det ≠ 0 := by
  obtain ⟨a,openPt⟩ := select_words (ρ o) span
  have continuity : Continuous (fun y => (gram (ρ y ∘ a)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun y => (ρ y (a j) * ρ y (a i)).trace)
    simp only [trace,diag_apply]
    fun_prop
  exact ⟨a,continuity.continuousAt.eventually_ne openPt⟩
end
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
