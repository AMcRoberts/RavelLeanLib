/- Ravel Project, various models
One set of sixteen Galois elements survives every characteristic-zero
coefficient extension. The split trace discrepancy is open and invariant
under conjugation. No density or semisimplicity theorem is imported
from the modularity manuscript. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PacketTests
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateContinuity
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix TraceComparison Betti
noncomputable section
variable {G K : Type} [Group G] [Field K] (ρ : G →* Four K) (H : Subgroup G)

def extend {E : Type} [Field E] (ι : K →+* E) : G →* Four E :=
  ι.mapMatrix.toMonoidHom.comp ρ

theorem gram_preserved {E : Type} [Field E] (ι : K →+* E) (a : Fin 16 → H)
    (full : (gram (fun i => ρ (a i))).det ≠ 0) :
    (gram (fun i => extend ρ ι (a i))).det ≠ 0 := by
  have eq : gram (fun i => extend ρ ι (a i)) =
      (gram (fun i => ρ (a i))).map ι := by
    ext i j
    change ((ρ (a j)).map ι * (ρ (a i)).map ι).trace = ι ((ρ (a j) * ρ (a i)).trace)
    rw [← Matrix.map_mul,AddMonoidHom.map_trace]
  rw [eq]
  change (ι.mapMatrix (gram (fun i => ρ (a i)))).det ≠ 0
  rw [← RingHom.map_det]
  exact fun e => full (ι.injective (e.trans (map_zero ι).symm))

theorem absolute_tests :
    (¬ IsSemisimpleModule (MonoidAlgebra K H) (Space (ρ.comp H.subtype))) ∨
    (∃ L : Intertwiners (ρ.comp H.subtype), ∀ c : K, ∃ x, L x ≠ c • x) ∨
    ∃ a : Fin 16 → H, ∀ {E : Type} [Field E] (ι : K →+* E),
      TestFamily (extend ρ ι) H a := by
  classical
  by_cases sem : IsSemisimpleModule (MonoidAlgebra K H) (Space (ρ.comp H.subtype))
  · by_cases sc : ScalarEnd (ρ.comp H.subtype)
    · have e := select_from_ends (ρ.comp H.subtype) sc
      rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at e
      obtain ⟨a,full⟩ := e
      exact Or.inr (Or.inr ⟨a,fun {_} _ ι => tests_of_gram _ H a (gram_preserved ρ H ι a full)⟩)
    · unfold ScalarEnd at sc
      push Not at sc
      exact Or.inr (Or.inl sc)
  · exact Or.inl sem

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]

def mismatch (σ τ : H →* Two K) :=
  {g : H | (ρ g).trace ≠ (σ g).trace + (τ g).trace}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] in
theorem trace_conjugate {I : Type} [Fintype I] [DecidableEq I] (r : H →* Matrix I I K)
    (g u : H) : (r (u*g*u⁻¹)).trace = (r g).trace := by
  rw [map_mul,trace_mul_comm,← map_mul,inv_mul_cancel_left]

omit [IsTopologicalGroup G] in
theorem open_mismatch (a : Fin 16 → H) (tests : TestFamily ρ H a)
    (c : Continuous ρ) (σ τ : H →* Two K) (s : Continuous σ) (t : Continuous τ) :
    (mismatch ρ H σ τ).Nonempty ∧ IsOpen (mismatch ρ H σ τ) ∧
    ∀ g ∈ mismatch ρ H σ τ, ∀ u : H, u*g*u⁻¹ ∈ mismatch ρ H σ τ := by
  obtain ⟨i,j,h⟩ := tests.1 σ τ
  refine ⟨⟨a i*a j,h⟩,?_,?_⟩
  · exact (isClosed_eq (c.comp continuous_subtype_val).matrix_trace
      (s.matrix_trace.add t.matrix_trace)).isOpen_compl
  · intro g hg u
    change ((ρ.comp H.subtype) (u*g*u⁻¹)).trace ≠
      (σ (u*g*u⁻¹)).trace + (τ (u*g*u⁻¹)).trace
    rw [trace_conjugate,trace_conjugate,trace_conjugate]
    exact hg
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
