/- Ravel Project, various models
Local algebra for the two successive packet arguments of the scalar
branch. The same sixteen elements test every two-plus-two candidate and
every character trivial on the chosen subgroup, in every coset. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PacketDensity
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpinRestriction
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix TraceComparison Betti
noncomputable section
variable {G K : Type} [Group G] [Field K]

abbrev Two (K : Type) := Matrix (Fin 2) (Fin 2) K

def blocks (σ τ : G →* Two K) : G →* Four K where
  toFun g := fromBlocks (σ g) 0 0 (τ g)
  map_one' := by simp [fromBlocks_one]
  map_mul' g h := by simp [fromBlocks_multiply]

theorem blocks_trace (σ τ : G →* Two K) (g : G) :
    (blocks σ τ g).trace = (σ g).trace + (τ g).trace := by
  change (fromBlocks (σ g) 0 0 (τ g)).trace = _
  simp [Matrix.trace,Fintype.sum_sum_type]

variable (ρ : G →* Four K) (H : Subgroup G)

def TestFamily (a : Fin 16 → H) : Prop :=
  (∀ σ τ : H →* Two K, ∃ i j,
    (ρ (a i * a j : H)).trace ≠ (σ (a i * a j)).trace + (τ (a i * a j)).trace) ∧
  (∀ g : G, ∃ i, (ρ (g * a i)).trace ≠ 0) ∧
  (∀ (χ : G →* K), (∀ h ∈ H, χ h = 1) → ∀ g, χ g ≠ 1 →
    ∃ i, (ρ (g * a i)).trace ≠ χ (g * a i) * (ρ (g * a i)).trace)

theorem tests_of_gram (a : Fin 16 → H) (full : (gram (fun i => ρ (a i))).det ≠ 0) :
    TestFamily ρ H a := by
  have size : Fintype.card (Fin 16) = Fintype.card Index * Fintype.card Index := by
    simp [Index]
  have live (g : G) : ∃ i, (ρ (g * a i)).trace ≠ 0 := by
    by_contra! h
    have eq : probes (fun i => ρ (a i)) (ρ g) = probes (fun i => ρ (a i)) 0 := by
      funext i
      simp only [probes,zero_mul,trace_zero,← map_mul,h]
    exact ((Group.isUnit g).map ρ).ne_zero (faithful _ size full eq)
  refine ⟨?_,live,?_⟩
  · intro σ τ
    let P : Four K := fromBlocks (1:Two K) 0 0 (0:Two K)
    have idm : P * P = P := by simp [P,fromBlocks_multiply]
    have nz : P ≠ 0 := by
      intro e
      have q := congrArg (fun X : Four K => X (.inl 0) (.inl 0)) e
      simp [P] at q
    have pr : P ≠ 1 := by
      intro e
      have q := congrArg (fun X : Four K => X (.inr 0) (.inr 0)) e
      simp [P] at q
    have comm (g : H) : blocks σ τ g * P = P * blocks σ τ g := by
      change fromBlocks (σ g) 0 0 (τ g) * P = P * fromBlocks (σ g) 0 0 (τ g)
      simp [P,fromBlocks_multiply]
    obtain ⟨i,j,e⟩ := no_split (ρ.comp H.subtype) (blocks σ τ) a size full P idm nz pr comm
    rw [blocks_trace] at e
    exact ⟨i,j,e⟩
  · intro χ trivial g ne
    obtain ⟨i,hi⟩ := live g
    refine ⟨i,fun eq => ne ?_⟩
    rw [map_mul χ,trivial _ (a i).property,mul_one] at eq
    exact mul_right_cancel₀ hi (eq.symm.trans (one_mul _).symm)

theorem packet_alternatives :
    (¬ IsSemisimpleModule (MonoidAlgebra K H) (Space (ρ.comp H.subtype))) ∨
    (∃ L : Intertwiners (ρ.comp H.subtype), ∀ c : K, ∃ x, L x ≠ c • x) ∨
    ∃ a : Fin 16 → H, TestFamily ρ H a := by
  classical
  by_cases sem : IsSemisimpleModule (MonoidAlgebra K H) (Space (ρ.comp H.subtype))
  · by_cases sc : ScalarEnd (ρ.comp H.subtype)
    · have span := dense_of_scalar (ρ.comp H.subtype) sc
      have s : Fintype.card Index * Fintype.card Index = 16 := by simp [Index]
      have e := select_words _ span
      rw [s] at e
      obtain ⟨a,full⟩ := e
      exact Or.inr (Or.inr ⟨a,tests_of_gram ρ H a full⟩)
    · unfold ScalarEnd at sc
      push Not at sc
      exact Or.inr (Or.inl sc)
  · exact Or.inl sem
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
