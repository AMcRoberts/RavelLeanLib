import Mathlib

namespace Foundations.Substitutions.Geometry

/-- A unitary representation of the dynamics on its Hilbert space. -/
structure SpectralProfile (Time H : Type*) [Group Time]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  action : Time → H →ₗ[ℂ] H
  action_one : action 1 = LinearMap.id
  action_mul : ∀ t u, action (t * u) = (action t).comp (action u)
  norm_preserving : ∀ t v, ‖action t v‖ = ‖v‖

def SpectralProfile.IsEigenfunction
    {Time H : Type*} [Group Time]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (profile : SpectralProfile Time H) (v : H) : Prop :=
  v ≠ 0 ∧ ∃ character : Time →* ℂ,
    (∀ t, ‖character t‖ = 1) ∧
      ∀ t, profile.action t v = character t • v

/-- Pure discrete spectrum means that the eigenfunctions span a dense
subspace of the Hilbert space of the dynamics. -/
def PureDiscreteSpectra
    {Time H : Type*} [Group Time]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (profile : SpectralProfile Time H) : Prop :=
  Dense ((Submodule.span ℂ {v : H | profile.IsEigenfunction v}) : Set H)

end Foundations.Substitutions.Geometry
