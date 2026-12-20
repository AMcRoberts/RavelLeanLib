/- Ravel Project, various models
From actual dual Tate matrices to the correction in
prop:scalar-two-solvable-descent. All coefficient powers use the
image of the two compared actions on the same subgroup. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceIntegral
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpinTransfer
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {d : ℕ} [NeZero d]

def rationalize (A : G →* ZMat d p) : G →* Matrix (Fin d) (Fin d) ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A

def covers (A B : G →* ZMat d p) : Prop :=
  ∀ n (x : Image A B n), ∃ (g : G) (k : ℕ) (u : Image A B n),
    x = u * ((paired A B n).rangeRestrict g)^k * u⁻¹ ∧
    (reduced A n g).charpoly = (reduced B n g).charpoly

theorem rational_trace (A B : G →* ZMat d p) (h : covers A B) (g : G) :
    (rationalize A g).trace = (rationalize B g).trace := by
  have t := congrArg (algebraMap ℤ_[p] ℚ_[p]) (trace_match A B h g)
  rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace] at t
  exact t

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis (Fin 4) ℤ_[p] (Integral A p))

abbrev integralSystem := integralDual b (action A)
abbrev rationalSystem := matrixAction b (action A)

theorem same_system : rationalize (integralSystem A b) = rationalSystem A b :=
  MonoidHom.ext fun g => scalar_extension b (action A) g

abbrev FourUnits (p : ℕ) [Fact p.Prime] := (Matrix (Fin 4) (Fin 4) ℚ_[p])ˣ

theorem descend (σ : Galois →* ZMat 4 p) (H : Subgroup Galois) [H.Normal]
    (a : Fin 16 → H)
    (full : (TraceComparison.gram (fun i => rationalSystem A b (a i))).det ≠ 0)
    (h : covers ((integralSystem A b).comp H.subtype) (σ.comp H.subtype))
    (S T : FourUnits p) (leftMult rightMult : Galois → ℚ_[p]) (same : ∀ x ∈ H, leftMult x = rightMult x)
    (left : ∀ g, (rationalSystem A b g)ᵀ * S.val * rationalSystem A b g = leftMult g • S.val)
    (right : ∀ g, (rationalize σ g)ᵀ * T.val * rationalize σ g = rightMult g • T.val) :
    ∃ (P : FourUnits p) (θ : Galois →* ℚ_[p]),
      (∀ g ∈ H, θ g = 1) ∧ (∀ g, rightMult g = θ g^2 * leftMult g) ∧
      (∀ g, (θ g)⁻¹ • Spin.based (rationalize σ) P g = rationalSystem A b g) := by
  refine Spin.descend_character (rationalSystem A b) (rationalize σ) 0 H a
    (by simp) full ?_ S T leftMult rightMult same left right
  intro x
  rw [← same_system]
  exact rational_trace _ _ h x

theorem exclude_split (σ : Galois →* ZMat 4 p) (H : Subgroup Galois)
    (a : Fin 16 → H)
    (full : (TraceComparison.gram (fun i => rationalSystem A b (a i))).det ≠ 0)
    (h : covers ((integralSystem A b).comp H.subtype) (σ.comp H.subtype))
    (P : Matrix (Fin 4) (Fin 4) ℚ_[p]) (idem : P*P = P)
    (comm : ∀ x : H, rationalize σ x * P = P * rationalize σ x) :
    P = 0 ∨ P = 1 := by
  by_contra! bad
  obtain ⟨i,j,diff⟩ := Spin.no_split ((rationalSystem A b).comp H.subtype)
    ((rationalize σ).comp H.subtype) a (by simp) full P idem bad.1 bad.2 comm
  apply diff
  rw [← same_system]
  exact rational_trace _ _ h (a i * a j)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
