/- Ravel Project, various models
An algebraic separation test for the actual unipotent integrals on
the central quotient. The matrices act on the constant terms before
selecting a simultaneous eigenvector. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspOccurrence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti Matrix
noncomputable section
variable {F S I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [∀ p, MeasurableSpace (Orbit F p)] [∀ p, BorelSpace (Orbit F p)]
    [∀ p, CompactSpace (Orbit F p)] (ν : ∀ p, Measure (Orbit F p))
    [∀ p, IsProbabilityMeasure (ν p)]

def translates (r : ℕ) (a : Fin r → Global F) (f : Ambient F → ℂ) (x : Ambient F) :=
  ∑ j, f ((a j)⁻¹ • x)

def periods (p : Parabolic) (b : I → Global F) (f : Ambient F → ℂ) (i : I) :=
  constantTerm ν f p (b i)

omit [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    [∀ p, IsProbabilityMeasure (ν p)] [Fintype I] [DecidableEq I] in
theorem periods_eigen (p : Parabolic) (b : I → Global F) (f : Ambient F → ℂ)
    (r : ℕ) (a : Fin r → Global F) (c : ℂ)
    (eq : ∀ x, ∑ i, f ((a i)⁻¹ • x) = c * f x) :
    periods ν p b (translates r a f) = c • periods ν p b f := by
  funext i
  simp only [periods,constantTerm,translates,eq,integral_const_mul,Pi.smul_apply,smul_eq_mul]

omit [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    [∀ p, IsProbabilityMeasure (ν p)] in
theorem period_separation (p : Parabolic) (b : I → Global F) (f : Ambient F → ℂ)
    (d : S → ℕ) (a : ∀ s, Fin (d s) → Global F) (c : S → ℂ)
    (M : S → Matrix I I ℂ)
    (inter : ∀ s, periods ν p b (translates _ (a s) f) = M s *ᵥ periods ν p b f)
    (gap : ∃ s, (M s - c s • (1 : Matrix I I ℂ)).det ≠ 0)
    (eig : ∀ s x, ∑ i, f ((a s i)⁻¹ • x) = c s * f x) :
    periods ν p b f = 0 := by
  obtain ⟨s,hs⟩ := gap
  have u := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  apply Matrix.mulVec_injective_of_isUnit u
  rw [sub_mulVec,smul_mulVec,one_mulVec,← inter s,periods_eigen ν p b f _ _ _ (eig s),
    sub_self,mulVec_zero]

omit [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    [∀ p, IsProbabilityMeasure (ν p)] in
theorem all_periods (f : Ambient F → ℂ)
    (d : S → ℕ) (a : ∀ s, Fin (d s) → Global F) (c : S → ℂ)
    (b : Parabolic → Global F → I → Global F)
    (M : Parabolic → Global F → S → Matrix I I ℂ)
    (cover : ∀ p g, ∃ i, b p g i = g)
    (inter : ∀ p g s, periods ν p (b p g) (translates _ (a s) f) =
      M p g s *ᵥ periods ν p (b p g) f)
    (gap : ∀ p g, ∃ s, (M p g s - c s • (1 : Matrix I I ℂ)).det ≠ 0)
    (eig : ∀ s x, ∑ i, f ((a s i)⁻¹ • x) = c s * f x) :
    ∀ p g, constantTerm ν f p g = 0 := by
  intro p g
  obtain ⟨i,hi⟩ := cover p g
  have z := congrFun (period_separation ν p (b p g) f d a c (M p g) (inter p g)
    (gap p g) eig) i
  change constantTerm ν f p (b p g i) = 0 at z
  rwa [hi] at z
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
