/- Ravel Project, various models
A finite criterion for descent up to a character on the normal closure.
Neither a cover at every precision nor compatible polarizations are used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.JointWords
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable (F : Type) [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

theorem word_descent (ρ σ : Galois →* ZMat 4 p) :
    ∃ (n : ℕ) (w : Fin n → core F),
      (∀ i, (rationalize ρ (w i)).trace = (rationalize σ (w i)).trace) ↔
      (∀ g : core F, (rationalize ρ g).trace = (rationalize σ g).trace) := by
  obtain ⟨n,w,h⟩ := ArithmeticDiagram.finite_trace_tests (ρ.comp (core F).subtype)
    (σ.comp (core F).subtype)
  refine ⟨n,w,?_⟩
  have e := h (algebraMap ℤ_[p] ℚ_[p])
  simp only [AddMonoidHom.map_trace] at e
  exact e

theorem finite_twist (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis (Fin 4) ℤ_[p] (Integral A p))
    (σ : Galois →* ZMat 4 p)
    (a : Fin 16 → core F)
    (full : (TraceComparison.gram (fun i => rationalSystem A b (a i))).det ≠ 0) :
    ∃ (n : ℕ) (w : Fin n → core F),
      (∀ i, (rationalSystem A b (w i)).trace = (rationalize σ (w i)).trace) ↔
      ∃ (P : FourUnits p) (ξ : (Galois ⧸ core F) →* ℚ_[p]ˣ),
        (∀ g : Galois, (ξ (QuotientGroup.mk g)).val ^ (core F).index = 1) ∧
        (∀ g : Galois, ((ξ (QuotientGroup.mk g)).val)⁻¹ • Spin.based (rationalize σ) P g =
          rationalSystem A b g) ∧
        ∀ g : Galois, ((ξ (QuotientGroup.mk g)).val⁻¹ • rationalize σ g).charpoly =
          (rationalSystem A b g).charpoly := by
  obtain ⟨n,w,hw⟩ := word_descent F (integralSystem A b) σ
  rw [same_system] at hw
  refine ⟨n,w,hw.trans ⟨?_,?_⟩⟩
  · intro tr
    obtain ⟨P,same⟩ := Spin.restrict_frame (rationalSystem A b) (rationalize σ)
      (core F) a (by simp) full tr
    have law := Spin.ratio_eq (rationalSystem A b) (Spin.based (rationalize σ) P)
      0 (core F) same a (by simp) full
    let χ := Spin.correction _ _ _ law
    have triv : ∀ g ∈ core F, χ g = 1 :=
      fun g hg => Spin.correction_trivial _ _ _ law g (same g hg)
    have eq := Spin.corrected _ _ _ law
    refine ⟨P,finiteCharacter F χ triv,finite_order F χ triv,eq,?_⟩
    intro g
    rw [← eq g]
    change ((χ g)⁻¹ • rationalize σ g).charpoly = ((χ g)⁻¹ •
      ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) ℚ_[p]) * rationalize σ g * P.val)).charpoly
    rw [← smul_mul_assoc,← mul_smul_comm,Matrix.coe_units_inv]
    exact (Matrix.charpoly_units_conj' P _).symm
  · rintro ⟨P,ξ,_,eq,_⟩ g
    have e := eq g
    rw [(QuotientGroup.eq_one_iff _).mpr g.property,map_one,Units.val_one,inv_one,one_smul] at e
    rw [← e]
    exact Matrix.trace_units_conj' _ _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
