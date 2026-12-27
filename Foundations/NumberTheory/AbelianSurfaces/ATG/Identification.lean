import Foundations.Substitutions.SpectralBridge.SpectralIdentification
import Foundations.NumberTheory.AbelianSurfaces.ATG.Coherent

namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (K : Subgroup FiniteG) {p : ℕ} (bad : Finset (Surface.Place ℚ))
    [∀ g, Fintype (Sheets K g)]

/-- A single set of operators identifies the joint lines of the entire
family before the eigenvalues, ordering or evaluation point are chosen.
The marked readings then determine every scalar on each surviving line. -/
theorem identify_marked (W : Submodule ℂ (sections K)) [FiniteDimensional ℂ W] :
    ∃ s : Finset (Label p bad),
    ∀ (c : Label p bad → ℂ) (o : Ordering p bad) (z : FrameOrbit ℚ) (f : sections K),
      f ∈ W → MarkedLaws K c o z f →
      ((∀ i ∈ s, sectionHecke K (heckeElement ℚ p bad i) f ∈ ℂ ∙ f) ↔
        ∀ i, sectionHecke K (heckeElement ℚ p bad i) f = c i • f) := by
  obtain ⟨s,test⟩ := Ravel.History.identify_lines W
    (fun i => sectionHecke K (heckeElement ℚ p bad i))
  refine ⟨s,fun c o z f hf mark => ⟨fun pass i => ?_,fun eig i _ =>
    Submodule.mem_span_singleton.mpr ⟨c i,(eig i).symm⟩⟩⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((test f hf).mp pass i)
  have e := mark.2.2.2.2.1 i 1
  rw [pow_one,pow_one,← ha] at e
  change a * f.val z 1 = c i at e
  rw [mark.1,mul_one] at e
  exact ha.symm.trans (congrArg (fun b : ℂ => b • f) e)

variable (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] [Fact p.Prime] (d : Surface.FirstLevel A p)

/-- The columns can vary within W on each finite set of places.
The surviving section works on all translates and at every precision. -/
theorem surface_pigeonhole (W : Submodule ℂ (sections K)) [FiniteDimensional ℂ W]
    (analytic : W ≤ analyticSections K)
    (pass : ∀ s : Finset (Label p bad), ∃ f ∈ W, f ≠ 0 ∧
      ∀ i ∈ s, sectionHecke K (heckeElement ℚ p bad i) f = eigenvalues A d bad i • f) :
    ∃ f : analyticSections K, f.val ∈ W ∧ adelic K f.val ≠ 0 ∧
      (∀ i, sectionHecke K (heckeElement ℚ p bad i) f.val = eigenvalues A d bad i • f.val) ∧
      (∃ J, realizes K f.val J) ∧
      ∀ z b, f.val.val z b ≠ 0 → value K bad f.val z b = eigenvalues A d bad := by
  obtain ⟨s,hs⟩ := Ravel.History.joint_cut W
    (fun i => sectionHecke K (heckeElement ℚ p bad i)) (eigenvalues A d bad)
  obtain ⟨f,hf,nz,e⟩ := pass s
  have eig := (hs f hf).mp e
  exact ⟨⟨f,analytic hf⟩,hf,fun zero => nz (adelic_injective K (zero.trans (map_zero _).symm)),
    eig,section_constituent K f nz,value_at K A d bad f eig⟩
end
end Foundations.NumberTheory.AbelianSurfaces.ATG
#print axioms Foundations.NumberTheory.AbelianSurfaces.ATG.identify_marked
#print axioms Foundations.NumberTheory.AbelianSurfaces.ATG.surface_pigeonhole
