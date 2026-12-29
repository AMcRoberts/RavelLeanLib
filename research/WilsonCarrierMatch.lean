import research.WilsonPopulationSurvival

/-! Matching on arbitrary finite families of sections at a common level. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic Filter
universe v
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (seed : Chart A) (bad : Finset (Surface.Place ℚ))
local notation "S" => schedule (frames seed) bad
section Assembly
variable (t : ℕ → GroupAt) (N : ℕ) {I : Type} [Fintype I] (B : I → MultiPrime.Lift t N)

def Matched (f : MultiPrime.Lift t N) : Prop :=
  f ∈ space B ∧ adelic (level t N) f.val ≠ 0 ∧
    refinedMatch A bad t N f ∧ jointScalars A bad ∧
    (∃ J, realizes (level t N) f.val J ∧ constituentReadings A bad t N J) ∧
    ∀ j, detects bad (S j) →
      ∃! x, Incoming S t N B j x ∧ assemble S t N j x = f ∧
        Op t N (S j) (Op t N (S j) x) = (S j).target^2 • x ∧
        ∃ w : I → ℂ, ∑ a, w a • B a = x

theorem matched_of_joint (parts : ∀ j, detects bad (S j) → Grouped S t N B j)
    {f : MultiPrime.Lift t N} (hf : f ∈ space B) (nz : f ≠ 0) (hit : joint S t N f) :
    Matched seed bad t N B f := by
  have ne : f.val ≠ 0 := fun zero => nz (Subtype.ext zero)
  have live : adelic (level t N) f.val ≠ 0 :=
    fun zero => ne (adelic_injective _ (zero.trans (map_zero _).symm))
  have actual := (refined_eq seed bad t N f).mp hit
  obtain ⟨J,hJ⟩ := section_constituent (level t N) f.val ne
  refine ⟨hf,live,actual,joint_scalars bad t N f live actual,
    ⟨J,hJ,on_generator bad t N f actual J hJ⟩,?_⟩
  intro j h
  obtain ⟨x,⟨hx,same⟩,unique⟩ := recover_incoming S t N B j h (parts j h) hf nz hit
  obtain ⟨_,_,_,_,sq⟩ := reconstruct S t N B j h hx
  exact ⟨x,⟨hx,same,sq,(Submodule.mem_span_range_iff_exists_fun ℂ).mp hx.1⟩,
    fun _ hy => unique _ ⟨hy.1,hy.2.1⟩⟩

theorem from_decisive_cut (parts : ∀ j, detects bad (S j) → Grouped S t N B j) :
    ∃ M, ∀ m ≥ M, ∀ z : Carrier.Level t N B S m,
      ∃ f, Matched seed bad t N B f ∧
        ∀ j : Fin m, Carrier.eigen t N (S j.val) f (z.val j).val := by
  obtain ⟨M,exactAt⟩ := Carrier.decisive_cut t N B S
  refine ⟨M,?_⟩
  intro m hm z
  obtain ⟨f,hf,nz,eq⟩ := z.property.1
  have hit := exactAt m hm z f hf eq
  exact ⟨f,matched_of_joint seed bad t N B parts hf nz hit,eq⟩

end Assembly
#print axioms matched_of_joint
#print axioms from_decisive_cut
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
