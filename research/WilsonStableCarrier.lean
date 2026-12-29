import research.WilsonCarrierMatch

/-! Closure under all arithmetic operators at a fixed common level.
Each finite window retains the entire original index set. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (N : ℕ)
    {I : Type} (B : I → MultiPrime.Lift t N)
local notation "V₀" => MultiPrime.Lift t N
local notation "Words" => List (Datum A bad)

def HeckeStable (U : Submodule ℂ V₀) : Prop :=
  ∀ a : Datum A bad, ∀ f ∈ U, Op t N a f ∈ U

def actWord : Words → V₀ → V₀
  | [], f => f
  | a :: w, f => Op t N a (actWord w f)

def orbitRows (z : I × Words) : V₀ := actWord A bad t N z.2 (B z.1)

def heckeHull : Submodule ℂ V₀ := space (orbitRows A bad t N B)

theorem extend_rows : space B ≤ heckeHull A bad t N B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨(i,[]),rfl⟩)

theorem hull_stable : HeckeStable A bad t N (heckeHull A bad t N B) := by
  intro a
  change heckeHull A bad t N B ≤ (heckeHull A bad t N B).comap (Op t N a)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,w⟩,rfl⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨(i,a::w),rfl⟩)

theorem hull_le {U : Submodule ℂ V₀} (stable : HeckeStable A bad t N U) :
    heckeHull A bad t N B ≤ U ↔ space B ≤ U := by
  refine ⟨fun sub => (extend_rows A bad t N B).trans sub,fun sub => ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,w⟩,rfl⟩
  change actWord A bad t N w (B i) ∈ U
  induction w with
  | nil => exact sub (Submodule.subset_span (Set.mem_range_self i))
  | cons a w ih => exact stable a _ ih

def windowRows (W : Finset Words) (z : I × ↥W) : V₀ := orbitRows A bad t N B (z.1,z.2.val)

theorem window_le (W : Finset Words) :
    space (windowRows A bad t N B W) ≤ heckeHull A bad t N B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact Submodule.subset_span (Set.mem_range_self (z.1,z.2.val))

theorem window_mono {W W' : Finset Words} (le : W ⊆ W') :
    space (windowRows A bad t N B W) ≤ space (windowRows A bad t N B W') := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨(z.1,⟨z.2.val,le z.2.property⟩),rfl⟩)

theorem finite_support (f : V₀) :
    f ∈ heckeHull A bad t N B ↔ ∃ W : Finset Words, f ∈ space (windowRows A bad t N B W) := by
  refine ⟨fun h => ?_,fun ⟨W,mem⟩ => window_le A bad t N B W mem⟩
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i,w⟩,rfl⟩ := hf
    exact ⟨{w},Submodule.subset_span (Set.mem_range.mpr ⟨(i,⟨w,Finset.mem_singleton_self w⟩),rfl⟩)⟩
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨W,hW⟩ := hf
    obtain ⟨Z,hZ⟩ := hg
    exact ⟨W ∪ Z,Submodule.add_mem _
      (window_mono A bad t N B (Finset.subset_union_left (s₁ := W) (s₂ := Z)) hW)
      (window_mono A bad t N B (Finset.subset_union_right (s₁ := W) (s₂ := Z)) hZ)⟩
  | smul c f _ hf =>
    obtain ⟨W,hW⟩ := hf
    exact ⟨W,Submodule.smul_mem _ c hW⟩

#print axioms extend_rows
#print axioms hull_stable
#print axioms hull_le
#print axioms window_le
#print axioms window_mono
#print axioms finite_support
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
