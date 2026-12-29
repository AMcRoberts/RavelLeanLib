import research.WilsonStableCarrier

/-! Complete survival on a finite window in an arbitrary Hecke hull.
One window must carry every precision. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
universe v
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (seed : Chart A) (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (N : ℕ)
    {I : Type} [Fintype I] (B : I → MultiPrime.Lift t N)
local notation "S" => schedule (frames seed) bad
local notation "Words" => List (Datum A bad)
local notation "rows" => windowRows A bad t N B

omit [Fintype I] in
theorem window_grouped (W : Finset Words) (j : ℕ) (hit : detects bad (S j))
    (parts : Grouped S t N B j) : Grouped S t N (rows W) j := by
  rintro ⟨i,w⟩
  let v := (S j).place
  suffices ∀ l : Words, actWord A bad t N l (B i) ∈ sector t N 1 ∨
      actWord A bad t N l (B i) ∈ sector t N (other v) from this w.val
  intro l
  induction l with
  | nil => exact parts i
  | cons a l ih =>
    have cl : RationalClass (component a.op) := generator_class a.place a.slot
    rcases classify v hit.2.1 cl with pos|swap
    · rcases ih with left|right
      · exact Or.inl (erase_sector t N pos (sector_action t N a.op left))
      exact Or.inr (erase_sector t N pos (sector_action t N a.op right))
    rcases ih with left|right
    · exact Or.inr (transverse v t N swap left (Submodule.zero_mem _)).1
    exact Or.inl (transverse v t N swap (Submodule.zero_mem _) right).2

theorem window_spectrum (W : Finset Words) : Spectrum.{v} seed bad t N (rows W) :=
  spectral_lift seed bad t N (rows W)

theorem simultaneous_window :
    (∃ f ∈ heckeHull A bad t N B, f ≠ 0 ∧ refinedMatch A bad t N f) ↔
      ∃ W : Finset Words, ∀ W' : Finset Words, W ⊆ W' →
        Nonempty (Thread (Carrier.down t N (rows W') S)) := by
  constructor
  · rintro ⟨f,hf,nz,all⟩
    obtain ⟨W,hW⟩ := (finite_support A bad t N B f).mp hf
    refine ⟨W,?_⟩
    intro W' le
    have inside := window_mono A bad t N B le hW
    have jointHit := (refined_eq seed bad t N f).mpr all
    exact ⟨⟨Carrier.pack t N (rows W') S f inside nz jointHit,fun _ => rfl⟩⟩
  rintro ⟨W,persistent⟩
  obtain ⟨h⟩ := persistent W (Finset.Subset.refl _)
  obtain ⟨complete,_⟩ := window_spectrum.{0} seed bad t N B W
  have stable := complete.extension 0 (h.val 0)
  obtain ⟨f,hf,nz,hit,_⟩ := (Carrier.exact_image t N (rows W) S 0 (h.val 0)).mp
    (stable.mp ⟨h,rfl⟩)
  exact ⟨f,window_le A bad t N B W hf,nz,(refined_eq seed bad t N f).mp hit⟩

theorem matched_window (W : Finset Words)
    (parts : ∀ j, detects bad (S j) → Grouped S t N B j) :
    Spectrum.{v} seed bad t N (rows W) ∧
    (∀ j, detects bad (S j) →
      (Nonempty (Thread (Carrier.down t N (rows W) S)) ↔ ∃ x, Incoming S t N (rows W) j x)) ∧
    ∃ M, ∀ m ≥ M, ∀ z : Carrier.Level t N (rows W) S m,
      ∃ f, f ∈ heckeHull A bad t N B ∧ Matched seed bad t N (rows W) f ∧
        ∀ j : Fin m, Carrier.eigen t N (S j.val) f (z.val j).val := by
  have groupedRows := fun j h => window_grouped seed bad t N B W j h (parts j h)
  obtain ⟨M,atCut⟩ := from_decisive_cut seed bad t N (rows W) groupedRows
  refine ⟨window_spectrum seed bad t N B W,fun j h =>
    (survives_iff S t N (rows W) j h (groupedRows j h)).1,M,?_⟩
  intro m hm z
  obtain ⟨f,hf,live⟩ := atCut m hm z
  exact ⟨f,window_le A bad t N B W hf.1,hf,live⟩

#print axioms window_grouped
#print axioms window_spectrum
#print axioms simultaneous_window
#print axioms matched_window
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
