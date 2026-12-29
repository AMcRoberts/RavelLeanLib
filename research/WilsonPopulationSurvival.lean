import research.WilsonPopulationModes

/-! Apply the sector equations to the full observer population. All
coefficients refer to one observer, depth, horizon and residue schedule. -/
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
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)

section Observer
variable {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
    (ν : History.Law) (i : ℕ) (bs : Finset ℕ) (n m : ℕ)
theorem grouped (j : ℕ) (hit : detects bad (D j)) :
    Grouped D (shiftSeq D ν i bs n) (n+m) (sectionsAt D O s k y ν i bs n m) j := by
  intro z
  let p := pathAt D (towerSeq D ν i bs) n (routeAt D ν i bs n) m z.val
  exact sector_cases (D j).place (shiftSeq D ν i bs n) (n+m) hit.2.1 p
    (history_class D (bs.sup (width ν i)) n (n+m) p)
end Observer

variable (t : ℕ → GroupAt) (N : ℕ) {I : Type} [Fintype I] (B : I → MultiPrime.Lift t N)
    (j : ℕ)
local notation "V₀" => MultiPrime.Lift t N
local notation "T" => Op t N (D j)
local notation "c₀" => Datum.target (D j)

theorem survives_iff (hit : detects bad (D j)) (parts : Grouped D t N B j) :
    (Nonempty (Thread (Carrier.down t N B D)) ↔ ∃ x, Incoming D t N B j x) ∧
    (∀ a : Thread (cut D t),
      0 < Modes.multiplicity B (actionRow D t N a) ↔ ∃ x, Incoming D t N B j x) ∧
    ∃ M : ℕ, ∀ m ≥ M,
      (Nonempty (Carrier.Level t N B D m) ↔ ∃ x, Incoming D t N B j x) ∧
      ∀ z : Carrier.Level t N B D m, ∃! h : Thread (Carrier.down t N B D), h.val m = z := by
  have equiv : Carrier.Realized t N B D ↔ ∃ x, Incoming D t N B j x := by
    constructor
    · rintro ⟨f,hf,live,_,all⟩
      have nz : f ≠ 0 := fun zero => live (by rw [zero,Submodule.coe_zero,map_zero])
      obtain ⟨x,⟨h,_⟩,_⟩ := recover_incoming D t N B j hit parts hf nz all
      exact ⟨x,h⟩
    rintro ⟨x,h⟩
    let f := assemble D t N j x
    obtain ⟨hf,live,all,_,_⟩ := reconstruct D t N B j hit h
    have nz : f.val ≠ 0 := fun zero => live (Subtype.ext zero)
    exact ⟨f,hf,fun zero => nz (adelic_injective _ (zero.trans (map_zero _).symm)),
      section_constituent _ _ nz,all⟩
  obtain ⟨M,control⟩ := Carrier.stabilization t N B D
  refine ⟨?_,fun a => (Carrier.present t N B D a).trans equiv,
    ⟨M,fun m hm => ⟨(control m hm).1.trans equiv,(control m hm).2⟩⟩⟩
  rw [← equiv,← (control M le_rfl).1]
  constructor
  · exact fun ⟨h⟩ => ⟨h.val M⟩
  rintro ⟨z⟩
  obtain ⟨h,_,_⟩ := (control M le_rfl).2 z
  exact ⟨h⟩

/-- The reconstructed section and its incoming part have coefficients
on the original slots, with no independence assumption. -/
theorem decisive_reading (hit : detects bad (D j)) (parts : Grouped D t N B j) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ z : Carrier.Level t N B D m,
      ∃ x : V₀, let f := assemble D t N j x
        Incoming D t N B j x ∧ T (T x) = c₀^2 • x ∧ f ≠ 0 ∧ joint D t N f ∧
        (∃ w : I → ℂ, ∑ r, w r • B r = x) ∧
        (∃ w : I → ℂ, ∑ r, w r • B r = f) ∧
        ∀ i : Fin m, Carrier.eigen t N (D i.val) f (z.val i).val := by
  obtain ⟨M,exactAt⟩ := Carrier.decisive_cut t N B D
  refine ⟨M,?_⟩
  intro m hm z
  obtain ⟨g,hg,nz,eq⟩ := z.property.1
  have all := exactAt m hm z g hg eq
  obtain ⟨x,⟨hx,same⟩,_⟩ := recover_incoming D t N B j hit parts hg nz all
  obtain ⟨inside,live,hitAll,_,back⟩ := reconstruct D t N B j hit hx
  refine ⟨x,hx,back,live,hitAll,(Submodule.mem_span_range_iff_exists_fun ℂ).mp hx.1,
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp inside,?_⟩
  rw [same]
  exact eq

#print axioms grouped
#print axioms survives_iff
#print axioms decisive_reading
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
