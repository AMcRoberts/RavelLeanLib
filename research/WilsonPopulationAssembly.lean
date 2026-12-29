import research.WilsonCarrierMatch
import research.WilsonPopulationSearch

/-! Collective tests along the nested receiver windows. The budget q
counts scalar linear readings. The arithmetic precision indexes the
realized integral labels and is independent of q. -/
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

def Result (r : ℕ) : Prop :=
  let d := Carrier.down t N B S
  CompleteSurvival.{0,v} d ∧
  ((∃! h : Thread d, ∃ f, Matched seed bad t N B f ∧
      ∀ q (j : Fin q), Carrier.eigen t N (S j.val) f (((h.val q).val j).val)) ∨
    ((∃! q, FirstEmpty (Carrier.Level t N B S) q) ∧
      ∀ a : Thread (cut S t), ∀ C : Modes.Count B (actionRow S t N a),
        r ≤ rankOf B (actionRow S t N a) C ∧ r ≤ C.plan.length))

theorem assemble_population (r : ℕ) (cap : Collective.Capacity S t N B r)
    (parts : ∀ j, detects bad (S j) → Grouped S t N B j) :
    Result.{v} seed bad t N B r := by
  obtain ⟨full,outcome⟩ := search.{v} S t N B r cap
  refine ⟨full,?_⟩
  rcases outcome with ⟨h,⟨f,hf,nz,⟨J,hJ⟩,hit,eig⟩,_⟩|dead
  · left
    have ne : f ≠ 0 := fun e => nz (by rw [e,Submodule.coe_zero,map_zero])
    exact ⟨h,⟨f,matched_of_joint seed bad t N B parts hf ne hit,eig⟩,fun _ _ => Subsingleton.elim _ _⟩
  exact Or.inr dead

end Assembly

variable {F : Family 4} (O : Observer F) (s : F.ι) (ν : History.Law) (i : ℕ)
    (bs : Finset ℕ) (n : ℕ) (x : Slots ν i bs)

def CollectiveWindow (K : ℕ) (Y : Event 3) (m q : ℕ) : Prop :=
  let t := shiftSeq S ν i bs n
  let N := n + m
  let B := sectionsAt S O s K Y ν i bs n m
  let r := Fintype.card (Slots ν i bs) * q + 1
  Sampled S n O s K Y ν i bs m q ∧
  Collective.Capacity S t N B r ∧ Result.{v} seed bad t N B r ∧
  ∃ M, ∀ a ≥ M, ∀ z : Carrier.Level t N B S a,
    ∃ f, Matched seed bad t N B f ∧
      ∀ j : Fin a, Carrier.eigen t N (S j.val) f (z.val j).val

include x in
theorem at_window (K : ℕ) (Y : Event 3) (m q : ℕ)
    (ind : IndependentRows S n O s K Y ν i bs m (Fintype.card (Slots ν i bs) * q + 1)) :
    CollectiveWindow.{v} seed bad O s ν i bs n K Y m q := by
  unfold CollectiveWindow
  intro t N B r
  refine ⟨sample S n O s K Y ν i bs m x q ind,?_⟩
  obtain ⟨_,rows,_,linearly⟩ := ind
  have cap := large_span S t N B r (rows x) (linearly x)
  have parts := grouped S O s K Y ν i bs n m
  exact ⟨cap,assemble_population seed bad t N B r cap parts,from_decisive_cut seed bad t N B parts⟩

include x in
theorem observer_population (start : O.seed ∈ O.domain) :
    ∀ᶠ K in atTop, ∀ q : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      let r := horizon ν i bs m
      let P := through O r
      let last := receive P r (through_available O start r r le_rfl)
      let Y := event P s K last
      word P = word O ∧ AtHorizon.{v} P s K Y ν i bs n m seed bad ∧
      CollectiveWindow.{v} seed bad P s ν i bs n K Y m q := by
  obtain ⟨same,_,windows⟩ := observer_history.{v} O s ν i bs seed bad start
  refine windows.mono ?_
  intro K all q
  let size := Fintype.card (Slots ν i bs) * q + 1
  let excluded := bad ∪ ReturnTest.avoid S n
  obtain ⟨w,odd,_⟩ := good_place seed.p.val excluded 2
  have out := not_or.mp (mt Finset.mem_union.mpr w.property.2)
  let v₀ : Surface.Away ℚ seed.p.val bad := ⟨w.val,w.property.1,out.1⟩
  have again (b : ℕ) : ∃ j > b, (S j).op = symbol v₀ false := by
    obtain ⟨j,bj,e⟩ := ReturnTest.repeats seed v₀ b
    refine ⟨j,bj,(congrArg Datum.op e).trans ?_⟩
    rfl
  obtain ⟨M,gen⟩ := power_supply S _ again size
  refine ⟨M,?_⟩
  intro m hm r P last Y
  have seen := all m n
  have ind := rank_at n P s K Y ν i bs seed bad m size v₀ odd
    (ReturnTest.fresh_of_out S n _ out.2) (fun a => gen m hm _ _ _ a.isLt.le) seen
  exact ⟨same r,seen,at_window seed bad P s ν i bs n x K Y m q ind⟩

#print axioms assemble_population
#print axioms observer_population
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
