import research.WilsonFreshPlace
import research.WilsonIncoming

/-! Uniform test of the proposed square identity. The prime is selected
before the observer, the population and the incoming slot. The time and
the level used for both applications are identical. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open SheetSelection PisotSpec.AdelicSadic Filter
universe v

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {F : Family 4} (O : Observer F) (s : F.ι)
    (ν : History.Law) (i : ℕ) (births : Finset ℕ)

/-- Given any depth bound and any prime bound, a single later pair
of scheduled tests detects the discrepancy at every incoming slot.
The carrier of the full population is the one in AtHorizon. Only the
two-section carrier in Incoming is proved to empty. -/
theorem arbitrarily_late (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (N bound : ℕ) :
    let S := schedule (frames seed) bad
    ∃ j l : ℕ, bound < j ∧ j < l ∧ bound < prime (S j).place ∧
      (S j).slot = 1 ∧ ChangesClass (S j).place ∧ (S l).op = (S j).op ∧
      ∀ {G : Family 4} (P : Observer G) (axis : G.ι)
        (law : History.Law) (row : ℕ) (bs : Finset ℕ) (start : P.seed ∈ P.domain),
        ∀ᶠ K in atTop, ∀ m > l, ∀ n ≤ N,
          let r := horizon law row bs m
          let Q := through P r
          let last := receive Q r (through_available P start r r le_rfl)
          let finish := event Q axis K last
          word Q = word P ∧ AtHorizon.{v} Q axis K finish law row bs n m seed bad ∧
          Incoming.{v} S n Q axis K finish law row bs m j := by
  intro S
  obtain ⟨j,l,bj,jl,large,slot,flip,fresh,same⟩ := fresh_repeat seed bad N bound
  refine ⟨j,l,bj,jl,large,slot,flip,same,?_⟩
  intro G P axis law row bs start
  obtain ⟨constant,_,windows⟩ := observer_history.{v} P axis law row bs seed bad start
  refine windows.mono ?_
  intro K all m after n le r Q last finish
  have outside : Fresh S n (S j).place.val :=
    fun a lt => fresh a (lt.trans_le le)
  exact ⟨constant r,all m n,incoming_at_horizon.{v} n Q axis K finish law row bs seed bad
    j l m jl after ⟨slot,flip⟩ outside same (all m n)⟩

/-- No nonzero solution in an individual incoming/companion span.
This statement refers to the true simultaneous section equations. -/
theorem no_joint_pair {bad : Finset (Surface.Place ℚ)} (seed : Chart A)
    (t : ℕ → GroupAt) (n j : ℕ) (f : MultiPrime.Lift t n) (u : Component)
    (h : FailedReturn.{0} (schedule (frames seed) bad) t n j f u) :
    let T := op (schedule (frames seed) bad) t n j
    ∀ g ∈ space (pair T f), refinedMatch A bad t n g → g = 0 := by
  intro T g mem hit
  have eigen := (refined_eq seed bad t n g).mpr hit j
  exact h.2.2.1 g mem _ (Subtype.ext eigen)

def Vanishes {V I Z : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (B : I → V) (R : Z → V →ₗ[ℂ] ℂ) (C : Modes.Count B R) : Prop :=
    unitMultiplicity C = 0 ∧ exactTransfer C 0 ∧
    (∀ K : ℕ, ∀ x : space B, (C.P^(K+1)) x = 0) ∧
    Module.finrank ℂ (LinearMap.range (Modes.tests B R C.plan)) = Module.finrank ℂ (space B)

private theorem zero_transfer {V I Z : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (B : I → V) (R : Z → V →ₗ[ℂ] ℂ) (C : Modes.Count B R)
    (zero : Modes.multiplicity B R = 0) : Vanishes B R C := by
  have balance := C.balance
  rw [zero,zero_add] at balance
  have gap := Modes.exact_gap B R C
  have transfer := exactTransfer_count C
  rw [zero] at transfer
  refine ⟨C.root.trans zero,transfer,?_,balance⟩
  intro K x
  rw [(gap K x).1]
  by_contra live
  have hit : 0 < Modes.multiplicity B R := by
    apply (Modes.positive B R).mpr
    refine ⟨(C.P x).val,(C.P x).property,fun h => live (Subtype.ext h),(C.fixed_iff _).mp ?_⟩
    have stable := (gap 1 x).1
    rw [pow_succ,pow_one,Module.End.mul_apply] at stable
    exact stable
  exact hit.ne zero.symm

def Extinct {V I Z : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (B : I → V) (R : Z → V →ₗ[ℂ] ℂ) : Prop :=
  Nonempty (Modes.Count B R) ∧ ∀ C : Modes.Count B R, Vanishes B R C

theorem pair_exact_gap {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (t : ℕ → GroupAt) (n j : ℕ) (f : MultiPrime.Lift t n) (u : Component)
    (h : FailedReturn.{v} D t n j f u) (a : Thread (cut D t)) :
    Extinct (pair (op D t n j) f) (actionRow D t n a) :=
  ⟨Modes.exact_counts _ _,fun C => zero_transfer _ _ C (h.2.2.2.2.2.2.2 a)⟩

#print axioms pair_exact_gap
#print axioms arbitrarily_late
#print axioms no_joint_pair
#print axioms observer_return
#print axioms test_pair
#print axioms incoming_difference
#print axioms double_action
#print axioms no_square_on_word
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
