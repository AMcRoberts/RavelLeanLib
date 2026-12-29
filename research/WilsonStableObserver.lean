import research.WilsonObservedCarrier

/-! Same observer and same arithmetic level at every local time.
One finite word window supports a given section through all refinements. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic Filter BoundaryClock CausalSectors
universe v
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (seed : Chart A) (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (N : ℕ)
    {F : Family 4} (O : Observer F) (s : F.ι) (ν : History.Law) (i : ℕ) (bs : Finset ℕ)
    (B : Slots ν i bs → MultiPrime.Lift t N)
local notation "S" => schedule (frames seed) bad
local notation "Words" => List (Datum A bad)
local notation "birth" => index ν i bs

theorem local_grouped (k : ℕ) (y : Event 3) (m j : ℕ)
    (hit : detects bad (S j)) (parts : Grouped S t N B j) :
    Grouped S t N (localRows S O s k y t N birth B m) j := by
  rintro ⟨x,r⟩
  let w := (localWords S O s k y (birth x) m).get r
  exact window_grouped seed bad t N B {w} j hit parts (x,⟨w,Finset.mem_singleton_self w⟩)

theorem present_rows (k : ℕ) (y : Event 3) (m : ℕ)
    (seen : ∀ x, arrived O s k (birth x) y) :
    let R := localRows S O s k y t N birth B m
    heckeHull A bad t N R = heckeHull A bad t N B ∧
    ∀ W : Finset Words, space (windowRows A bad t N B W) ≤ space (windowRows A bad t N R W) := by
  intro R
  constructor
  · have eq : entries O s k y t N birth B = B := by
      funext x
      exact if_pos (seen x)
    unfold R
    rw [received_hull,eq]
  intro W
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,w⟩,rfl⟩
  obtain ⟨r,hget⟩ := List.mem_iff_get.mp ((words_at S O s k y (birth x) m).1.mpr (seen x))
  have original : R ⟨x,r⟩ = B x := by
    change actWord A bad t N ((localWords S O s k y (birth x) m).get r) (B x) = _
    rw [hget,actWord]
  apply Submodule.subset_span
  refine ⟨(⟨x,r⟩,w),?_⟩
  change actWord A bad t N w.val (R ⟨x,r⟩) = _
  rw [original]
  rfl

def receiverRows (start : O.seed ∈ O.domain) (k m : ℕ) :=
  let r := horizon ν i bs m
  let P := through O r
  let last := receive P r (through_available O start r r le_rfl)
  localRows S P s k (event P s k last) t N birth B m

local notation "Rcv" => receiverRows seed bad t N O s ν i bs B

theorem observer_hull (start : O.seed ∈ O.domain) :
    ∀ᶠ k in atTop, ∀ m : ℕ, let R := Rcv start k m
      heckeHull A bad t N R = heckeHull A bad t N B ∧
      ∀ W : Finset Words, space (windowRows A bad t N B W) ≤ space (windowRows A bad t N R W) := by
  refine (uniform_prefix s).mono ?_
  intro k past m
  let r := horizon ν i bs m
  let P := through O r
  let last := receive P r (through_available O start r r le_rfl)
  apply present_rows seed bad t N P s ν i bs B k (event P s k last) m
  intro x
  have le : birth x ≤ r :=
    (Finset.le_sup (f := birth) (Finset.mem_univ x)).trans (Nat.le_add_right _ _)
  exact arrived_of_heard P s k _ (past P _ r (through_available O start r _ le)
    (through_available O start r r le_rfl) le)

theorem observer_mode (start : O.seed ∈ O.domain) :
    ∀ᶠ k in atTop, ∀ f : MultiPrime.Lift t N,
      (f ∈ heckeHull A bad t N B ∧ f ≠ 0 ∧ refinedMatch A bad t N f) ↔
      ∃ W : Finset Words, ∀ m : ℕ,
        let R := windowRows A bad t N (Rcv start k m) W
        Spectrum.{v} seed bad t N R ∧ f ∈ space R ∧ f ≠ 0 ∧
        ∃! h : Thread (Carrier.down t N R S), ∀ q (j : Fin q),
          Carrier.eigen t N (S j.val) f (((h.val q).val j).val) := by
  refine (observer_hull seed bad t N O s ν i bs B start).mono ?_
  intro k seen f
  constructor
  · rintro ⟨hf,nz,hit⟩
    obtain ⟨W,hw⟩ := (finite_support A bad t N B f).mp hf
    have jointHit := (refined_eq seed bad t N f).mpr hit
    refine ⟨W,?_⟩
    intro m R
    have mem : f ∈ space R := (seen m).2 W hw
    refine ⟨spectral_lift seed bad t N R,mem,nz,
      ⟨Carrier.pack t N R S f mem nz jointHit,fun _ => rfl⟩,?_,fun _ _ => Subsingleton.elim _ _⟩
    intro q j
    exact Subtype.ext (jointHit j.val)
  rintro ⟨W,all⟩
  obtain ⟨_,hf,nz,h,labels,_⟩ := all 0
  have mem := window_le A bad t N (Rcv start k 0) W hf
  rw [(seen 0).1] at mem
  refine ⟨mem,nz,(refined_eq seed bad t N f).mp ?_⟩
  intro j
  let a : Fin (j+1) := ⟨j,Nat.lt_succ_self j⟩
  have eq := labels (j+1) a
  rw [Carrier.exact_value] at eq
  exact congrArg Subtype.val eq

#print axioms local_grouped
#print axioms present_rows
#print axioms observer_hull
#print axioms observer_mode
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
