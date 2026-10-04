import Mathlib
import Foundations.AdelicPowerBasis

/-!
# Exact return/contact skew product

This file defines the finite skew product used to encode first returns together with their
integer holonomy.  A state consists of a return phase, a contact state, and an exact
power-basis defect; edges carry the corresponding left/right prefix data and return
vector.  Branches produce proof-relevant first-return witnesses, while the macro lifts
and ancestry structures express how recurrent components and transport generators behave
under passage to longer return words.

The mathematical role is the finite exact model of the return/contact dynamics appearing
in the Barge--Kwapisz strand picture and in the finite-place extension used by
Minervino--Thuswaldner.  All Archimedean and non-Archimedean coordinates are derived later
from the integer labels stored here.
-/

open Foundations.FiniteAdelicCarrier.Executable

/-! ## States, edges, and first-return witnesses

The finite non-unit return object has three coordinates: a return phase, contact geometry,
and an exact integer defect/transport coordinate.  Transitions are relation-valued, so a
phase/contact state may admit several occurrence edges; each edge records the exact prefix
and return data needed for its affine cocycle.

`ExactFirstReturnCertificate` packages a finite branch whose terminal state is the first
one meeting the selected target.  The first-entry interpretation is the same one used in
Nakaishi's return-channel argument, while the integer defect is the Barge--Kwapisz style
return/holonomy data subsequently realized in Archimedean and finite-place coordinates.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

open Foundations.FiniteAdelicCarrier.Executable

/-- One exact state of the finite return/contact skew product.  `Phase` and
`Contact` are intentionally parameters: the diary experiments determine their
concrete finite presentations, while the arithmetic fibre is already fixed.
The defect is authoritative integral data. -/
structure ExactReturnCarrierState
    (Phase Contact : Type*) (R : ExactPowerBasisRing) where
  phase : Phase
  contact : Contact
  defect : ZVector
  deriving Repr, DecidableEq

namespace ExactReturnCarrierState

/-- Canonical rational view of the exact integer defect. -/
def qDefect {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (s : ExactReturnCarrierState Phase Contact R) : QCoordinateState R.rank :=
  rationalizeZVector R.rank s.defect

/-- Normalize only the arithmetic fibre, leaving the finite base untouched. -/
def normalize {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (s : ExactReturnCarrierState Phase Contact R) :
    ExactReturnCarrierState Phase Contact R where
  phase := s.phase
  contact := s.contact
  defect := znormalize R.rank s.defect

@[simp] theorem normalize_phase {Phase Contact : Type*}
    (R : ExactPowerBasisRing) (s : ExactReturnCarrierState Phase Contact R) :
    (s.normalize R).phase = s.phase := rfl

@[simp] theorem normalize_contact {Phase Contact : Type*}
    (R : ExactPowerBasisRing) (s : ExactReturnCarrierState Phase Contact R) :
    (s.normalize R).contact = s.contact := rfl

end ExactReturnCarrierState

/-- A relation-valued transition of the finite return carrier.

`leftPrefix` and `rightPrefix` are the exact prefix cocycles on the two sides
of a contact.  Their difference drives the defect fibre.  `returnVector` is an
additional exact return label used by the first-entry/return-channel semantic
layer.  Keeping all three as integer vectors makes the source of every later
adelic coordinate explicit. -/
structure ExactReturnCarrierEdge
    (Phase Contact : Type*) (R : ExactPowerBasisRing) where
  sourcePhase : Phase
  sourceContact : Contact
  targetPhase : Phase
  targetContact : Contact
  leftPrefix : ZVector
  rightPrefix : ZVector
  returnVector : ZVector
  deriving Repr, DecidableEq

namespace ExactReturnCarrierEdge

/-- Exact digit seen by the integer-defect fibre. -/
def defectDigit {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (e : ExactReturnCarrierEdge Phase Contact R) : ZVector :=
  zsub R.rank e.leftPrefix e.rightPrefix

/-- Rational realization of the same exact defect digit. -/
def qDefectDigit {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (e : ExactReturnCarrierEdge Phase Contact R) : QCoordinateState R.rank :=
  rationalizeZVector R.rank e.defectDigit

/-- Rational realization of the exact return label. -/
def qReturnVector {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (e : ExactReturnCarrierEdge Phase Contact R) : QCoordinateState R.rank :=
  rationalizeZVector R.rank e.returnVector

end ExactReturnCarrierEdge

/-- One exact skew-product update along a chosen admissible edge.  The edge
chooses the next finite base/contact state; the fibre update is forced by the
same companion action used everywhere else in the exact constructor. -/
def exactReturnCarrierAdvance {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (e : ExactReturnCarrierEdge Phase Contact R)
    (s : ExactReturnCarrierState Phase Contact R) :
    ExactReturnCarrierState Phase Contact R where
  phase := e.targetPhase
  contact := e.targetContact
  defect := zadd R.rank (R.betaMul s.defect) e.defectDigit

/-- Edge-source compatibility.  This is kept separate from `advance`: the
machine is a finite relation, and experiments may deliberately inspect
non-admissible edge lists without making the state transformer partial. -/
def ExactReturnCarrierEdge.Follows {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact] {R : ExactPowerBasisRing}
    (e : ExactReturnCarrierEdge Phase Contact R)
    (s : ExactReturnCarrierState Phase Contact R) : Prop :=
  e.sourcePhase = s.phase ∧ e.sourceContact = s.contact

/-- The rational defect realizes exactly the same affine update; no number
field or real embedding enters this constructor identity. -/
theorem qDefect_exactReturnCarrierAdvance
    {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (e : ExactReturnCarrierEdge Phase Contact R)
    (s : ExactReturnCarrierState Phase Contact R) :
    (exactReturnCarrierAdvance R e s).qDefect =
      rationalBetaAffineStep R e.qDefectDigit s.qDefect := by
  simp only [ExactReturnCarrierState.qDefect,
    exactReturnCarrierAdvance, ExactReturnCarrierEdge.qDefectDigit]
  exact (rationalBetaAffineStep_rationalizeZVector R e.defectDigit s.defect).symm

/-- Run a chosen finite edge word.  Admissibility is certified separately. -/
def exactReturnCarrierRun {Phase Contact : Type*}
    (R : ExactPowerBasisRing) :
    List (ExactReturnCarrierEdge Phase Contact R) →
      ExactReturnCarrierState Phase Contact R →
      ExactReturnCarrierState Phase Contact R
  | [], s => s
  | e :: es, s => exactReturnCarrierRun R es (exactReturnCarrierAdvance R e s)

@[simp] theorem exactReturnCarrierRun_nil {Phase Contact : Type*}
    (R : ExactPowerBasisRing) (s : ExactReturnCarrierState Phase Contact R) :
    exactReturnCarrierRun R [] s = s := rfl

@[simp] theorem exactReturnCarrierRun_cons {Phase Contact : Type*}
    (R : ExactPowerBasisRing) (e : ExactReturnCarrierEdge Phase Contact R)
    (es : List (ExactReturnCarrierEdge Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R) :
    exactReturnCarrierRun R (e :: es) s =
      exactReturnCarrierRun R es (exactReturnCarrierAdvance R e s) := rfl

/-- Edge words compose exactly by list concatenation. -/
theorem exactReturnCarrierRun_append {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R) :
    exactReturnCarrierRun R (xs ++ ys) s =
      exactReturnCarrierRun R ys (exactReturnCarrierRun R xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
      simp only [List.cons_append, exactReturnCarrierRun_cons]
      exact ih (exactReturnCarrierAdvance R e s)

/-- Difference-digit word underlying an edge word. -/
def exactReturnCarrierDefectDigits {Phase Contact : Type*}
    {R : ExactPowerBasisRing}
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) : List ZVector :=
  edges.map ExactReturnCarrierEdge.defectDigit

/-- A constructor state is well formed when its authoritative integer defect
has exactly the power-basis rank.  This invariant was exposed by the empty-run
case: silently normalizing malformed seeds would make the executable carrier
look total while hiding a genuine state-space requirement. -/
def ExactReturnCarrierState.WellFormed
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (s : ExactReturnCarrierState Phase Contact R) : Prop :=
  s.defect.length = R.rank

/-- Every chosen carrier edge preserves the rank-normalized defect invariant. -/
theorem exactReturnCarrierAdvance_wellFormed
    {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (e : ExactReturnCarrierEdge Phase Contact R)
    (s : ExactReturnCarrierState Phase Contact R) :
    (exactReturnCarrierAdvance R e s).WellFormed := by
  simp [ExactReturnCarrierState.WellFormed, exactReturnCarrierAdvance, zadd_length]

/-- The arithmetic fibre of the three-way carrier factors through the existing
integral affine runner.  Thus return phase/contact geometry can branch without
changing the exact defect recurrence.  The only seed hypothesis is the natural
rank-normalization invariant of an exact carrier state. -/
theorem exactReturnCarrierRun_defect
    {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R)
    (hs : s.WellFormed) :
    (exactReturnCarrierRun R edges s).defect =
      integralBetaAffineRun R (exactReturnCarrierDefectDigits edges) s.defect := by
  induction edges generalizing s with
  | nil =>
      simp only [exactReturnCarrierRun_nil, exactReturnCarrierDefectDigits,
        List.map_nil, integralBetaAffineRun]
      exact (znormalize_eq_self_of_length
        R.rank s.defect hs).symm
  | cons e es ih =>
      simp only [exactReturnCarrierRun_cons, exactReturnCarrierDefectDigits,
        List.map_cons, integralBetaAffineRun]
      exact ih (exactReturnCarrierAdvance R e s)
        (exactReturnCarrierAdvance_wellFormed R e s)

/-- Consequently the rational fibre of a whole edge word is just the faithful
rational realization of its exact integral defect run. -/
theorem exactReturnCarrierRun_qDefect
    {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R)
    (hs : s.WellFormed) :
    (exactReturnCarrierRun R edges s).qDefect =
      rationalBetaAffineRun R
        ((exactReturnCarrierDefectDigits edges).map
          (rationalizeZVector R.rank)) s.qDefect := by
  rw [ExactReturnCarrierState.qDefect, exactReturnCarrierRun_defect R edges s hs]
  symm
  exact rationalBetaAffineRun_rationalize R
    (exactReturnCarrierDefectDigits edges) s.defect

/-- An edge word is admissible from `s` when every chosen relation edge starts
at the current finite phase/contact state before advancing. -/
def ExactReturnCarrierAdmissible
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing) :
    List (ExactReturnCarrierEdge Phase Contact R) →
      ExactReturnCarrierState Phase Contact R → Prop
  | [], _ => True
  | e :: es, s =>
      e.Follows s ∧
        ExactReturnCarrierAdmissible R es (exactReturnCarrierAdvance R e s)

/-- A finite relation presentation: outgoing transitions are represented by a
list, not by a function.  This deliberately permits branched/non-biregular
fibres, matching the diary experiments. -/
structure ExactReturnCarrierPresentation
    (Phase Contact : Type*) (R : ExactPowerBasisRing) where
  edges : List (ExactReturnCarrierEdge Phase Contact R)
  deriving Repr, DecidableEq

namespace ExactReturnCarrierPresentation

/-- Executable list of edges leaving a finite phase/contact base point. -/
def outgoing {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact] {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (phase : Phase) (contact : Contact) :
    List (ExactReturnCarrierEdge Phase Contact R) :=
  P.edges.filter (fun e =>
    decide (e.sourcePhase = phase ∧ e.sourceContact = contact))

/-- One-step successor states from a state.  Multiple entries are retained:
parallel channels and branching are data, not collapsed to a permutation. -/
def successors {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact] {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (s : ExactReturnCarrierState Phase Contact R) :
    List (ExactReturnCarrierState Phase Contact R) :=
  (P.outgoing s.phase s.contact).map
    (fun e => exactReturnCarrierAdvance R e s)

/-- Exactly `n` relation steps, retaining multiplicity of distinct channels. -/
def successorsN {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact] {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R) :
    ℕ → List (ExactReturnCarrierState Phase Contact R) →
      List (ExactReturnCarrierState Phase Contact R)
  | 0, frontier => frontier
  | n + 1, frontier =>
      successorsN P n (frontier.flatMap P.successors)

/-- Reachable frontier after exactly `n` steps from one seed. -/
def frontier {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact] {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (n : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ExactReturnCarrierState Phase Contact R) :=
  P.successorsN n [seed]

@[simp] theorem frontier_zero {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact] {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seed : ExactReturnCarrierState Phase Contact R) :
    P.frontier 0 seed = [seed] := rfl

end ExactReturnCarrierPresentation

/-- Exact return labels accumulated along an edge word by the same affine
companion transport.  This is a constructor-side prefix/return cocycle; later
semantic maps may send it to stable real or local adelic coordinates. -/
def exactReturnCocycleRun {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) : ZVector :=
  integralBetaAffineRun R (edges.map (fun e => e.returnVector)) (zzero R.rank)

/-- Rational view of the exact return cocycle, useful for executable equality
and linear-algebra experiments without entering `K` or `ℝ`. -/
def rationalReturnCocycleRun {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) :
    QCoordinateState R.rank :=
  rationalizeZVector R.rank (exactReturnCocycleRun R edges)

/-- The rational return cocycle is exactly the rational affine run of the same
integer return labels. -/
theorem rationalReturnCocycleRun_eq
    {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) :
    rationalReturnCocycleRun R edges =
      rationalBetaAffineRun R
        (edges.map (fun e => rationalizeZVector R.rank e.returnVector))
        (rationalizeZVector R.rank (zzero R.rank)) := by
  unfold rationalReturnCocycleRun exactReturnCocycleRun
  symm
  have h := rationalBetaAffineRun_rationalize R
    (edges.map (fun e => e.returnVector)) (zzero R.rank)
  simpa only [List.map_map, Function.comp_def] using h

/-- Tabulate the finite base transition of an edge together with its exact defect and
return vector.  This projection is diagnostic only; the semantic object remains the typed
edge and its cocycle laws. -/
def ExactReturnCarrierEdge.traceRow
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (e : ExactReturnCarrierEdge Phase Contact R) :
    Phase × Contact × Phase × Contact × ZVector × ZVector :=
  (e.sourcePhase, e.sourceContact, e.targetPhase, e.targetContact,
    e.defectDigit, e.returnVector)

/-- Raw edge table for an executable presentation. -/
def ExactReturnCarrierPresentation.traceRows
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R) :
    List (Phase × Contact × Phase × Contact × ZVector × ZVector) :=
  P.edges.map ExactReturnCarrierEdge.traceRow

/-! ### Executable first-entry channels over the branched carrier

The measurable `FirstEntryCarrier` in the semantic layer is intentionally semantic.
For constructor work we need the finite analogue which remembers *which edge
word* realizes a return.  This is essential in the non-unit setting: two paths
can reach the same finite base/contact state while carrying different exact
return cocycles or defect holonomy.
-/

/-- Full state trace of a chosen edge word, including the initial state and
final state.  No admissibility is hidden in the definition; relation
compatibility remains a separately checkable certificate. -/
def exactReturnCarrierTrace {Phase Contact : Type*}
    (R : ExactPowerBasisRing) :
    List (ExactReturnCarrierEdge Phase Contact R) →
      ExactReturnCarrierState Phase Contact R →
      List (ExactReturnCarrierState Phase Contact R)
  | [], s => [s]
  | e :: es, s =>
      s :: exactReturnCarrierTrace R es (exactReturnCarrierAdvance R e s)

@[simp] theorem exactReturnCarrierTrace_length
    {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R) :
    (exactReturnCarrierTrace R edges s).length = edges.length + 1 := by
  induction edges generalizing s with
  | nil => rfl
  | cons e es ih =>
      simp [exactReturnCarrierTrace, ih]

/-- A path branch retains both its chosen relation word and its current exact
state.  Keeping the edge word is what makes return cocycles/holonomy available
at first-entry time instead of reconstructing them from an insufficient finite
state quotient. -/
structure ExactReturnCarrierBranch
    (Phase Contact : Type*) (R : ExactPowerBasisRing) where
  edges : List (ExactReturnCarrierEdge Phase Contact R)
  state : ExactReturnCarrierState Phase Contact R
  deriving Repr, DecidableEq

/-- Seed branch at depth zero. -/
def ExactReturnCarrierBranch.seed
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (s : ExactReturnCarrierState Phase Contact R) :
    ExactReturnCarrierBranch Phase Contact R where
  edges := []
  state := s

/-- Exact return cocycle carried by one branch. -/
def ExactReturnCarrierBranch.returnCocycle
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (b : ExactReturnCarrierBranch Phase Contact R) : ZVector :=
  exactReturnCocycleRun R b.edges

/-- Rational return cocycle carried by the same branch. -/
def ExactReturnCarrierBranch.qReturnCocycle
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (b : ExactReturnCarrierBranch Phase Contact R) : QCoordinateState R.rank :=
  rationalReturnCocycleRun R b.edges

/-- Extend one branch along every outgoing relation edge.  Parallel edges are
not deduplicated: distinct channels with equal endpoints remain distinct. -/
def ExactReturnCarrierPresentation.extendBranch
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (b : ExactReturnCarrierBranch Phase Contact R) :
    List (ExactReturnCarrierBranch Phase Contact R) :=
  (P.outgoing b.state.phase b.state.contact).map (fun e =>
    { edges := b.edges ++ [e]
      state := exactReturnCarrierAdvance R e b.state })

/-- Enumerate every relation branch of exactly `n` steps from a frontier. -/
def ExactReturnCarrierPresentation.branchSuccessorsN
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R) :
    ℕ → List (ExactReturnCarrierBranch Phase Contact R) →
      List (ExactReturnCarrierBranch Phase Contact R)
  | 0, frontier => frontier
  | n + 1, frontier =>
      branchSuccessorsN P n (frontier.flatMap P.extendBranch)

/-- All exact edge words of length `n` starting at one seed, retaining channel
multiplicity and exact cocycle data. -/
def ExactReturnCarrierPresentation.branchFrontier
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (n : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ExactReturnCarrierBranch Phase Contact R) :=
  P.branchSuccessorsN n [ExactReturnCarrierBranch.seed seed]

@[simp] theorem ExactReturnCarrierPresentation.branchFrontier_zero
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seed : ExactReturnCarrierState Phase Contact R) :
    P.branchFrontier 0 seed = [ExactReturnCarrierBranch.seed seed] := rfl

/-- Boolean first-entry test along one *chosen path*.  The final state must hit
`target`, while every earlier state on the same path must miss it.  This is the
finite constructor counterpart of the semantic layer's corrected first-entry
carrier and does not assume the false literal recurrence shape. -/
def exactReturnCarrierFirstEntryb
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (target : ExactReturnCarrierState Phase Contact R → Bool)
    (edges : List (ExactReturnCarrierEdge Phase Contact R))
    (seed : ExactReturnCarrierState Phase Contact R) : Bool :=
  match (exactReturnCarrierTrace R edges seed).reverse with
  | [] => false
  | finalState :: earlierRev =>
      target finalState && earlierRev.all (fun s => !(target s))

/-- First-entry branches of exactly depth `n`.  Because paths are retained,
returns to the same finite endpoint with different exact cocycles remain
separate channels. -/
def ExactReturnCarrierPresentation.firstEntryBranches
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (target : ExactReturnCarrierState Phase Contact R → Bool)
    (n : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ExactReturnCarrierBranch Phase Contact R) :=
  (P.branchFrontier n seed).filter (fun b =>
    exactReturnCarrierFirstEntryb target b.edges seed)

/-- Finite summary of a first-entry branch: depth, terminal phase/contact state,
terminal defect, and accumulated exact return cocycle. -/
def ExactReturnCarrierBranch.returnTraceRow
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (b : ExactReturnCarrierBranch Phase Contact R) :
    ℕ × Phase × Contact × ZVector × ZVector :=
  (b.edges.length, b.state.phase, b.state.contact,
    b.state.defect, b.returnCocycle)

/-- Raw first-entry channel table at one exact depth. -/
def ExactReturnCarrierPresentation.firstEntryTraceRows
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (target : ExactReturnCarrierState Phase Contact R → Bool)
    (n : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ℕ × Phase × Contact × ZVector × ZVector) :=
  (P.firstEntryBranches target n seed).map
    ExactReturnCarrierBranch.returnTraceRow


/-! ### First-return certificates and exact holonomy summaries

The finite first-entry enumeration above is useful as raw search output, but the
constructor ultimately needs a typed certificate which keeps the chosen branch,
the return depth, the endpoint, and the two exact arithmetic payloads together.
Nothing here passes to `K`, `ℝ`, or a completed local factor: those are later
realizations of this exact certificate.
-/

/-- A typed exact first-return certificate.  The branch itself is retained so
parallel/branched channels with equal finite endpoints are never identified by
construction. -/
structure ExactFirstReturnCertificate
    (Phase Contact : Type*) (R : ExactPowerBasisRing) where
  branch : ExactReturnCarrierBranch Phase Contact R
  depth : ℕ
  depth_eq : depth = branch.edges.length
  finalDefect : ZVector
  finalDefect_eq : finalDefect = branch.state.defect
  returnCocycle : ZVector
  returnCocycle_eq : returnCocycle = branch.returnCocycle

/-- Package an enumerated first-entry branch as its exact certificate. -/
def ExactReturnCarrierBranch.toFirstReturnCertificate
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (b : ExactReturnCarrierBranch Phase Contact R) :
    ExactFirstReturnCertificate Phase Contact R where
  branch := b
  depth := b.edges.length
  depth_eq := rfl
  finalDefect := b.state.defect
  finalDefect_eq := rfl
  returnCocycle := b.returnCocycle
  returnCocycle_eq := rfl

/-- Exact first-return certificates at a fixed depth. -/
def ExactReturnCarrierPresentation.firstReturnCertificates
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (target : ExactReturnCarrierState Phase Contact R → Bool)
    (n : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ExactFirstReturnCertificate Phase Contact R) :=
  (P.firstEntryBranches target n seed).map
    ExactReturnCarrierBranch.toFirstReturnCertificate

/-- The exact holonomy payload of a branch: final defect together with the
accumulated return cocycle.  Equality here is an exact arithmetic question over
`ℤ`; semantic real/local holonomy maps are deliberately downstream. -/
def ExactReturnCarrierBranch.holonomyPayload
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (b : ExactReturnCarrierBranch Phase Contact R) : ZVector × ZVector :=
  (b.state.defect, b.returnCocycle)

/-- Faithful rational view of the exact holonomy payload. -/
def ExactReturnCarrierBranch.qHolonomyPayload
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (b : ExactReturnCarrierBranch Phase Contact R) :
    QCoordinateState R.rank × QCoordinateState R.rank :=
  (b.state.qDefect, b.qReturnCocycle)

/-- Observation row retaining the finite base endpoint and both exact arithmetic
holonomy components.  This is suitable for build-log witness capture. -/
def ExactFirstReturnCertificate.traceRow
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (c : ExactFirstReturnCertificate Phase Contact R) :
    ℕ × Phase × Contact × ZVector × ZVector :=
  (c.depth, c.branch.state.phase, c.branch.state.contact,
    c.finalDefect, c.returnCocycle)

/-- Raw certificate table at a fixed depth. -/
def ExactReturnCarrierPresentation.firstReturnCertificateRows
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (target : ExactReturnCarrierState Phase Contact R → Bool)
    (n : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ℕ × Phase × Contact × ZVector × ZVector) :=
  (P.firstReturnCertificates target n seed).map
    ExactFirstReturnCertificate.traceRow

/-- Enumerate first-return witnesses through a bounded depth, retaining the depth,
phase, contact state, and exact integer holonomy data of each witness. -/
def ExactReturnCarrierPresentation.firstReturnRowsUpTo
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (target : ExactReturnCarrierState Phase Contact R → Bool)
    (maxDepth : ℕ) (seed : ExactReturnCarrierState Phase Contact R) :
    List (ℕ × Phase × Contact × ZVector × ZVector) :=
  (List.range (maxDepth + 1)).flatMap (fun n =>
    P.firstReturnCertificateRows target n seed)



end FiniteAdelicCarrier.Executable
end Foundations
