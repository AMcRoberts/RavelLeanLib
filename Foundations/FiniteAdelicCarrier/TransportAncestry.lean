import Mathlib
import Foundations.FiniteAdelicCarrier.ReturnCarrier


/-!
# Transport ancestry for exact return carriers

A return/contact path carries two prefix cocycles and an exact return vector.  This file
formalizes how those integer data are transported through relation-valued and word-valued
lifts of the return graph.  The main objects record orientation-sensitive generators,
intertwining of the exact carrier advance, recurrent-component ancestry, and the resulting
finite-place transport data used in the non-unit geometric realization.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable


/-- Exact left-prefix affine cocycle along an exact carrier word. -/
def exactLeftPrefixCocycleRun {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) : ZVector :=
  integralBetaAffineRun R (edges.map (fun e => e.leftPrefix)) (zzero R.rank)

/-- Exact right-prefix affine cocycle along an exact carrier word. -/
def exactRightPrefixCocycleRun {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) : ZVector :=
  integralBetaAffineRun R (edges.map (fun e => e.rightPrefix)) (zzero R.rank)

end FiniteAdelicCarrier.Executable
end Foundations

/-! ## Relation-valued skew-product lifts and transport generators

The lift is allowed to be genuinely relation-valued: one source edge may have several
target lifts, left and right prefix transport are recorded separately, and a recurrent
source component may contribute to more than one recurrent target component.  Every
selected target edge must preserve admissibility and intertwine the exact carrier advance;
no symmetry or fixed generator alphabet is assumed.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

/-- One orientation-sensitive exact transport generator.  We deliberately keep
left and right prefix labels separately instead of quotienting by sign or by
swapping the two sides. -/
structure ExactOrientedTransportGenerator (R : ExactPowerBasisRing) where
  leftPrefix : ZVector
  rightPrefix : ZVector
  returnVector : ZVector
  deriving Repr, DecidableEq

namespace ExactOrientedTransportGenerator

/-- Generator carried by one exact return-carrier edge. -/
def ofEdge {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (e : ExactReturnCarrierEdge Phase Contact R) :
    ExactOrientedTransportGenerator R where
  leftPrefix := e.leftPrefix
  rightPrefix := e.rightPrefix
  returnVector := e.returnVector

/-- The oriented defect digit derived from the two retained prefix labels. -/
def defectDigit {R : ExactPowerBasisRing}
    (g : ExactOrientedTransportGenerator R) : ZVector :=
  zsub R.rank g.leftPrefix g.rightPrefix

end ExactOrientedTransportGenerator

/-- Discover the finite transport-generator alphabet actually present in a
presentation.  Its cardinality is data; no uniform bound or Q/R/S enumeration
is assumed. -/
def ExactReturnCarrierPresentation.generatorAlphabet
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R) :
    List (ExactOrientedTransportGenerator R) :=
  (P.edges.map ExactOrientedTransportGenerator.ofEdge).eraseDups

/-- Orientation-sensitive multiplicity of one discovered generator. -/
def ExactReturnCarrierPresentation.generatorMultiplicity
    {Phase Contact : Type*} {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (g : ExactOrientedTransportGenerator R) : ℕ :=
  (P.edges.map ExactOrientedTransportGenerator.ofEdge).count g

/-- A relation-valued lift between two exact return carriers over the same
power-basis arithmetic.  `edgeLift` is list-valued on purpose: splitting of a
source recurrent component under powering/lifting is legitimate structure.
The two intertwining fields are the hard contract: every retained target edge
must follow the mapped source state and must carry exactly the mapped advance.
-/
structure ExactReturnCarrierRelationLift
    (SrcPhase SrcContact TgtPhase TgtContact : Type*)
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    (R : ExactPowerBasisRing) where
  source : ExactReturnCarrierPresentation SrcPhase SrcContact R
  target : ExactReturnCarrierPresentation TgtPhase TgtContact R
  stateMap : ExactReturnCarrierState SrcPhase SrcContact R →
    ExactReturnCarrierState TgtPhase TgtContact R
  edgeLift : ExactReturnCarrierEdge SrcPhase SrcContact R →
    List (ExactReturnCarrierEdge TgtPhase TgtContact R)
  edgeLift_nonempty : ∀ e, edgeLift e ≠ []
  edgeLift_mem_target : ∀ e t, t ∈ edgeLift e → t ∈ target.edges
  follows_intertwines : ∀ e t s,
    t ∈ edgeLift e → e.Follows s → t.Follows (stateMap s)
  advance_intertwines : ∀ e t s,
    t ∈ edgeLift e → e.Follows s →
      exactReturnCarrierAdvance R t (stateMap s) =
        stateMap (exactReturnCarrierAdvance R e s)

namespace ExactReturnCarrierRelationLift

/-- All target edge words lying over one chosen source edge word.  Parallel
channels remain distinct; this is the executable path-level skew-product lift.
-/
def liftEdgeWords
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierRelationLift
      SrcPhase SrcContact TgtPhase TgtContact R) :
    List (ExactReturnCarrierEdge SrcPhase SrcContact R) →
      List (List (ExactReturnCarrierEdge TgtPhase TgtContact R))
  | [] => [[]]
  | e :: es =>
      (L.edgeLift e).flatMap (fun t =>
        (L.liftEdgeWords es).map (fun ts => t :: ts))

@[simp] theorem liftEdgeWords_nil
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierRelationLift
      SrcPhase SrcContact TgtPhase TgtContact R) :
    L.liftEdgeWords [] = [[]] := rfl

/-- A proof-carrying pair of aligned source/target edge words.  This is the
right object for later power/lift naturality: alignment is relation-valued,
not a presumed bijection of edges. -/
structure AlignedPath
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierRelationLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  sourceEdges : List (ExactReturnCarrierEdge SrcPhase SrcContact R)
  targetEdges : List (ExactReturnCarrierEdge TgtPhase TgtContact R)
  aligned : List.Forall₂ (fun e t => t ∈ L.edgeLift e) sourceEdges targetEdges

@[simp] theorem AlignedPath.length_eq
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierRelationLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (p : L.AlignedPath) : p.targetEdges.length = p.sourceEdges.length := by
  exact p.aligned.length_eq.symm

/-- Certified path-level intertwining payload.  The constructor can retain
these certificates after a lift search instead of reconstructing equality from
component statistics. -/
structure PathIntertwiningCertificate
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierRelationLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  path : L.AlignedPath
  sourceSeed : ExactReturnCarrierState SrcPhase SrcContact R
  sourceAdmissible : ExactReturnCarrierAdmissible R path.sourceEdges sourceSeed
  targetAdmissible : ExactReturnCarrierAdmissible R path.targetEdges
    (L.stateMap sourceSeed)
  run_intertwines :
    exactReturnCarrierRun R path.targetEdges (L.stateMap sourceSeed) =
      L.stateMap (exactReturnCarrierRun R path.sourceEdges sourceSeed)

end ExactReturnCarrierRelationLift

end FiniteAdelicCarrier.Executable
end Foundations


/-! ## Promoted development: macro skew-product lifts and asymmetric cocycle transport

The green one-step relation lift from round 143 is intentionally not promoted
here.  The Anzai--Kin/powered-atlas development shows that a source edge may
be represented by a *word* of target edges after powering, completion, or
collar refinement.  This block therefore adds a relation-valued macro lift.

The source of truth is still the exact return carrier.  A macro lift retains
separate left-prefix, right-prefix, defect, and return cocycles; none of these
are identified by symmetry.  A source component may meet several target
components under the state map.  Q/R/S therefore remain examples of discovered
transport generators, not a fixed alphabet built into the type.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

/-- Exact asymmetric cocycle payload carried by an edge word.  The four fields
are deliberately redundant-looking: the project history shows that left/right,
defect, and return channels play different roles under primal/dual and local
realizations. -/
structure ExactMacroTransportSignature (R : ExactPowerBasisRing) where
  leftPrefix : ZVector
  rightPrefix : ZVector
  defect : ZVector
  returnCocycle : ZVector
  deriving Repr, DecidableEq

/-- Exact defect cocycle of an edge word, kept independently of the endpoint
state so closed-channel holonomy can be inspected without choosing a seed. -/
def exactDefectCocycleRun {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) : ZVector :=
  integralBetaAffineRun R (exactReturnCarrierDefectDigits edges) (zzero R.rank)

/-- Full asymmetric transport signature of one exact edge word. -/
def exactMacroTransportSignature {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) :
    ExactMacroTransportSignature R where
  leftPrefix := exactLeftPrefixCocycleRun R edges
  rightPrefix := exactRightPrefixCocycleRun R edges
  defect := exactDefectCocycleRun R edges
  returnCocycle := exactReturnCocycleRun R edges

/-- Rational observation of all four exact cocycles.  This is an observation
map only; exact integral labels remain authoritative. -/
def ExactMacroTransportSignature.rationalize
    {R : ExactPowerBasisRing} (s : ExactMacroTransportSignature R) :
    QCoordinateState R.rank × QCoordinateState R.rank ×
      QCoordinateState R.rank × QCoordinateState R.rank :=
  (rationalizeZVector R.rank s.leftPrefix,
   rationalizeZVector R.rank s.rightPrefix,
   rationalizeZVector R.rank s.defect,
   rationalizeZVector R.rank s.returnCocycle)

/-- Relation-valued macro lift.  One source edge may have several target words,
and each target word may contain several target edges.  This is the shape
needed for powered/collared/completed skew-product lifts; the green round-143
one-step lift is the special case where every target word has length one. -/
structure ExactReturnCarrierMacroLift
    (SrcPhase SrcContact TgtPhase TgtContact : Type*)
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    (R : ExactPowerBasisRing) where
  source : ExactReturnCarrierPresentation SrcPhase SrcContact R
  target : ExactReturnCarrierPresentation TgtPhase TgtContact R
  stateMap : ExactReturnCarrierState SrcPhase SrcContact R →
    ExactReturnCarrierState TgtPhase TgtContact R
  edgeWords : ExactReturnCarrierEdge SrcPhase SrcContact R →
    List (List (ExactReturnCarrierEdge TgtPhase TgtContact R))
  edgeWords_nonempty : ∀ e, edgeWords e ≠ []
  word_nonempty : ∀ e ts, ts ∈ edgeWords e → ts ≠ []
  word_edges_mem_target : ∀ e ts, ts ∈ edgeWords e →
    ∀ t, t ∈ ts → t ∈ target.edges
  word_admissible : ∀ e ts s, ts ∈ edgeWords e → e.Follows s →
    ExactReturnCarrierAdmissible R ts (stateMap s)
  run_intertwines : ∀ e ts s, ts ∈ edgeWords e → e.Follows s →
    exactReturnCarrierRun R ts (stateMap s) =
      stateMap (exactReturnCarrierAdvance R e s)

namespace ExactReturnCarrierMacroLift

/-- All target edge words lying over a source edge word.  The output retains
parallel channels and performs concatenation only after each source edge has
selected one of its allowed macro words. -/
def liftSourceWord
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) :
    List (ExactReturnCarrierEdge SrcPhase SrcContact R) →
      List (List (ExactReturnCarrierEdge TgtPhase TgtContact R))
  | [] => [[]]
  | e :: es =>
      (L.edgeWords e).flatMap (fun block =>
        (L.liftSourceWord es).map (fun rest => block ++ rest))

@[simp] theorem liftSourceWord_nil
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) :
    L.liftSourceWord [] = [[]] := rfl

/-! The promoted macro-lift path decomposition law. -/

theorem liftSourceWord_append
    {P₀ C₀ P₁ C₁ : Type*}
    [DecidableEq P₀] [DecidableEq C₀]
    [DecidableEq P₁] [DecidableEq C₁]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift P₀ C₀ P₁ C₁ R)
    (xs ys : List (ExactReturnCarrierEdge P₀ C₀ R)) :
    L.liftSourceWord (xs ++ ys) =
      (L.liftSourceWord xs).flatMap (fun left =>
        (L.liftSourceWord ys).map (fun right => left ++ right)) := by
  induction xs with
  | nil => simp [liftSourceWord]
  | cons e xs ih =>
      simp only [List.cons_append, liftSourceWord]
      rw [ih]
      rw [List.flatMap_assoc]
      apply List.flatMap_congr
      intro block hblock
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr
      intro left hleft
      simp only [List.map_map]
      apply List.map_congr_left
      intro tail htail
      exact (List.append_assoc block left tail).symm

/-- Membership form of the append law.  It exposes the two independently
chosen macro blocks and their ordered concatenation, which is the form needed
by constructive path and return-certificate consumers. -/
theorem mem_liftSourceWord_append_iff
    {P₀ C₀ P₁ C₁ : Type*}
    [DecidableEq P₀] [DecidableEq C₀]
    [DecidableEq P₁] [DecidableEq C₁]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift P₀ C₀ P₁ C₁ R)
    (xs ys : List (ExactReturnCarrierEdge P₀ C₀ R))
    (target : List (ExactReturnCarrierEdge P₁ C₁ R)) :
    target ∈ L.liftSourceWord (xs ++ ys) ↔
      ∃ left right,
        left ∈ L.liftSourceWord xs ∧
          right ∈ L.liftSourceWord ys ∧ target = left ++ right := by
  rw [liftSourceWord_append]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨left, hleft, right, hright, htarget⟩
    exact ⟨left, right, hleft, hright, htarget.symm⟩
  · rintro ⟨left, right, hleft, hright, rfl⟩
    exact ⟨left, hleft, right, hright, rfl⟩

/-- Every allowed macro realization of one source edge, with all asymmetric
exact transport channels exposed. -/
def edgeTransportSignatures
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (e : ExactReturnCarrierEdge SrcPhase SrcContact R) :
    List (ExactMacroTransportSignature R) :=
  (L.edgeWords e).map (exactMacroTransportSignature R)

/-- Full target-word transport census over a chosen source edge word. -/
def sourceWordTransportSignatures
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (edges : List (ExactReturnCarrierEdge SrcPhase SrcContact R)) :
    List (ExactMacroTransportSignature R) :=
  (L.liftSourceWord edges).map (exactMacroTransportSignature R)

/-- Target recurrent components touched by the image of a supplied source
component.  This is intentionally list-valued: component splitting is data,
not failure.  No component is selected by size or presumed dominance. -/
def componentTargets
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (sourceComponent : List
      (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  targetComponents.filter (fun targetComponent =>
    sourceComponent.any (fun s => decide (L.stateMap s ∈ targetComponent)))

/-- Compact component-lift profile.  It records only incidence/cardinality
facts and deliberately does not call any target component `dominant`. -/
structure ComponentLiftProfile where
  sourceStateCount : ℕ
  targetComponentCount : ℕ
  targetStateCounts : List ℕ
  deriving Repr, DecidableEq

/-- Profile one source component under a supplied genuine state map. -/
def componentLiftProfile
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (sourceComponent : List
      (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    ComponentLiftProfile :=
  let targets := L.componentTargets sourceComponent targetComponents
  { sourceStateCount := sourceComponent.length
    targetComponentCount := targets.length
    targetStateCounts := targets.map List.length }

/-- Profile every supplied source component.  This is the executable shape for
observing generator-core birth/splitting under a real power/lift adapter. -/
def componentLiftProfiles
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (sourceComponents : List
      (List (ExactReturnCarrierState SrcPhase SrcContact R)))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    List ComponentLiftProfile :=
  sourceComponents.map (fun sourceComponent =>
    L.componentLiftProfile sourceComponent targetComponents)

end ExactReturnCarrierMacroLift

/-- Round-143 one-step relation lifts embed into the macro interface by viewing
each target edge as a singleton target word.  This is the formal statement
that the new path-level abstraction extends rather than replaces the green
one-step machinery. -/
def ExactReturnCarrierRelationLift.toMacroLift
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierRelationLift
      SrcPhase SrcContact TgtPhase TgtContact R) :
    ExactReturnCarrierMacroLift SrcPhase SrcContact TgtPhase TgtContact R where
  source := L.source
  target := L.target
  stateMap := L.stateMap
  edgeWords := fun e => (L.edgeLift e).map (fun t => [t])
  edgeWords_nonempty := by
    intro e h
    apply L.edgeLift_nonempty e
    cases hs : L.edgeLift e with
    | nil => rfl
    | cons t ts =>
        simp [hs] at h
  word_nonempty := by
    intro e ts hts hnil
    subst hnil
    simp at hts
  word_edges_mem_target := by
    intro e ts hts t ht
    simp only [List.mem_map] at hts
    rcases hts with ⟨u, hu, rfl⟩
    have htu : t = u := by
      simpa only [List.mem_singleton] using ht
    subst t
    exact L.edgeLift_mem_target e u hu
  word_admissible := by
    intro e ts s hts hfollow
    simp only [List.mem_map] at hts
    rcases hts with ⟨t, ht, rfl⟩
    simp [ExactReturnCarrierAdmissible,
      L.follows_intertwines e t s ht hfollow]
  run_intertwines := by
    intro e ts s hts hfollow
    simp only [List.mem_map] at hts
    rcases hts with ⟨t, ht, rfl⟩
    simp only [exactReturnCarrierRun_cons, exactReturnCarrierRun_nil]
    exact L.advance_intertwines e t s ht hfollow

end FiniteAdelicCarrier.Executable
end Foundations


/-! ## Promoted development: pathwise macro-lift intertwining

The green round-145 macro interface is useful only if its one-edge contract
composes along admissible source paths.  This block makes that composition
explicit.  The result is deliberately asymmetric and relation-valued: every
allowed target macro word is retained, and no uniqueness, fixed generator
alphabet, or left/right symmetry is assumed.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

/-- Admissibility composes along concatenation.  This is the exact finite
relation analogue of composing two return-channel segments. -/
theorem exactReturnCarrierAdmissible_append
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R)
    (hxs : ExactReturnCarrierAdmissible R xs s)
    (hys : ExactReturnCarrierAdmissible R ys (exactReturnCarrierRun R xs s)) :
    ExactReturnCarrierAdmissible R (xs ++ ys) s := by
  induction xs generalizing s with
  | nil =>
      simpa using hys
  | cons e es ih =>
      rcases hxs with ⟨he, hes⟩
      constructor
      · exact he
      · exact ih (exactReturnCarrierAdvance R e s) hes hys

namespace ExactReturnCarrierMacroLift

/-- Path-level macro intertwining.  Every target edge word selected by the
relation-valued lift of an admissible source edge word is itself admissible,
and its target endpoint is exactly the image of the source endpoint.

This is the key composition theorem needed before recurrent-component images
under powering/collar/Anzai--Kin lifts can be treated as certified transport
rather than bounded graph coincidence. -/
theorem liftSourceWord_intertwines
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (sourceEdges : List (ExactReturnCarrierEdge SrcPhase SrcContact R))
    (targetEdges : List (ExactReturnCarrierEdge TgtPhase TgtContact R))
    (s : ExactReturnCarrierState SrcPhase SrcContact R)
    (hmem : targetEdges ∈ L.liftSourceWord sourceEdges)
    (hadm : ExactReturnCarrierAdmissible R sourceEdges s) :
    ExactReturnCarrierAdmissible R targetEdges (L.stateMap s) ∧
      exactReturnCarrierRun R targetEdges (L.stateMap s) =
        L.stateMap (exactReturnCarrierRun R sourceEdges s) := by
  induction sourceEdges generalizing targetEdges s with
  | nil =>
      simp only [liftSourceWord_nil, List.mem_singleton] at hmem
      subst targetEdges
      constructor
      · simp [ExactReturnCarrierAdmissible]
      · rfl
  | cons e es ih =>
      simp only [liftSourceWord] at hmem
      rcases List.mem_flatMap.mp hmem with ⟨block, hblock, htarget⟩
      rcases List.mem_map.mp htarget with ⟨rest, hrest, rfl⟩
      rcases hadm with ⟨hfollow, htail⟩
      have hblockAdm := L.word_admissible e block s hblock hfollow
      have hblockRun := L.run_intertwines e block s hblock hfollow
      have hrestPair := ih rest (exactReturnCarrierAdvance R e s) hrest htail
      rcases hrestPair with ⟨hrestAdm, hrestRun⟩
      constructor
      · apply exactReturnCarrierAdmissible_append R block rest (L.stateMap s)
        · exact hblockAdm
        · simpa [hblockRun] using hrestAdm
      · rw [exactReturnCarrierRun_append, hblockRun]
        calc
          exactReturnCarrierRun R rest
              (L.stateMap (exactReturnCarrierAdvance R e s)) =
              L.stateMap
                (exactReturnCarrierRun R es
                  (exactReturnCarrierAdvance R e s)) := hrestRun
          _ = L.stateMap (exactReturnCarrierRun R (e :: es) s) := by
            rfl

/-- A typed path-lift certificate retaining the complete source/target words,
their endpoint intertwining, and the asymmetric exact target transport
signature.  These certificates are the objects later SCC/component audits
should consume; component identity alone discards too much transport data. -/
structure ExactMacroPathLiftCertificate
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  sourceStart : ExactReturnCarrierState SrcPhase SrcContact R
  sourceEdges : List (ExactReturnCarrierEdge SrcPhase SrcContact R)
  targetEdges : List (ExactReturnCarrierEdge TgtPhase TgtContact R)
  sourceAdmissible : ExactReturnCarrierAdmissible R sourceEdges sourceStart
  targetIsLift : targetEdges ∈ L.liftSourceWord sourceEdges
  targetAdmissible :
    ExactReturnCarrierAdmissible R targetEdges (L.stateMap sourceStart)
  endpointIntertwines :
    exactReturnCarrierRun R targetEdges (L.stateMap sourceStart) =
      L.stateMap (exactReturnCarrierRun R sourceEdges sourceStart)

/-- Extract the full asymmetric target transport carried by a certified macro
path lift. -/
def ExactMacroPathLiftCertificate.transport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L) : ExactMacroTransportSignature R :=
  exactMacroTransportSignature R c.targetEdges

/-- Package any selected admissible target macro word into a certified lift.
The proof fields are supplied by the pathwise intertwining theorem above rather
than recomputed by downstream experiments. -/
def certifyMacroPathLift
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R)
    (sourceStart : ExactReturnCarrierState SrcPhase SrcContact R)
    (sourceEdges : List (ExactReturnCarrierEdge SrcPhase SrcContact R))
    (targetEdges : List (ExactReturnCarrierEdge TgtPhase TgtContact R))
    (hadm : ExactReturnCarrierAdmissible R sourceEdges sourceStart)
    (hmem : targetEdges ∈ L.liftSourceWord sourceEdges) :
    ExactMacroPathLiftCertificate L := by
  have h := L.liftSourceWord_intertwines sourceEdges targetEdges sourceStart hmem hadm
  exact
    { sourceStart := sourceStart
      sourceEdges := sourceEdges
      targetEdges := targetEdges
      sourceAdmissible := hadm
      targetIsLift := hmem
      targetAdmissible := h.1
      endpointIntertwines := h.2 }

/-- Concatenate two certified paths through the same macro lift.  The second
certificate is required to begin at the exact source endpoint of the first;
the target words are then concatenated constructively, with no path or chart
chosen by classical selection. -/
def ExactMacroPathLiftCertificate.append
    {P₀ C₀ P₁ C₁ : Type*}
    [DecidableEq P₀] [DecidableEq C₀]
    [DecidableEq P₁] [DecidableEq C₁]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift P₀ C₀ P₁ C₁ R}
    (first second : ExactMacroPathLiftCertificate L)
    (hstart : second.sourceStart =
      exactReturnCarrierRun R first.sourceEdges first.sourceStart) :
    ExactMacroPathLiftCertificate L := by
  have hsource :
      ExactReturnCarrierAdmissible R (first.sourceEdges ++ second.sourceEdges)
        first.sourceStart := by
    apply exactReturnCarrierAdmissible_append R first.sourceEdges
      second.sourceEdges first.sourceStart first.sourceAdmissible
    simpa [hstart] using second.sourceAdmissible
  have htarget :
      first.targetEdges ++ second.targetEdges ∈
        L.liftSourceWord (first.sourceEdges ++ second.sourceEdges) := by
    apply (mem_liftSourceWord_append_iff L first.sourceEdges
      second.sourceEdges (first.targetEdges ++ second.targetEdges)).2
    exact ⟨first.targetEdges, second.targetEdges, first.targetIsLift,
      second.targetIsLift, rfl⟩
  have htargetStart : L.stateMap second.sourceStart =
      exactReturnCarrierRun R first.targetEdges (L.stateMap first.sourceStart) := by
    rw [hstart, ← first.endpointIntertwines]
  have htargetAdmissible :
      ExactReturnCarrierAdmissible R (first.targetEdges ++ second.targetEdges)
        (L.stateMap first.sourceStart) := by
    apply exactReturnCarrierAdmissible_append R first.targetEdges
      second.targetEdges (L.stateMap first.sourceStart)
      first.targetAdmissible
    simpa [htargetStart] using second.targetAdmissible
  exact
    { sourceStart := first.sourceStart
      sourceEdges := first.sourceEdges ++ second.sourceEdges
      targetEdges := first.targetEdges ++ second.targetEdges
      sourceAdmissible := hsource
      targetIsLift := htarget
      targetAdmissible := htargetAdmissible
      endpointIntertwines := by
        rw [exactReturnCarrierRun_append, first.endpointIntertwines,
          ← hstart, second.endpointIntertwines]
        have hsrun : exactReturnCarrierRun R second.sourceEdges
            second.sourceStart =
            exactReturnCarrierRun R
              (first.sourceEdges ++ second.sourceEdges) first.sourceStart := by
          simpa [hstart] using
            (exactReturnCarrierRun_append R first.sourceEdges
              second.sourceEdges first.sourceStart).symm
        exact congrArg L.stateMap hsrun }

/-- Constructive existence of a target path for every source word.  The proof
uses the nonempty finite relational fibres recursively and therefore exposes
an actual target witness without classical choice. -/
theorem liftSourceWord_exists
    {P₀ C₀ P₁ C₁ : Type*}
    [DecidableEq P₀] [DecidableEq C₀]
    [DecidableEq P₁] [DecidableEq C₁]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift P₀ C₀ P₁ C₁ R) :
    ∀ sourceEdges, ∃ targetEdges, targetEdges ∈ L.liftSourceWord sourceEdges := by
  intro sourceEdges
  induction sourceEdges with
  | nil => exact ⟨[], by simp⟩
  | cons e es ih =>
      cases hwords : L.edgeWords e with
      | nil => exact False.elim (L.edgeWords_nonempty e hwords)
      | cons block blocks =>
          rcases ih with ⟨rest, hrest⟩
          refine ⟨block ++ rest, ?_⟩
          simp only [liftSourceWord, List.mem_flatMap, List.mem_map]
          refine ⟨block, ?_, rest, hrest, rfl⟩
          simp [hwords]

/-- The preceding target witness can be packaged immediately as a certified
macro-path lift, retaining its exact endpoint intertwining proof. -/
theorem exists_certifiedMacroPathLift
    {P₀ C₀ P₁ C₁ : Type*}
    [DecidableEq P₀] [DecidableEq C₀]
    [DecidableEq P₁] [DecidableEq C₁]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift P₀ C₀ P₁ C₁ R)
    (sourceStart : ExactReturnCarrierState P₀ C₀ R)
    (sourceEdges : List (ExactReturnCarrierEdge P₀ C₀ R))
    (hadm : ExactReturnCarrierAdmissible R sourceEdges sourceStart) :
    ∃ targetEdges, ∃ c : ExactMacroPathLiftCertificate L,
      c.targetEdges = targetEdges := by
  rcases liftSourceWord_exists L sourceEdges with ⟨targetEdges, htarget⟩
  refine ⟨targetEdges,
    certifyMacroPathLift L sourceStart sourceEdges targetEdges hadm htarget, rfl⟩

/-- Extend a certified macro path by an admissible source suffix.  The finite
relational fibre supplies the suffix target, while the certified append
operation supplies the combined endpoint proof. -/
theorem exists_certifiedMacroPathLift_append
    {P₀ C₀ P₁ C₁ : Type*}
    [DecidableEq P₀] [DecidableEq C₀]
    [DecidableEq P₁] [DecidableEq C₁]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift P₀ C₀ P₁ C₁ R}
    (first : ExactMacroPathLiftCertificate L)
    (sourceSuffix : List (ExactReturnCarrierEdge P₀ C₀ R))
    (hsuffix : ExactReturnCarrierAdmissible R sourceSuffix
      (exactReturnCarrierRun R first.sourceEdges first.sourceStart)) :
    ∃ targetSuffix, ∃ c : ExactMacroPathLiftCertificate L,
      c.targetEdges = first.targetEdges ++ targetSuffix := by
  rcases liftSourceWord_exists L sourceSuffix with ⟨targetSuffix, htarget⟩
  let second : ExactMacroPathLiftCertificate L :=
    certifyMacroPathLift L
      (exactReturnCarrierRun R first.sourceEdges first.sourceStart)
      sourceSuffix targetSuffix hsuffix htarget
  have hstart : second.sourceStart =
      exactReturnCarrierRun R first.sourceEdges first.sourceStart := by
    simp [second, certifyMacroPathLift]
  refine ⟨targetSuffix, first.append second hstart, ?_⟩
  rfl

/-- Component-level path-lift incidence.  This records *all* target recurrent
components met by certified macro path endpoints; one-to-many images are
retained and no size-based dominance choice is made. -/
def certifiedTargetComponents
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  targetComponents.filter (fun component =>
    certs.any (fun c =>
      decide (exactReturnCarrierRun R c.targetEdges (L.stateMap c.sourceStart) ∈ component)))

end ExactReturnCarrierMacroLift

end FiniteAdelicCarrier.Executable
end Foundations


/-! ## Promoted development: recurrent-component macro-lift witnesses

Round 147 established whole-word intertwining for relation-valued macro lifts.
This block makes that theorem consumable by recurrent-core analysis.  Component
transport is witnessed by actual certified paths, not inferred from component
size, and one source component may meet any finite number of target components.
Left/right/defect/return transport remains attached to each individual witness.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

/-- Source endpoint of a certified macro lift. -/
def ExactMacroPathLiftCertificate.sourceEnd
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L) :
    ExactReturnCarrierState SrcPhase SrcContact R :=
  exactReturnCarrierRun R c.sourceEdges c.sourceStart

/-- Target start of a certified macro lift. -/
def ExactMacroPathLiftCertificate.targetStart
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L) :
    ExactReturnCarrierState TgtPhase TgtContact R :=
  L.stateMap c.sourceStart

/-- Target endpoint of a certified macro lift. -/
def ExactMacroPathLiftCertificate.targetEnd
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L) :
    ExactReturnCarrierState TgtPhase TgtContact R :=
  exactReturnCarrierRun R c.targetEdges c.targetStart

/-- Endpoint intertwining in accessor form. -/
theorem ExactMacroPathLiftCertificate.targetEnd_eq_stateMap_sourceEnd
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L) :
    c.targetEnd = L.stateMap c.sourceEnd := by
  exact c.endpointIntertwines

/-- A closed source return lifts to a closed target return.  This is the basic
recurrent-loop transport theorem; no statement is made that the target loop is
unique or that distinct source loops land in the same target component. -/
theorem ExactMacroPathLiftCertificate.target_closed_of_source_closed
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L)
    (hclosed : c.sourceEnd = c.sourceStart) :
    c.targetEnd = c.targetStart := by
  rw [c.targetEnd_eq_stateMap_sourceEnd, hclosed]
  rfl

/-- A certified recurrent-component witness.  Both endpoints are retained on
both sides because SCC/core membership is a path property here; a single mapped
state is insufficient to distinguish splitting, transient collars, or parallel
transport channels. -/
structure ExactMacroComponentWitness
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  path : ExactMacroPathLiftCertificate L
  sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R)
  targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)
  sourceStart_mem : path.sourceStart ∈ sourceComponent
  sourceEnd_mem : path.sourceEnd ∈ sourceComponent
  targetStart_mem : path.targetStart ∈ targetComponent
  targetEnd_mem : path.targetEnd ∈ targetComponent

/-- The exact asymmetric transport signature carried by a component witness. -/
def ExactMacroComponentWitness.transport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactMacroComponentWitness L) : ExactMacroTransportSignature R :=
  w.path.transport

/-- Decide whether a certified path witnesses transport between the supplied
source and target components.  This is intentionally relation-valued: many
paths may witness the same pair and one source component may witness many target
components. -/
def pathWitnessesComponentPair
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L)
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)) : Bool :=
  decide (c.sourceStart ∈ sourceComponent) &&
  decide (c.sourceEnd ∈ sourceComponent) &&
  decide (c.targetStart ∈ targetComponent) &&
  decide (c.targetEnd ∈ targetComponent)

/-- All certified paths witnessing one source/target component pair. -/
def componentPairCertificates
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    List (ExactMacroPathLiftCertificate L) :=
  certs.filter (fun c =>
    pathWitnessesComponentPair c sourceComponent targetComponent)

/-- Relation-valued target-component image of a source component, witnessed by
complete certified macro paths.  This is the executable object to compare with
Anzai--Kin/power-lift component splitting. -/
def certifiedComponentTargets
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  targetComponents.filter (fun targetComponent =>
    (componentPairCertificates certs sourceComponent targetComponent).isEmpty = false)

/-- A compact component-transport row that does not collapse source splitting.
`targetCounts` records the sizes of every target component actually witnessed;
`witnessCounts` records how many certified path channels realize each image. -/
structure CertifiedComponentTransportRow where
  sourceSize : Nat
  targetSizes : List Nat
  witnessCounts : List Nat
  deriving Repr, DecidableEq

/-- Build the compact transport row for one source component. -/
def certifiedComponentTransportRow
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    CertifiedComponentTransportRow :=
  let targets := certifiedComponentTargets certs sourceComponent targetComponents
  { sourceSize := sourceComponent.length
    targetSizes := targets.map List.length
    witnessCounts := targets.map (fun targetComponent =>
      (componentPairCertificates certs sourceComponent targetComponent).length) }

/-- Transport rows for every supplied source recurrent component. -/
def certifiedComponentTransportRows
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (sourceComponents : List
      (List (ExactReturnCarrierState SrcPhase SrcContact R)))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    List CertifiedComponentTransportRow :=
  sourceComponents.map (fun sourceComponent =>
    certifiedComponentTransportRow certs sourceComponent targetComponents)

/-- Closed certified source loops, retaining every parallel target macro word.
These are the direct inputs for exact holonomy and local-place audits on a
recurrent component. -/
def closedMacroPathCertificates
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L)) :
    List (ExactMacroPathLiftCertificate L) :=
  certs.filter (fun c => decide (c.sourceEnd = c.sourceStart))

/-- Exact asymmetric transport signatures of all closed lifted channels. -/
def closedMacroTransportSignatures
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L)) :
    List (ExactMacroTransportSignature R) :=
  (closedMacroPathCertificates certs).map ExactMacroPathLiftCertificate.transport

end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations


/-! ## Promoted development: adelic fingerprints of certified macro component lifts

Round 148 made recurrent-component transport path-witnessed and relation-valued.
This block attaches every arithmetic realization to the *same* certified target
macro word.  No local place, rational coordinate window, or left/right channel
is allowed to become an independent state.  The exact integral signature remains
authoritative and all observations below are derived from it.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

/-- Finite adelic observation of one exact macro transport signature.  All four
channels are retained independently because the project history gives no
symmetry principle identifying left, right, defect, and return transport. -/
@[ext] structure FiniteAdelicMacroTransportObservation (R : ExactPowerBasisRing) where
  exact : ExactMacroTransportSignature R
  qLeft : QCoordinateState R.rank
  qRight : QCoordinateState R.rank
  qDefect : QCoordinateState R.rank
  qReturn : QCoordinateState R.rank
  localLeft : List (List ZVector)
  localRight : List (List ZVector)
  localDefect : List (List ZVector)
  localReturn : List (List ZVector)


/-- One recurrent-component lift witness together with its complete adelic
transport fingerprint.  Component sizes are metadata only; no dominance order
is inferred from them. -/
structure FiniteAdelicComponentLiftObservation
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  sourceSize : Nat
  targetSize : Nat
  sourceStart : ExactReturnCarrierState SrcPhase SrcContact R
  sourceEnd : ExactReturnCarrierState SrcPhase SrcContact R
  targetStart : ExactReturnCarrierState TgtPhase TgtContact R
  targetEnd : ExactReturnCarrierState TgtPhase TgtContact R
  sourceClosed : Bool
  targetClosed : Bool
  transport : FiniteAdelicMacroTransportObservation R


/-- Compact visibility profile for one adelic macro observation.  Each Boolean
is computed independently so asymmetry between channels and places remains
observable instead of being quotiented away. -/
structure MacroAdelicVisibilityRow where
  leftVisible : Bool
  rightVisible : Bool
  defectVisible : Bool
  returnVisible : Bool
  deriving Repr, DecidableEq

/-- A local trace is visible when at least one residue vector is nonzero after
rank normalization. -/
def macroLocalTraceVisibleB (rank : Nat) (xs : List (List ZVector)) : Bool :=
  xs.any (fun place => place.any (fun x => decide (znormalize rank x ≠ zzero rank)))

/-- Visibility profile of all four exact channels in the selected finite-place
window. -/
def FiniteAdelicMacroTransportObservation.visibility
    {R : ExactPowerBasisRing}
    (o : FiniteAdelicMacroTransportObservation R) : MacroAdelicVisibilityRow where
  leftVisible := macroLocalTraceVisibleB R.rank o.localLeft
  rightVisible := macroLocalTraceVisibleB R.rank o.localRight
  defectVisible := macroLocalTraceVisibleB R.rank o.localDefect
  returnVisible := macroLocalTraceVisibleB R.rank o.localReturn


end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations

/-! ## Promoted all-level return-carrier naturality and ancestry atlases

Promoted from the green KS development through round 165.  These interfaces
separate bounded replay from all-level naturality, retain exact recurrent
ancestry witnesses, and certify coherence between finite component relations
and their constructive transport entries.
-/

/-! ## Round 152 experiment: bounded versus all-level macro-lift naturality

GMCF's older certificate layer is useful here as a warning, not a dependency:
a finite successful replay is only bounded evidence.  The constructive Barge
machine therefore keeps two different objects.  A bounded audit records which
closed source returns have already been witnessed by exact macro-path
certificates.  An all-level naturality contract is stronger: it produces a
certified target lift for every exact closed source return.

Nothing in this block imports or depends on GMCF.  The source of truth remains
the promoted exact return carrier and macro-lift machinery.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

/-- One exact closed source return, expressed entirely in the authoritative
return-carrier state.  This is the unit on which a genuine all-level lift must
act; a bounded path census is only a finite list of such returns. -/
structure ExactClosedSourceReturn
    {Phase Contact : Type*}
    [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R) where
  seed : ExactReturnCarrierState Phase Contact R
  edges : List (ExactReturnCarrierEdge Phase Contact R)
  edges_mem : ∀ e, e ∈ edges → e ∈ P.edges
  admissible : ExactReturnCarrierAdmissible R edges seed
  closed : exactReturnCarrierRun R edges seed = seed

/-- A certified macro path matches a closed source return when it starts at the
same exact state and carries exactly the same source edge word. -/
def certificateMatchesClosedSourceReturn
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (c : ExactMacroPathLiftCertificate L)
    (q : ExactClosedSourceReturn L.source) : Bool :=
  decide (c.sourceStart = q.seed) && decide (c.sourceEdges = q.edges)

/-- Does the current finite certificate census cover this exact closed source
return?  This is explicitly a bounded observation, not an all-level theorem. -/
def boundedClosedSourceReturnCovered
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (q : ExactClosedSourceReturn L.source) : Bool :=
  certs.any (fun c => certificateMatchesClosedSourceReturn c q)

/-- Stronger bounded diagnostic: among matching certificates, does the target
actually close?  For valid certificates this should agree with the promoted
path theorem; keeping the executable Boolean is useful when dumping large
finite rooms. -/
def boundedClosedSourceReturnHasClosedTarget
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (q : ExactClosedSourceReturn L.source) : Bool :=
  certs.any (fun c =>
    certificateMatchesClosedSourceReturn c q &&
      decide (c.targetEnd = c.targetStart))

/-- Whole-window bounded naturality audit.  `covered` and `targetClosed` are
kept separately: finite coverage and correct lifted closure are different
questions, and neither is promoted merely because the current window happens
to pass. -/
structure BoundedMacroLiftNaturalityAudit where
  queryCount : Nat
  coveredCount : Nat
  targetClosedCount : Nat
  uncoveredCount : Nat
  deriving Repr, DecidableEq

/-- Audit a supplied finite family of exact closed source returns. -/
def boundedMacroLiftNaturalityAudit
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (certs : List (ExactMacroPathLiftCertificate L))
    (queries : List (ExactClosedSourceReturn L.source)) :
    BoundedMacroLiftNaturalityAudit :=
  let covered := queries.countP (boundedClosedSourceReturnCovered certs)
  let targetClosed := queries.countP (boundedClosedSourceReturnHasClosedTarget certs)
  { queryCount := queries.length
    coveredCount := covered
    targetClosedCount := targetClosed
    uncoveredCount := queries.length - covered }

/-- The actual promotion contract: every exact closed source return has a
certified macro lift with exactly the same source seed and source word.  Unlike
a finite audit, this object is quantified over the complete exact carrier.
It is intentionally witness-producing rather than merely propositional. -/
structure AllLevelMacroLiftNaturality
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  liftClosedReturn :
    (q : ExactClosedSourceReturn L.source) → ExactMacroPathLiftCertificate L
  sourceStart_eq : ∀ q, (liftClosedReturn q).sourceStart = q.seed
  sourceEdges_eq : ∀ q, (liftClosedReturn q).sourceEdges = q.edges

namespace AllLevelMacroLiftNaturality

/-- Under genuine all-level naturality, every exact closed source return lifts
to a closed target return.  This is the theorem that bounded audits are only
sampling. -/
theorem targetClosed
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (N : AllLevelMacroLiftNaturality L)
    (q : ExactClosedSourceReturn L.source) :
    (N.liftClosedReturn q).targetEnd = (N.liftClosedReturn q).targetStart := by
  apply ExactMacroPathLiftCertificate.target_closed_of_source_closed
  unfold ExactMacroPathLiftCertificate.sourceEnd
  rw [N.sourceEdges_eq q, N.sourceStart_eq q, q.closed]

/-- Exact asymmetric transport attached to the canonical all-level lift of one
closed source return. -/
def exactTransport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (N : AllLevelMacroLiftNaturality L)
    (q : ExactClosedSourceReturn L.source) : ExactMacroTransportSignature R :=
  (N.liftClosedReturn q).transport


end AllLevelMacroLiftNaturality

/-- Side-by-side record for a bounded audit and an optional promoted theorem
object.  The option is deliberate: passing every current finite test does not
manufacture all-level naturality. -/
structure MacroLiftNaturalityStatus
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  bounded : BoundedMacroLiftNaturalityAudit
  promoted : Option (AllLevelMacroLiftNaturality L)

end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations

/-! ## Round 153 experiment: constructive recurrent ancestry

Round 152 separated bounded replay from all-level naturality.  This block makes
that promoted contract constructive at the recurrent-channel level.  An
ancestry witness retains the exact closed source return, the exact lifted target
word, the closure theorem, and every asymmetric transport channel.  No numeric
power law is assumed here: a genuine powering, collar, or Anzai--Kin adapter
must first supply the macro lift itself.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

/-- One constructive recurrent-ancestry witness through a genuine supplied
macro lift.  The target channel is not reconstructed from an SCC identifier;
it is the exact certified word produced by the all-level lift contract. -/
structure ExactRecurrentAncestryWitness
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  sourceReturn : ExactClosedSourceReturn L.source
  targetPath : ExactMacroPathLiftCertificate L
  sourceStart_eq : targetPath.sourceStart = sourceReturn.seed
  sourceEdges_eq : targetPath.sourceEdges = sourceReturn.edges
  targetClosed : targetPath.targetEnd = targetPath.targetStart

namespace AllLevelMacroLiftNaturality

/-- The canonical recurrent-ancestry witness supplied by genuine all-level
naturality.  This is stronger than a successful bounded replay: it returns the
actual exact lifted channel for an arbitrary exact closed source return. -/
def recurrentAncestryWitness
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (N : AllLevelMacroLiftNaturality L)
    (q : ExactClosedSourceReturn L.source) :
    ExactRecurrentAncestryWitness L where
  sourceReturn := q
  targetPath := N.liftClosedReturn q
  sourceStart_eq := N.sourceStart_eq q
  sourceEdges_eq := N.sourceEdges_eq q
  targetClosed := N.targetClosed q

end AllLevelMacroLiftNaturality

namespace ExactRecurrentAncestryWitness

/-- Exact asymmetric transport carried by a recurrent ancestry witness. -/
def transport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactRecurrentAncestryWitness L) : ExactMacroTransportSignature R :=
  w.targetPath.transport

/-- Faithful rational view of the same exact recurrent transport. -/
def rationalTransport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactRecurrentAncestryWitness L) :
    QCoordinateState R.rank × QCoordinateState R.rank ×
      QCoordinateState R.rank × QCoordinateState R.rank :=
  w.transport.rationalize


end ExactRecurrentAncestryWitness

/-- Component-labelled recurrent ancestry.  Membership is retained on both
ends rather than choosing a component by size.  Since the represented channels
are closed, the endpoint fields are theorem-level evidence that the same exact
loop returns inside the selected source and target recurrent components. -/
structure ExactRecurrentComponentAncestryWitness
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    (L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R) where
  ancestry : ExactRecurrentAncestryWitness L
  sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R)
  targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)
  sourceStart_mem : ancestry.targetPath.sourceStart ∈ sourceComponent
  sourceEnd_mem : ancestry.targetPath.sourceEnd ∈ sourceComponent
  targetStart_mem : ancestry.targetPath.targetStart ∈ targetComponent
  targetEnd_mem : ancestry.targetPath.targetEnd ∈ targetComponent

namespace ExactRecurrentComponentAncestryWitness

/-- Exact transport fingerprint of one component-labelled recurrent ancestor. -/
def transport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactRecurrentComponentAncestryWitness L) :
    ExactMacroTransportSignature R :=
  w.ancestry.transport


end ExactRecurrentComponentAncestryWitness

/-- Executable incidence test for an ancestry witness against supplied source
and target recurrent components.  It is relation-valued by construction: the
same source family may have witnesses in several target components. -/
def recurrentAncestryWitnessesComponentPair
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactRecurrentAncestryWitness L)
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)) : Bool :=
  decide (w.targetPath.sourceStart ∈ sourceComponent) &&
  decide (w.targetPath.sourceEnd ∈ sourceComponent) &&
  decide (w.targetPath.targetStart ∈ targetComponent) &&
  decide (w.targetPath.targetEnd ∈ targetComponent)

/-- All recurrent ancestry witnesses realizing one component pair. -/
def recurrentComponentPairAncestries
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (ws : List (ExactRecurrentAncestryWitness L))
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    List (ExactRecurrentAncestryWitness L) :=
  ws.filter (fun w =>
    recurrentAncestryWitnessesComponentPair w sourceComponent targetComponent)

/-- Relation-valued target recurrent components actually witnessed by a finite
ancestry census.  This is an observation of supplied exact witnesses, not a
claim that the census is all-level complete. -/
def recurrentAncestryTargets
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (ws : List (ExactRecurrentAncestryWitness L))
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  targetComponents.filter (fun targetComponent =>
    (recurrentComponentPairAncestries ws sourceComponent targetComponent).isEmpty = false)

/-- Compact constructive ancestry census.  Counts are kept componentwise and no
entry is called dominant merely because it has more states or more witnesses. -/
structure RecurrentAncestryComponentRow where
  sourceStateCount : Nat
  targetStateCounts : List Nat
  witnessCounts : List Nat
  deriving Repr, DecidableEq

/-- Build one componentwise ancestry row from exact recurrent witnesses. -/
def recurrentAncestryComponentRow
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (ws : List (ExactRecurrentAncestryWitness L))
    (sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (targetComponents : List
      (List (ExactReturnCarrierState TgtPhase TgtContact R))) :
    RecurrentAncestryComponentRow :=
  let targets := recurrentAncestryTargets ws sourceComponent targetComponents
  { sourceStateCount := sourceComponent.length
    targetStateCounts := targets.map List.length
    witnessCounts := targets.map (fun targetComponent =>
      (recurrentComponentPairAncestries ws sourceComponent targetComponent).length) }

end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations

/-! ## Round 159 experiment: all-level recurrent-component atlases

The previous rounds separated finite ancestry censuses from genuine all-level
naturality.  This block closes that gap at the *component relation* level.  An
atlas supplies finite source and target recurrent-core families together with a
relation table, and proves that the table is sound and complete for the
canonical lifted closed returns supplied by `AllLevelMacroLiftNaturality`.

This is intentionally stronger than a bounded SCC census.  In particular, a
target component absent from the represented-target list is now provably not
hit by any canonical lifted closed source return covered by the atlas.  We call
such a target `ancestryFree` rather than automatically calling it a new core:
core birth is a geometric statement, whereas ancestry-freeness is exactly what
this interface certifies.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

/-- A finite recurrent-component relation whose soundness and completeness are
proved against a genuine all-level macro-lift naturality witness.  Component
families are allowed to overlap; no partition, cardinality dominance, or fixed
generator alphabet is assumed. -/
structure AllLevelRecurrentComponentAtlas
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (N : AllLevelMacroLiftNaturality L) where
  sourceComponents : List (List (ExactReturnCarrierState SrcPhase SrcContact R))
  targetComponents : List (List (ExactReturnCarrierState TgtPhase TgtContact R))
  relationPairs : List
    ((List (ExactReturnCarrierState SrcPhase SrcContact R)) ×
      (List (ExactReturnCarrierState TgtPhase TgtContact R)))
  sourceCover : ∀ q : ExactClosedSourceReturn L.source,
    ∃ source ∈ sourceComponents, q.seed ∈ source
  targetCover : ∀ q : ExactClosedSourceReturn L.source,
    ∃ target ∈ targetComponents, (N.liftClosedReturn q).targetStart ∈ target
  relationSound : ∀ p ∈ relationPairs,
    ∃ q : ExactClosedSourceReturn L.source,
      q.seed ∈ p.1 ∧ (N.liftClosedReturn q).targetStart ∈ p.2
  relationComplete : ∀ (q : ExactClosedSourceReturn L.source) source target,
    source ∈ sourceComponents →
    target ∈ targetComponents →
    q.seed ∈ source →
    (N.liftClosedReturn q).targetStart ∈ target →
    (source, target) ∈ relationPairs

namespace AllLevelRecurrentComponentAtlas

/-- Distinct target components represented by the all-level relation table. -/
def representedTargets
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  (A.relationPairs.map Prod.snd).eraseDups

/-- Distinct source components represented by the all-level relation table. -/
def representedSources
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) :
    List (List (ExactReturnCarrierState SrcPhase SrcContact R)) :=
  (A.relationPairs.map Prod.fst).eraseDups

/-- All all-level target components related to one source core. -/
def targetsForSource
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R)) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  (((A.relationPairs.filter (fun p => decide (p.1 = source))).map Prod.snd)).eraseDups

/-- All all-level source components related to one target core. -/
def sourcesForTarget
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N)
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    List (List (ExactReturnCarrierState SrcPhase SrcContact R)) :=
  (((A.relationPairs.filter (fun p => decide (p.2 = target))).map Prod.fst)).eraseDups

/-- Target recurrent cores with no incoming all-level ancestry relation.  This
is stronger than the bounded `CandidateCoreBirthRow`: relation completeness
lets us prove that no canonical lifted closed source return reaches them. -/
def ancestryFreeTargets
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) :
    List (List (ExactReturnCarrierState TgtPhase TgtContact R)) :=
  A.targetComponents.filter (fun target => decide (target ∉ A.representedTargets))

/-- An ancestry-free target cannot contain the target start of any canonical
all-level lifted closed source return. -/
theorem targetStart_not_mem_of_ancestryFree
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N)
    {target : List (ExactReturnCarrierState TgtPhase TgtContact R)}
    (hTarget : target ∈ A.targetComponents)
    (hFree : target ∉ A.representedTargets)
    (q : ExactClosedSourceReturn L.source) :
    (N.liftClosedReturn q).targetStart ∉ target := by
  intro hHit
  obtain ⟨source, hSource, hSeed⟩ := A.sourceCover q
  have hPair : (source, target) ∈ A.relationPairs :=
    A.relationComplete q source target hSource hTarget hSeed hHit
  have hMap : target ∈ A.relationPairs.map Prod.snd := by
    exact List.mem_map.mpr ⟨(source, target), hPair, rfl⟩
  have hRepresented : target ∈ A.representedTargets := by
    simpa [representedTargets] using hMap
  exact hFree hRepresented

/-- Every relation-table pair is realized by an actual constructive recurrent
ancestry witness. -/
theorem relationPair_has_recurrentAncestry
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N)
    {source : List (ExactReturnCarrierState SrcPhase SrcContact R)}
    {target : List (ExactReturnCarrierState TgtPhase TgtContact R)}
    (hPair : (source, target) ∈ A.relationPairs) :
    ∃ w : ExactRecurrentAncestryWitness L,
      w.targetPath.sourceStart ∈ source ∧ w.targetPath.targetStart ∈ target := by
  obtain ⟨q, hSource, hTarget⟩ := A.relationSound (source, target) hPair
  refine ⟨N.recurrentAncestryWitness q, ?_, ?_⟩
  · simpa [AllLevelMacroLiftNaturality.recurrentAncestryWitness,
      N.sourceStart_eq q] using hSource
  · simpa [AllLevelMacroLiftNaturality.recurrentAncestryWitness] using hTarget

/-- All-level core-evolution classification.  `ancestryFreeTarget` is a genuine
all-level no-ancestry result relative to the supplied atlas, unlike the bounded
candidate-birth label of round 158. -/
inductive AllLevelCoreEvolutionKind
  | inherited
  | split
  | merged
  | splitAndMerged
  | ancestryFreeTarget
  deriving Repr, DecidableEq

/-- Classify a represented pair, or identify an all-level ancestry-free target,
using the complete relation table rather than bounded witness multiplicities. -/
def evolutionKind
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    AllLevelCoreEvolutionKind :=
  if target ∉ A.representedTargets then
    .ancestryFreeTarget
  else
    let splits := (A.targetsForSource source).length > 1
    let merges := (A.sourcesForTarget target).length > 1
    if splits then
      if merges then .splitAndMerged else .split
    else
      if merges then .merged else .inherited

/-- Compact all-level atlas census.  The row reports relation multiplicities,
not component dominance. -/
structure AllLevelCoreEvolutionRow where
  sourceStateCount : Nat
  targetStateCount : Nat
  sourceTargetMultiplicity : Nat
  targetSourceMultiplicity : Nat
  kind : AllLevelCoreEvolutionKind
  deriving Repr, DecidableEq

/-- One exact relation-table census row. -/
def evolutionRow
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    AllLevelCoreEvolutionRow :=
  { sourceStateCount := source.length
    targetStateCount := target.length
    sourceTargetMultiplicity := (A.targetsForSource source).length
    targetSourceMultiplicity := (A.sourcesForTarget target).length
    kind := A.evolutionKind source target }

/-- Rows for every represented all-level component relation. -/
def representedEvolutionRows
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) :
    List AllLevelCoreEvolutionRow :=
  A.relationPairs.map (fun p => A.evolutionRow p.1 p.2)

/-- Rows for target cores proved ancestry-free by the all-level atlas. -/
def ancestryFreeEvolutionRows
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) :
    List AllLevelCoreEvolutionRow :=
  A.ancestryFreeTargets.map (fun target =>
    { sourceStateCount := 0
      targetStateCount := target.length
      sourceTargetMultiplicity := 0
      targetSourceMultiplicity := 0
      kind := .ancestryFreeTarget })

end AllLevelRecurrentComponentAtlas
end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations

/-! ## Round 160 experiment: all-level generator and transport ancestry

Round 159 upgraded bounded component incidence to a genuine all-level recurrent
component atlas.  This block refines that theorem-level relation by retaining
what the constructive carrier actually transports.  Every entry records the
source and lifted-target oriented generator alphabets together with the exact
left/right/defect/return macro transport.  Finite-adelic data remain derived
observations of that exact witness; no component size, Q/R/S enumeration, or
left/right symmetry is used as a proxy for ancestry.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

/-- Discover the orientation-sensitive edge generators occurring in one exact
edge word.  This is deliberately word-local: a recurrent channel need not use
every generator present in the ambient presentation. -/
def edgeWordGeneratorAlphabet
    {Phase Contact : Type*}
    {R : ExactPowerBasisRing}
    (edges : List (ExactReturnCarrierEdge Phase Contact R)) :
    List (ExactOrientedTransportGenerator R) :=
  (edges.map ExactOrientedTransportGenerator.ofEdge).eraseDups

/-- Source-side generator alphabet used by one constructive recurrent ancestry
witness. -/
def ExactRecurrentAncestryWitness.sourceGeneratorAlphabet
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactRecurrentAncestryWitness L) :
    List (ExactOrientedTransportGenerator R) :=
  edgeWordGeneratorAlphabet w.sourceReturn.edges

/-- Target-side generator alphabet actually used by the lifted recurrent
channel.  No attempt is made to identify it with the source alphabet. -/
def ExactRecurrentAncestryWitness.targetGeneratorAlphabet
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (w : ExactRecurrentAncestryWitness L) :
    List (ExactOrientedTransportGenerator R) :=
  edgeWordGeneratorAlphabet w.targetPath.targetEdges

/-- One theorem-level recurrent relation entry with its full constructive
transport payload.  Component incidence, source generators, target generators,
and exact macro transport are kept separately. -/
structure AllLevelTransportAncestryEntry
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    (R : ExactPowerBasisRing) where
  sourceComponent : List (ExactReturnCarrierState SrcPhase SrcContact R)
  targetComponent : List (ExactReturnCarrierState TgtPhase TgtContact R)
  sourceGenerators : List (ExactOrientedTransportGenerator R)
  targetGenerators : List (ExactOrientedTransportGenerator R)
  transport : ExactMacroTransportSignature R

/-- The all-level recurrent-component atlas refined by exact transport and
word-local oriented generator data.  `entrySound` prevents fabricated labels;
`entryComplete` says every canonical lifted closed source return is represented
by one of the finite entries compatible with its source/target cores. -/
structure AllLevelTransportAncestryAtlas
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) where
  entries : List (AllLevelTransportAncestryEntry
    (SrcPhase := SrcPhase) (SrcContact := SrcContact)
    (TgtPhase := TgtPhase) (TgtContact := TgtContact) R)
  entrySound : ∀ entry, entry ∈ entries →
    ∃ q : ExactClosedSourceReturn L.source,
      q.seed ∈ entry.sourceComponent ∧
      (N.liftClosedReturn q).targetStart ∈ entry.targetComponent ∧
      edgeWordGeneratorAlphabet q.edges = entry.sourceGenerators ∧
      edgeWordGeneratorAlphabet (N.liftClosedReturn q).targetEdges =
        entry.targetGenerators ∧
      N.exactTransport q = entry.transport
  entryComplete : ∀ q : ExactClosedSourceReturn L.source,
    ∀ source target,
      source ∈ A.sourceComponents →
      target ∈ A.targetComponents →
      q.seed ∈ source →
      (N.liftClosedReturn q).targetStart ∈ target →
      ∃ entry,
        entry ∈ entries ∧
        entry.sourceComponent = source ∧
        entry.targetComponent = target ∧
        entry.sourceGenerators = edgeWordGeneratorAlphabet q.edges ∧
        entry.targetGenerators =
          edgeWordGeneratorAlphabet (N.liftClosedReturn q).targetEdges ∧
        entry.transport = N.exactTransport q

namespace AllLevelTransportAncestryAtlas

/-- Entries attached to one all-level source recurrent core. -/
def entriesForSource
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R)) :
    List (AllLevelTransportAncestryEntry
      (SrcPhase := SrcPhase) (SrcContact := SrcContact)
      (TgtPhase := TgtPhase) (TgtContact := TgtContact) R) :=
  T.entries.filter (fun entry => decide (entry.sourceComponent = source))

/-- Entries attached to one all-level target recurrent core. -/
def entriesForTarget
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    List (AllLevelTransportAncestryEntry
      (SrcPhase := SrcPhase) (SrcContact := SrcContact)
      (TgtPhase := TgtPhase) (TgtContact := TgtContact) R) :=
  T.entries.filter (fun entry => decide (entry.targetComponent = target))

/-- Distinct exact transport classes represented above one all-level source
core.  Parallel channels with equal exact transport collapse only here; the
atlas itself retains every entry. -/
def transportsForSource
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R)) :
    List (ExactMacroTransportSignature R) :=
  ((T.entriesForSource source).map (fun entry => entry.transport)).eraseDups

/-- Distinct exact transport classes represented into one all-level target
core. -/
def transportsForTarget
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    List (ExactMacroTransportSignature R) :=
  ((T.entriesForTarget target).map (fun entry => entry.transport)).eraseDups

/-- Distinct source-side oriented generator alphabets represented above one
source core.  The outer list is itself a class list: different recurrent words
may use genuinely different subsets of the ambient generator family. -/
def sourceGeneratorClasses
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R)) :
    List (List (ExactOrientedTransportGenerator R)) :=
  ((T.entriesForSource source).map (fun entry => entry.sourceGenerators)).eraseDups

/-- Distinct target-side oriented generator alphabets represented into one
target core. -/
def targetGeneratorClasses
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    List (List (ExactOrientedTransportGenerator R)) :=
  ((T.entriesForTarget target).map (fun entry => entry.targetGenerators)).eraseDups


/-- Transport/generator census for one represented all-level component pair.
This is descriptive data only: no field is interpreted as a dominance score. -/
structure AllLevelTransportAncestryRow where
  sourceStateCount : Nat
  targetStateCount : Nat
  entryCount : Nat
  exactTransportClassCount : Nat
  sourceGeneratorClassCount : Nat
  targetGeneratorClassCount : Nat
  deriving Repr, DecidableEq

/-- Census one all-level component pair from the exact ancestry entries. -/
def ancestryRow
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R))
    (target : List (ExactReturnCarrierState TgtPhase TgtContact R)) :
    AllLevelTransportAncestryRow :=
  let pairEntries := T.entries.filter (fun entry =>
    decide (entry.sourceComponent = source ∧ entry.targetComponent = target))
  { sourceStateCount := source.length
    targetStateCount := target.length
    entryCount := pairEntries.length
    exactTransportClassCount :=
      (pairEntries.map (fun entry => entry.transport)).eraseDups.length
    sourceGeneratorClassCount :=
      (pairEntries.map (fun entry => entry.sourceGenerators)).eraseDups.length
    targetGeneratorClassCount :=
      (pairEntries.map (fun entry => entry.targetGenerators)).eraseDups.length }

/-- Every relation-table pair of the underlying all-level component atlas has
at least one exact transport/generator entry. -/
theorem relationPair_has_transportEntry
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    {source : List (ExactReturnCarrierState SrcPhase SrcContact R)}
    {target : List (ExactReturnCarrierState TgtPhase TgtContact R)}
    (hPair : (source, target) ∈ A.relationPairs)
    (hSourceComponent : source ∈ A.sourceComponents)
    (hTargetComponent : target ∈ A.targetComponents) :
    ∃ entry,
      entry ∈ T.entries ∧
      entry.sourceComponent = source ∧
      entry.targetComponent = target := by
  obtain ⟨q, hSource, hTarget⟩ := A.relationSound (source, target) hPair
  obtain ⟨entry, hEntry, hs, ht, -, -, -⟩ :=
    T.entryComplete q source target
      hSourceComponent hTargetComponent hSource hTarget
  exact ⟨entry, hEntry, hs, ht⟩

end AllLevelTransportAncestryAtlas
end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations

/-! ## Round 164 experiment: well-formed all-level ancestry atlases

Round 163 made explicit that relation soundness does not by itself say that the
components named by an arbitrary relation-table pair belong to the declared
finite source/target component families.  This block records that missing
finite-family invariant explicitly and then upgrades the transport atlas with
matching entry-family invariants.  Under those hypotheses the abstract
relation table and the constructive transport-entry table coincide exactly.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable
namespace ExactReturnCarrierMacroLift

namespace AllLevelRecurrentComponentAtlas

/-- Finite-family well-formedness for an all-level recurrent-component atlas.
This is deliberately independent of `relationSound`/`relationComplete`: those
fields describe recurrence semantics, while these fields say that the finite
relation table actually ranges over the declared finite component families. -/
structure WellFormed
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    (A : AllLevelRecurrentComponentAtlas N) : Prop where
  relationSourceMem : ∀ p ∈ A.relationPairs, p.1 ∈ A.sourceComponents
  relationTargetMem : ∀ p ∈ A.relationPairs, p.2 ∈ A.targetComponents

/-- Every represented source component of a well-formed atlas belongs to its
explicit source-component family. -/
theorem representedSource_mem
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (W : WellFormed A)
    {source : List (ExactReturnCarrierState SrcPhase SrcContact R)}
    (hsource : source ∈ A.representedSources) :
    source ∈ A.sourceComponents := by
  simp only [representedSources, List.mem_eraseDups, List.mem_map] at hsource
  obtain ⟨p, hp, rfl⟩ := hsource
  exact W.relationSourceMem p hp

/-- Every represented target component of a well-formed atlas belongs to its
explicit target-component family. -/
theorem representedTarget_mem
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (W : WellFormed A)
    {target : List (ExactReturnCarrierState TgtPhase TgtContact R)}
    (htarget : target ∈ A.representedTargets) :
    target ∈ A.targetComponents := by
  simp only [representedTargets, List.mem_eraseDups, List.mem_map] at htarget
  obtain ⟨p, hp, rfl⟩ := htarget
  exact W.relationTargetMem p hp

end AllLevelRecurrentComponentAtlas

namespace AllLevelTransportAncestryAtlas

/-- Well-formedness for the constructive transport refinement of an all-level
component atlas.  Besides requiring the underlying relation table to stay in
its declared component families, every constructive transport entry must name
components from those same families. -/
structure WellFormed
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A) : Prop where
  componentAtlas : AllLevelRecurrentComponentAtlas.WellFormed A
  entrySourceMem : ∀ entry ∈ T.entries,
    entry.sourceComponent ∈ A.sourceComponents
  entryTargetMem : ∀ entry ∈ T.entries,
    entry.targetComponent ∈ A.targetComponents

/-- Under transport-atlas well-formedness, every constructive transport entry
really is a relation-table pair of the underlying all-level component atlas. -/
theorem entry_relationPair
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    {T : AllLevelTransportAncestryAtlas A}
    (W : WellFormed T)
    {entry : AllLevelTransportAncestryEntry
      (SrcPhase := SrcPhase) (SrcContact := SrcContact)
      (TgtPhase := TgtPhase) (TgtContact := TgtContact) R}
    (hentry : entry ∈ T.entries) :
    (entry.sourceComponent, entry.targetComponent) ∈ A.relationPairs := by
  obtain ⟨q, hSource, hTarget, -, -, -⟩ := T.entrySound entry hentry
  exact A.relationComplete q entry.sourceComponent entry.targetComponent
    (W.entrySourceMem entry hentry) (W.entryTargetMem entry hentry)
    hSource hTarget

/-- A well-formed relation-table pair automatically has a constructive exact
transport/generator entry; the component-membership side conditions are now
internal to the certificate. -/
theorem relationPair_has_transportEntry'
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    {T : AllLevelTransportAncestryAtlas A}
    (W : WellFormed T)
    {source : List (ExactReturnCarrierState SrcPhase SrcContact R)}
    {target : List (ExactReturnCarrierState TgtPhase TgtContact R)}
    (hPair : (source, target) ∈ A.relationPairs) :
    ∃ entry,
      entry ∈ T.entries ∧
      entry.sourceComponent = source ∧
      entry.targetComponent = target := by
  exact T.relationPair_has_transportEntry hPair
    (W.componentAtlas.relationSourceMem (source, target) hPair)
    (W.componentAtlas.relationTargetMem (source, target) hPair)

/-- Under the explicit finite-family invariants, the relation table is exactly
its constructive transport-entry projection.  This is the finite atlas
coherence statement needed before the transport refinement can be considered
for promotion. -/
theorem relationPair_iff_transportEntry
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    {T : AllLevelTransportAncestryAtlas A}
    (W : WellFormed T)
    {source : List (ExactReturnCarrierState SrcPhase SrcContact R)}
    {target : List (ExactReturnCarrierState TgtPhase TgtContact R)} :
    (source, target) ∈ A.relationPairs ↔
      ∃ entry,
        entry ∈ T.entries ∧
        entry.sourceComponent = source ∧
        entry.targetComponent = target := by
  constructor
  · intro hPair
    exact relationPair_has_transportEntry' W hPair
  · rintro ⟨entry, hentry, hSource, hTarget⟩
    have hPair := entry_relationPair W hentry
    simpa [hSource, hTarget] using hPair

/-- Every constructive transport entry names a represented source component. -/
theorem entry_source_represented
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    {T : AllLevelTransportAncestryAtlas A}
    (W : WellFormed T)
    {entry : AllLevelTransportAncestryEntry
      (SrcPhase := SrcPhase) (SrcContact := SrcContact)
      (TgtPhase := TgtPhase) (TgtContact := TgtContact) R}
    (hentry : entry ∈ T.entries) :
    entry.sourceComponent ∈ A.representedSources := by
  have hPair := entry_relationPair W hentry
  simp only [AllLevelRecurrentComponentAtlas.representedSources,
    List.mem_eraseDups, List.mem_map]
  exact ⟨(entry.sourceComponent, entry.targetComponent), hPair, rfl⟩

/-- Every constructive transport entry names a represented target component. -/
theorem entry_target_represented
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    {T : AllLevelTransportAncestryAtlas A}
    (W : WellFormed T)
    {entry : AllLevelTransportAncestryEntry
      (SrcPhase := SrcPhase) (SrcContact := SrcContact)
      (TgtPhase := TgtPhase) (TgtContact := TgtContact) R}
    (hentry : entry ∈ T.entries) :
    entry.targetComponent ∈ A.representedTargets := by
  have hPair := entry_relationPair W hentry
  simp only [AllLevelRecurrentComponentAtlas.representedTargets,
    List.mem_eraseDups, List.mem_map]
  exact ⟨(entry.sourceComponent, entry.targetComponent), hPair, rfl⟩

end AllLevelTransportAncestryAtlas
end ExactReturnCarrierMacroLift
end FiniteAdelicCarrier.Executable
end Foundations
