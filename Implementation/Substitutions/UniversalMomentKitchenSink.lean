import Foundations.Substitutions.Geometry.LegalWordBounds
import Implementation.Substitutions.ParryResearchCorpus
import Implementation.Substitutions.SourceHierarchyAssembly
import Implementation.Substitutions.SourceNeighborRingAssembly
import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.RootIsolation
import Foundations.RauzyAdelic
import Foundations.CompanionCharpoly
import Foundations.Spectral.PFUniqueness
import Foundations.Spectral.VandermondeFiniteness
import Foundations.Substitutions.GreedyOrbitFinite
import Foundations.Substitutions.Laws.GreedyAdmission
import Foundations.Substitutions.PerronDataCanonicalRoot
import Foundations.Spectral.PerronData
import Foundations.Spectral.ExactQCharpoly
import Foundations.Spectral.GeneralHNF
import Foundations.Substitutions.Geometry.ExactGamma
import Foundations.Substitutions.Dynamics.ExactQCarrier
import Foundations.Substitutions.Dynamics.ReturnCut
import Foundations.FiniteAdelicCarrier.ExactPathAddress
import Implementation.Substitutions.SourcePrimaryPruning
import Implementation.Substitutions.SourceNeighborRingWeights

namespace Implementation.Substitutions

open Foundations.Substitutions.Geometry.LegalWordBounds

open Foundations.Substitutions
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.WordSubstitution
open Foundations.RootIsolation
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral

/-!
# Executable observations for the Dumont--Thomas substitution family

This file evaluates finite pieces of the universal substitution construction: incidence
moments, return differences, characteristic polynomials, prefix--suffix data, and bounded
coincidence searches.  Those computations were used to discover and test the uniform
formulas proved later in this same development.  They are observations of the exact
constructor, not substitutes for the universal theorems.

The mathematics being observed is the Dumont--Thomas/Parry substitution arithmetic and
the Barge--Kwapisz coincidence/return geometry.  Subsequent declarations in this file
replace instance-by-instance observations by formulas quantified over the relation
parameter.
-/

def boundedNatWords (depth cap : ℕ) : List (List ℕ) :=
  match depth with
  | 0 => [[]]
  | n + 1 =>
      [] :: (boundedNatWords n cap).flatMap (fun w =>
        (List.range (cap + 1)).map (fun d => d :: w))

structure UniversalParameterObservation (S : ParametricSubstitutionSchema) where
  outer : S.Outer
  law : S.LawParam outer
  source : S.SourceParam outer law
  output : UniversalQConstructorOutput S outer law source

def UniversalParameterObservation.of (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l) :
    UniversalParameterObservation S where
  outer := o
  law := l
  source := p
  output := universalQConstructorOutput.of S o l p

/-! Full visibility row over the nested parameter lists.  This is the
many-point observation object used to conjecture parameter-uniform closed
forms; it is not a second constructor. -/

structure UniversalMachineObservation (S : ParametricSubstitutionSchema) where
  point : UniversalParameterObservation S
  momentSizes : List (ℕ × ℕ)
  returnSizes : List (ℕ × ℕ)
  traceMoments : List (ℕ × ℚ)
  charpoly : Array ℚ
  coincidence : List (ℕ × Bool)
  coincidenceFirstHit : Option ℕ

def UniversalMachineObservation.of (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (momentDepth traceDepth coincidenceDepth : ℕ) :
    UniversalMachineObservation S :=
  let point := UniversalParameterObservation.of S o l p
  { point := point
    momentSizes := (List.range momentDepth).map fun n =>
      (n, (point.output.normalizedMoments n).edges.length)
    returnSizes := (List.range momentDepth).map fun n =>
      (n, (point.output.normalizedMoments n).returnDifferences.length)
    traceMoments := point.output.spectral.traceMoments traceDepth
    charpoly := point.output.spectral.charpoly
    coincidence := (List.range (coincidenceDepth + 1)).map fun n =>
      (n, point.output.coincidenceScan n)
    coincidenceFirstHit := coincidenceFirstHitWithin S o l p coincidenceDepth }

structure UniversalConclusionObservation
    (S : ParametricSubstitutionSchema) where
  point : UniversalParameterObservation S
  q : ExactScalarState ((S.at point.outer point.law).basis point.source)
  coincidenceWindow : List (ℕ × Bool)
  coincidenceFirstHit : Option ℕ
  returnEvents : List (ℕ × QCoord (S.at point.outer point.law) point.source)
  returnWitnesses : List (ℕ × List ℕ × List ℕ × ℕ × ℕ)
  gammaEvents : List (ℕ ×
    (QCoord (S.at point.outer point.law) point.source ×
      Option (Fin ((S.at point.outer point.law).alphabetLength point.source))))
  archimedeanTrace : List (ExactScalarState
    ((S.at point.outer point.law).basis point.source))
  finiteTrace : ∀ modulus : ℕ, List (Fin ((S.at point.outer point.law).alphabetLength
    point.source) → Fin (modulus + 1))

def UniversalConclusionObservation.of (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) (coincidenceDepth : ℕ) :
    UniversalConclusionObservation S where
  point := UniversalParameterObservation.of S o l p
  q := q
  coincidenceWindow := (List.range (coincidenceDepth + 1)).map fun n =>
    (n, (universalQConstructorOutput.of S o l p).coincidenceScan n)
  coincidenceFirstHit := coincidenceFirstHitWithin S o l p coincidenceDepth
  returnEvents := (List.range coincidenceDepth).flatMap fun n =>
    (pairedMomentReturnDifferences (S.at o l) p n).map fun v => (n, v)
  returnWitnesses := (List.range coincidenceDepth).flatMap fun n =>
    (pairedMomentEdges (S.at o l) p n).map fun ef =>
      (n, ef.1.prefix.map Fin.val, ef.2.prefix.map Fin.val,
        ef.1.source.val, ef.1.target.val)
  gammaEvents := (List.range coincidenceDepth).flatMap fun n =>
    (List.finRange ((S.at o l).alphabetLength p)).flatMap fun a =>
      let w := blockWord (S.at o l) p n a
      (List.range w.length).map fun k =>
        (n, (qWord (w.take k), w[k]?))
  archimedeanTrace := universalNormalizedSourcePrefixTrace S o l p q
  finiteTrace := universalFinitePlacePrefixView S o l p q

theorem UniversalConclusionObservation.gammaEvents_length
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) (depth : ℕ) :
    (UniversalConclusionObservation.of S o l p q depth).gammaEvents.length =
      ((List.range depth).map fun n =>
        ((List.finRange ((S.at o l).alphabetLength p)).map
          (fun a => (blockWord (S.at o l) p n a).length)).sum).sum := by
  simp [UniversalConclusionObservation.of,
    UniversalConclusionObservation.gammaEvents, List.length_flatten]

def universalNestedConclusionSweep (S : ParametricSubstitutionSchema)
    (outers : List S.Outer)
    (laws : ∀ o, List (S.LawParam o))
    (sources : ∀ o l, List (S.SourceParam o l))
    (states : ∀ o l p, List (ExactScalarState (S.basis o l p)))
    (coincidenceDepth : ℕ) :
    List (UniversalConclusionObservation S) :=
  outers.flatMap fun o =>
    (laws o).flatMap fun l =>
      (sources o l).flatMap fun p =>
        (states o l p).map fun q =>
          UniversalConclusionObservation.of S o l p q coincidenceDepth

def universalNestedMachineSweep (S : ParametricSubstitutionSchema)
    (outers : List S.Outer)
    (laws : ∀ o, List (S.LawParam o))
    (sources : ∀ o l, List (S.SourceParam o l))
    (momentDepth traceDepth coincidenceDepth : ℕ) :
    List (UniversalMachineObservation S) :=
  outers.flatMap fun o =>
    (laws o).flatMap fun l =>
      (sources o l).map fun p =>
        UniversalMachineObservation.of S o l p
          momentDepth traceDepth coincidenceDepth

def universalNestedSpectralSweep (S : ParametricSubstitutionSchema)
    (outers : List S.Outer)
    (laws : ∀ o, List (S.LawParam o))
    (sources : ∀ o l, List (S.SourceParam o l)) :
    List (UniversalParameterObservation S) :=
  outers.flatMap fun o =>
    (laws o).flatMap fun l =>
      (sources o l).map fun p => UniversalParameterObservation.of S o l p

def universalNestedTraceSweep (S : ParametricSubstitutionSchema)
    (outers : List S.Outer)
    (laws : ∀ o, List (S.LawParam o))
    (sources : ∀ o l, List (S.SourceParam o l)) (N : ℕ) :
    List (Σ obs : UniversalParameterObservation S, List (ℕ × ℚ)) :=
  (universalNestedSpectralSweep S outers laws sources).map fun obs =>
    ⟨obs, obs.output.spectral.traceMoments N⟩

theorem universalNestedMachineSweep_complete
    (S : ParametricSubstitutionSchema)
    (outers : List S.Outer)
    (laws : ∀ o, List (S.LawParam o))
    (sources : ∀ o l, List (S.SourceParam o l))
    (momentDepth traceDepth coincidenceDepth : ℕ) :
    universalNestedMachineSweep S outers laws sources
        momentDepth traceDepth coincidenceDepth =
      outers.flatMap fun o =>
        (laws o).flatMap fun l =>
          (sources o l).map fun p =>
            UniversalMachineObservation.of S o l p
              momentDepth traceDepth coincidenceDepth := rfl

theorem universalNestedTraceSweep_closed
    (S : ParametricSubstitutionSchema)
    (outers : List S.Outer)
    (laws : ∀ o, List (S.LawParam o))
    (sources : ∀ o l, List (S.SourceParam o l)) (N : ℕ) :
    universalNestedTraceSweep S outers laws sources N =
      (universalNestedSpectralSweep S outers laws sources).map fun obs =>
        ⟨obs, obs.output.spectral.traceMoments N⟩ := rfl

/-! ## Discovery loop: does the classical Dumont-Thomas construction actually
couple the substitution's incidence charpoly to its own defining relation?

Generic in `rel` (the candidate relation `beta^n = rel[n-1]*beta^{n-1} + ...
+ rel[0]`), not a single worked case -- swept across several relations below
using only the already-existing, trusted integer Faddeev-LeVerrier tools
from `Foundations.RauzyAdelic`. Nothing here is promoted; it is read, then
either formalized or discarded. -/

open Foundations.RauzyAdelic in
/-- Right inverse of `rationalBetaMul`, valid whenever the ring's relation has
non-zero constant term (equivalently: the incidence matrix is non-singular).
This is what turns `emit`/`advance` into a genuine two-sided algebraic
decomposition instead of a state-independent stub. -/
noncomputable def betaInv (R : ExactPowerBasisRing) (y : QCoordinateState R.rank) :
    QCoordinateState R.rank :=
  fun j =>
    if _ : j.1 + 1 < R.rank then
      qcoeff y (j.1 + 1) + (zcoeff R.relation (j.1 + 1) : ℚ) *
        (-(qcoeff y 0) / (zcoeff R.relation 0 : ℚ))
    else
      -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ)

theorem rationalBetaMul_betaInv (R : ExactPowerBasisRing)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (hn : 0 < R.rank)
    (y : QCoordinateState R.rank) :
    rationalBetaMul R (betaInv R y) = y := by
  funext i
  simp only [rationalBetaMul]
  by_cases hi0 : i.1 = 0
  · have hxlast : betaInv R y ⟨R.rank - 1, by omega⟩ =
        -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ) := by
      unfold betaInv
      rw [dif_neg (show ¬ (R.rank - 1 + 1 < R.rank) by omega)]
    have heval : qcoeff (betaInv R y) (R.rank - 1) = -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ) := by
      have := hxlast
      simpa [qcoeff, show R.rank - 1 < R.rank by omega] using this
    rw [if_pos hi0, heval]
    have hi0' : (zcoeff R.relation i.1 : ℚ) = (zcoeff R.relation 0 : ℚ) := by rw [hi0]
    rw [hi0']
    rw [show y i = qcoeff y 0 from by rw [← qcoeff_inRange y i, hi0]]
    field_simp
    ring
  · have hxlast : qcoeff (betaInv R y) (R.rank - 1) = -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ) := by
      unfold betaInv
      simp only [qcoeff, show R.rank - 1 < R.rank by omega, dif_pos]
      rw [dif_neg (show ¬ (R.rank - 1 + 1 < R.rank) by omega)]
    have him1 : qcoeff (betaInv R y) (i.1 - 1) =
        qcoeff y i.1 + (zcoeff R.relation i.1 : ℚ) *
          (-(qcoeff y 0) / (zcoeff R.relation 0 : ℚ)) := by
      have hival : i.1 - 1 + 1 = i.1 := by omega
      unfold betaInv
      have hlt : i.1 - 1 < R.rank := by omega
      simp only [qcoeff, hlt, dif_pos]
      rw [dif_pos (by omega)]
      rw [hival]
    rw [if_neg hi0, him1, hxlast, qcoeff_inRange]
    ring

noncomputable def betaInvPow (R : ExactPowerBasisRing) : ℕ →
    QCoordinateState R.rank → QCoordinateState R.rank
  | 0, y => y
  | k + 1, y => betaInvPow R k (betaInv R y)

theorem rationalBetaPowMul_betaInvPow (R : ExactPowerBasisRing)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (hn : 0 < R.rank) (k : ℕ)
    (y : QCoordinateState R.rank) :
    rationalBetaPowMul R k (betaInvPow R k y) = y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      show rationalBetaMul R (rationalBetaPowMul R k (betaInvPow R k (betaInv R y))) = y
      rw [ih (betaInv R y)]
      exact rationalBetaMul_betaInv R hrel0 hn y

theorem List.range_getD_eq_self {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem l d h2]

/-! ### A closed-form failure certificate over raw shrinking-conjugate data

Vieta on the full root enumeration of *any* witness of this exact shape
(a distinguished root `β` plus a hypothesis that every other root has norm
`< 1`) -- not `pisotLaw` specifically, and the statement below never names
it: if `β` is the distinguished root and every other root has norm `< 1`,
the product of all `n` roots has norm `≤ β`, and the constant term of the
defining polynomial has that same norm exactly. So `|rel(0)| > β` directly
refutes any witness of this shape for `rel` -- no concrete substitution, no
digit search, no conjugate root isolation needed. Whichever law a caller
actually holds, as long as transporting its witness gives these same raw
pieces (β, the root equation, the shrinking-conjugate clause, irreducibility),
it inherits this failure certificate by contraposition -- the law itself is
never referenced here, only the data any such law would have to supply. -/

theorem shrinkingConjugates_abs_rel0_le_beta
    (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ) (hβpos : 0 < β)
    (hβeq : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ))
    (hother : ∀ γ : ℂ, γ ^ rel.length =
        ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * γ ^ (i : ℕ) →
      γ ≠ (β : ℂ) → ‖γ‖ < 1)
    (hirr : Irreducible (Polynomial.X ^ rel.length -
        ∑ i : Fin rel.length, Polynomial.C (rel.getD i.1 0 : ℚ) * Polynomial.X ^ (i : ℕ))) :
    |(rel.getD 0 0 : ℝ)| ≤ β := by
  classical
  set poly : Polynomial ℚ := Polynomial.X ^ rel.length -
      ∑ i : Fin rel.length, Polynomial.C (rel.getD i.1 0 : ℚ) * Polynomial.X ^ (i : ℕ) with hpolydef
  have hsumdeglt : (∑ i : Fin rel.length,
      Polynomial.C (rel.getD i.1 0 : ℚ) * Polynomial.X ^ (i : ℕ)).degree <
      (rel.length : WithBot ℕ) := by
    have hbound : ∀ i : Fin rel.length,
        (Polynomial.C (rel.getD i.1 0 : ℚ) * Polynomial.X ^ (i : ℕ)).degree ≤
          ((rel.length - 1 : ℕ) : WithBot ℕ) := by
      intro i
      apply le_trans (Polynomial.degree_mul_le _ _)
      apply le_trans (add_le_add Polynomial.degree_C_le
        (le_of_eq (Polynomial.degree_X_pow (i:ℕ))))
      rw [zero_add]
      exact_mod_cast (by omega : (i:ℕ) ≤ rel.length - 1)
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    apply lt_of_le_of_lt (Finset.sup_le (fun i _ => hbound i))
    exact_mod_cast (by omega : rel.length - 1 < rel.length)
  have hmonic : poly.Monic := by
    rw [hpolydef]; exact Polynomial.monic_X_pow_sub hsumdeglt
  have hdeg : poly.natDegree = rel.length := by
    rw [hpolydef]
    have hdegeq : (Polynomial.X ^ rel.length -
        ∑ i : Fin rel.length, Polynomial.C (rel.getD i.1 0 : ℚ) * Polynomial.X ^ (i : ℕ)).degree =
        (rel.length : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow rel.length
      · rw [Polynomial.degree_X_pow]; exact hsumdeglt
    exact Polynomial.natDegree_eq_of_degree_eq_some hdegeq
  have hsep : poly.Separable := PerfectField.separable_of_irreducible hirr
  have hβIsRoot : (poly.map (algebraMap ℚ ℂ)).IsRoot (β : ℂ) := by
    rw [hpolydef, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have hβeqC : ((β:ℂ)) ^ rel.length =
        ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (β:ℂ) ^ (i:ℕ) := by
      exact_mod_cast hβeq
    rw [hβeqC]
    have hsum :
        (∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (β:ℂ) ^ (i:ℕ)) =
          ∑ i : Fin rel.length, (β:ℂ) ^ (i:ℕ) *
            (algebraMap ℚ ℂ) (rel.getD i.1 0 : ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    rw [hsum]
    ring
  obtain ⟨f, hfinj, hf0, hfroot⟩ :=
    Foundations.Spectral.exists_injective_root_enum_of_separable_with_first
      hn poly hmonic hdeg hsep (β : ℂ) hβIsRoot
  have hfroot' : ∀ j, (f j) ^ rel.length =
      ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (f j) ^ (i:ℕ) := by
    intro j
    have hr := hfroot j
    rw [hpolydef, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum] at hr
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hr
    have hsum :
        (∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (f j) ^ (i:ℕ)) =
          ∑ i : Fin rel.length, (algebraMap ℚ ℂ) (rel.getD i.1 0 : ℚ) *
            (f j) ^ (i:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    rw [← hsum] at hr
    linear_combination hr
  have hfnorm : ∀ j : Fin rel.length, j ≠ ⟨0, hn⟩ → ‖f j‖ < 1 := by
    intro j hj
    apply hother (f j) (hfroot' j)
    intro heq
    exact hj (hfinj (by rw [hf0, heq]))
  have hne : poly.map (algebraMap ℚ ℂ) ≠ 0 := by
    have : poly ≠ 0 := hmonic.ne_zero
    simpa [Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective] using this
  have hnodup : (poly.map (algebraMap ℚ ℂ)).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdegmap : (poly.map (algebraMap ℚ ℂ)).natDegree = rel.length := by
    rw [Polynomial.natDegree_map]; exact hdeg
  have hcardn : (poly.map (algebraMap ℚ ℂ)).roots.card = rel.length := by
    rw [(Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits (poly.map (algebraMap ℚ ℂ)))]
    exact hdegmap
  have himg_sub : Finset.image f Finset.univ ⊆ (poly.map (algebraMap ℚ ℂ)).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hne).mpr (hfroot i)
  have himg_card : (Finset.image f Finset.univ).card = rel.length := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hrootscard : (poly.map (algebraMap ℚ ℂ)).roots.toFinset.card = rel.length := by
    rw [Multiset.toFinset_card_of_nodup hnodup]; exact hcardn
  have himg_eq : Finset.image f Finset.univ = (poly.map (algebraMap ℚ ℂ)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hrootscard])
  have hrootseq : (poly.map (algebraMap ℚ ℂ)).roots = (Finset.univ : Finset (Fin rel.length)).val.map f := by
    have hvaleq : (poly.map (algebraMap ℚ ℂ)).roots.toFinset.val =
        (poly.map (algebraMap ℚ ℂ)).roots :=
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)
    rw [← hvaleq, ← himg_eq, Finset.image_val_of_injOn hfinj.injOn]
  have hprodeq : (poly.map (algebraMap ℚ ℂ)).roots.prod = ∏ i : Fin rel.length, f i := by
    rw [hrootseq, Finset.prod_eq_multiset_prod]
  have hcoeff0 : (poly.map (algebraMap ℚ ℂ)).coeff 0 =
      (-1 : ℂ) ^ rel.length * ∏ i : Fin rel.length, f i := by
    rw [(IsAlgClosed.splits (poly.map (algebraMap ℚ ℂ))).coeff_zero_eq_prod_roots_of_monic
      (hmonic.map (algebraMap ℚ ℂ)), hdegmap, hprodeq]
  have hcoeffzero : (poly.map (algebraMap ℚ ℂ)).coeff 0 = -(rel.getD 0 0 : ℂ) := by
    rw [hpolydef]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.coeff_sub,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    rw [Polynomial.coeff_X_pow, if_neg (by omega : ¬ (0 = rel.length)), zero_sub,
      Polynomial.finset_sum_coeff]
    have hsingle : (∑ i : Fin rel.length, (Polynomial.C ((algebraMap ℚ ℂ) (rel.getD i.1 0 : ℚ)) *
        Polynomial.X ^ (i:ℕ)).coeff 0) = (rel.getD 0 0 : ℂ) := by
      rw [Fintype.sum_eq_single (⟨0, hn⟩ : Fin rel.length) (fun j hj => by
        have hjpos : 0 < (j : ℕ) := by
          rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
          · exact absurd (Fin.ext h0) hj
          · exact h0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])]
      simp
    rw [hsingle]
  have hβfst : f ⟨0, hn⟩ = (β : ℂ) := hf0
  have hprodsplit : ∏ i : Fin rel.length, f i =
      f ⟨0, hn⟩ * ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, f i :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ _)).symm
  have hnormprod : ‖∏ i ∈ Finset.univ.erase ⟨0, hn⟩, f i‖ ≤ 1 := by
    rw [norm_prod]
    apply Finset.prod_le_one (fun i _ => norm_nonneg _)
    intro i hi
    exact le_of_lt (hfnorm i (Finset.ne_of_mem_erase hi))
  have hnormeq : |(rel.getD 0 0 : ℝ)| = ‖(rel.getD 0 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hnormeq]
  have hkey : ‖(rel.getD 0 0 : ℂ)‖ = β * ‖∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin rel.length), f i‖ := by
    have h1 : (rel.getD 0 0 : ℂ) = -((poly.map (algebraMap ℚ ℂ)).coeff 0) := by
      rw [hcoeffzero]; ring
    rw [h1, hcoeff0, hprodsplit, hβfst]
    rw [norm_neg, norm_mul, norm_mul, norm_pow]
    have hnegone : ‖(-1 : ℂ)‖ = 1 := by norm_num
    rw [hnegone, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβpos]
  rw [hkey]
  calc β * ‖∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin rel.length), f i‖
      ≤ β * 1 := by
        apply mul_le_mul_of_nonneg_left hnormprod (le_of_lt hβpos)
    _ = β := mul_one β

/- Uniform legal-word bounds are promoted to Geometry.LegalWordBounds. -/

def rationalIntegerWitness (q : ℚ) : ℤ := q.num

theorem rationalIntegerWitness_spec {q : ℚ}
    (h : ∃ z : ℤ, q = (z : ℚ)) :
    q = (rationalIntegerWitness q : ℚ) := by
  obtain ⟨z, hz⟩ := h
  rw [hz]
  simp [rationalIntegerWitness]

theorem dtPathLengthTransportTarget {V : Type*} (inst : Quiver V) {i a b : V}
    (h : a = b) (e : @Quiver.Path V inst i a) :
    @Quiver.Path.length V inst i b (h ▸ e) = @Quiver.Path.length V inst i a e := by
  subst h; rfl

theorem dtPathLengthTransportQuiver {V : Type*} (inst1 inst2 : Quiver V)
    (h : inst1 = inst2) {a b : V} (e : @Quiver.Path V inst1 a b) :
    @Quiver.Path.length V inst2 a b (h ▸ e) = @Quiver.Path.length V inst1 a b e := by
  subst h; rfl

/-- Sum of `zcoeff (weight ·) j` over a list, folded against a fixed target
rank -- the coefficientwise shadow of `wordPowerBasisVector`. -/
theorem zcoeff_wordPowerBasisVector {A : Type*} [Fintype A] [DecidableEq A]
    (rank : ℕ) (weight : A → ZVector) (word : List A) (j : ℕ) (hj : j < rank) :
    zcoeff (wordPowerBasisVector rank weight word) j =
      (word.map (fun a => zcoeff (weight a) j)).sum := by
  unfold wordPowerBasisVector
  suffices h : ∀ init : ZVector,
      zcoeff (word.foldl (fun acc a => zadd rank acc (weight a)) init) j =
        zcoeff init j + (word.map (fun a => zcoeff (weight a) j)).sum by
    rw [h, zcoeff_zzero_of_lt _ _ hj, zero_add]
  intro init
  induction word generalizing init with
  | nil => simp
  | cons a w ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, zcoeff_zadd_of_lt _ _ _ _ hj]
      ring

theorem zcoeff_wordPowerBasisVector_replicate_append
    {A : Type*} [Fintype A] [DecidableEq A]
    (rank : ℕ) (weight : A → ZVector) (k : ℕ) (x y : A) (j : ℕ) (hj : j < rank) :
    zcoeff (wordPowerBasisVector rank weight (List.replicate k x ++ [y])) j =
      (k : ℤ) * zcoeff (weight x) j + zcoeff (weight y) j := by
  rw [zcoeff_wordPowerBasisVector rank weight _ j hj, List.map_append, List.sum_append]
  simp [List.map_replicate, List.sum_replicate, mul_comm]

theorem wordPowerBasisVector_length {A : Type*} [Fintype A] [DecidableEq A]
    (rank : ℕ) (weight : A → ZVector) (w : List A) :
    (wordPowerBasisVector rank weight w).length = rank := by
  unfold wordPowerBasisVector
  suffices h : ∀ init : ZVector, init.length = rank →
      (w.foldl (fun acc a => zadd rank acc (weight a)) init).length = rank from
    h (zzero rank) (zzero_length rank)
  intro init hinit
  induction w generalizing init with
  | nil => simpa using hinit
  | cons a w ih => rw [List.foldl_cons]; exact ih _ (zadd_length rank init (weight a))

/-- The generic (`n`-free) closing identity: `lam * ladder(n-1) = rel'(0)` at
any root of the ring's own relation. Kept fully generic so `n = rel.length`
can be substituted from outside without the "motive is not type correct"
failure that a direct `n`-rewrite would hit here. -/
theorem companionLeftLadder_eval_last {n : ℕ} (rel' : Fin n → ℤ) (hn : 0 < n) (lam : ℝ)
    (hroot : lam ^ n = ∑ i : Fin n, (rel' i : ℝ) * lam ^ (i : ℕ)) :
    lam * Polynomial.eval₂ (Int.castRingHom ℝ) lam
        (Foundations.CompanionCharpoly.companionLeftLadder n rel' (n - 1)) =
      (rel' ⟨0, hn⟩ : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]
  have hdeg : (Foundations.CompanionCharpoly.companionLeftLadder (m + 1) rel' m).natDegree < m + 1 :=
    lt_of_le_of_lt
      (Foundations.CompanionCharpoly.companionLeftLadder_natDegree_le (m + 1) rel' m (by omega))
      (by omega)
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ) hdeg]
  simp only [eq_intCast]
  rw [Finset.mul_sum, Finset.sum_range_succ]
  have hlast : (Foundations.CompanionCharpoly.companionLeftLadder (m + 1) rel' m).coeff m = 1 :=
    Foundations.CompanionCharpoly.companionLeftLadder_coeff_last (m + 1) rel' (by omega)
  rw [hlast]
  have hcast : ∑ k ∈ Finset.range m,
      lam * (((Foundations.CompanionCharpoly.companionLeftLadder (m + 1) rel' m).coeff k : ℝ)
        * lam ^ k) =
      - ∑ k ∈ Finset.range m,
        (if h : k + 1 < m + 1 then (rel' ⟨k + 1, h⟩ : ℝ) else 0) * lam ^ (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [dif_pos (show k + 1 < m + 1 by omega)]
    have hcoeff := Foundations.CompanionCharpoly.companionLeftLadder_coeff_lt (m + 1) rel'
      (by omega) k hk
    simp only [Nat.add_sub_cancel] at hcoeff
    rw [hcoeff]
    push_cast
    ring
  have hroot' : lam ^ (m + 1) = ∑ k ∈ Finset.range (m + 1),
      (if h : k < m + 1 then (rel' ⟨k, h⟩ : ℝ) else 0) * lam ^ k := by
    rw [hroot]
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (if h : k < m + 1 then (rel' ⟨k, h⟩ : ℝ) else 0) * lam ^ k)]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos i.2]
  rw [Finset.sum_range_succ'] at hroot'
  simp only [dif_pos (show (0 : ℕ) < m + 1 by omega)] at hroot'
  rw [pow_zero, mul_one] at hroot'
  rw [hcast]
  push_cast
  rw [show lam * ((1:ℝ) * lam ^ m) = lam ^ (m + 1) by rw [one_mul]; ring]
  rw [hroot']
  ring

/-- `qEval R lam`, repackaged as the `ℚ`-linear functional it always was. -/
noncomputable def qEvalLin (R : ExactPowerBasisRing) (lam : ℝ) :
    QCoordinateState R.rank →ₗ[ℚ] ℝ where
  toFun x := ∑ i : Fin R.rank, (x i : ℝ) * lam ^ (i : ℕ)
  map_add' x y := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Rat.smul_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

@[simp] theorem qEvalLin_apply (R : ExactPowerBasisRing) (lam : ℝ) (x : QCoordinateState R.rank) :
    qEvalLin R lam x = qEval R lam x := by
  show (∑ i : Fin R.rank, (x i : ℝ) * lam ^ (i : ℕ)) = qEval R lam x
  unfold qEval
  apply Finset.sum_congr rfl
  intro i _
  rw [qcoeff_inRange]

/-- Generic transport of a realization along a substitution equality --
kept fully generic (free `σ1 σ2`) so `subst` applies cleanly, per the
recurring "motive is not type correct" fix pattern in this file. -/
noncomputable def QNativeExpandingRealization.cast_substitution_symm
    {B : Type*} [Fintype B] [DecidableEq B] {σ1 σ2 : Substitution B} (h : σ1 = σ2)
    (R : ExactPowerBasisRing) (P1 : PerronData σ1) (AT : AlphabetTable B) (weight : B → ZVector)
    (E : QNativeExpandingRealization R (h ▸ P1) AT weight) :
    QNativeExpandingRealization R P1 AT weight := by
  subst h
  exact E

/-- Minimal-polynomial evaluation at an integer, from the ring's own stored
(already-negated) relation: `f(x) = x^rank + Σ relation(i) x^i`. -/
def minPolyEval (R : ExactPowerBasisRing) (x : ℤ) : ℤ :=
  x ^ R.rank +
    (List.range R.rank).foldl (fun acc i => acc + zcoeff R.relation i * x ^ i) 0

/-- Formal derivative of the same minimal polynomial, evaluated at `x`. -/
def minPolyDeriv (R : ExactPowerBasisRing) (x : ℤ) : ℤ :=
  (R.rank : ℤ) * x ^ (R.rank - 1) +
    (List.range R.rank).foldl
      (fun (acc : ℤ) (i : ℕ) => acc + (i : ℤ) * zcoeff R.relation i * x ^ (i - 1)) 0

/-- Standard `i`-th power-basis vector. -/
def stdBasisVec (n j : ℕ) : ZVector := (List.range n).map (fun i => if i = j then 1 else 0)

/-- Convert a partial column-echelon basis (as computed below) to a plain
generator list, one per coordinate. -/
def basisOfArray (arr : Array (Option ZVector)) (n : ℕ) : List ZVector :=
  (List.range n).map (fun i => (arr[i]!).getD (zzero n))

/-- Bezout-combine two vectors at coordinate `i`: `new1` carries `gcd(a,b)` at
`i`; `new2` carries `0` at `i`. Pure integer arithmetic, no search -- general
HNF reduction, not typed to any particular prime or relation. -/
def primeIdealBezoutCombine (n : ℕ) (i : ℕ) (u v : ZVector) : ZVector × ZVector :=
  let a := zcoeff u i
  let b := zcoeff v i
  let g := Int.gcd a b
  let x := Int.gcdA a b
  let y := Int.gcdB a b
  let new1 := (List.range n).map (fun k => x * zcoeff u k + y * zcoeff v k)
  let new2 :=
    if (g : ℤ) = 0 then (List.range n).map (fun _ => (0 : ℤ))
    else (List.range n).map (fun k => (a / (g : ℤ)) * zcoeff v k - (b / (g : ℤ)) * zcoeff u k)
  (new1, new2)

/-- Fold one more vector into a partial column-echelon basis. Native integer
row reduction, general-purpose (no Eisenstein or rank assumption). -/
def primeIdealReduceInto (n : ℕ) (basis : Array (Option ZVector)) (v : ZVector) :
    Array (Option ZVector) := Id.run do
  let mut basis := basis
  let mut cur := v
  for i in List.range n do
    if zcoeff cur i ≠ 0 then
      match basis[i]! with
      | none => basis := basis.set! i (some cur); cur := List.replicate n 0
      | some piv =>
          let (new1, new2) := primeIdealBezoutCombine n i piv cur
          basis := basis.set! i (some new1)
          cur := new2
  return basis

/-- Native HNF basis of the lattice spanned by an arbitrary generator list. -/
def primeIdealHNFBasis (n : ℕ) (vecs : List ZVector) : Array (Option ZVector) := Id.run do
  let mut basis : Array (Option ZVector) := Array.replicate n none
  for v in vecs do
    basis := primeIdealReduceInto n basis v
  return basis

/-- Raw ℤ-module generators of `(p, β - r)` in the power basis: `p` times
every basis vector, and `(β - r)` times every basis vector. -/
def primeMinusRootIdealGens (R : ExactPowerBasisRing) (p r : ℤ) : List ZVector :=
  let n := R.rank
  (List.range n).map (fun j => zscale n p (stdBasisVec n j)) ++
    (List.range n).map (fun j =>
      zsub n (R.betaMul (stdBasisVec n j)) (zscale n r (stdBasisVec n j)))

/-- `𝔭 = (p, β - r)`'s own HNF basis. -/
def primeMinusRootIdealBasis (R : ExactPowerBasisRing) (p r : ℤ) : List ZVector :=
  basisOfArray (primeIdealHNFBasis R.rank (primeMinusRootIdealGens R p r)) R.rank

/-- `𝔭^e`, computed by iterating `productGenerators` and native HNF reduction
-- no closed form assumed, works for any ring, any selected prime/root. -/
def primeIdealPowerBasis (R : ExactPowerBasisRing) (p r : ℤ) : ℕ → List ZVector
  | 0 => (List.range R.rank).map (stdBasisVec R.rank)
  | e + 1 =>
      let prev := primeIdealPowerBasis R p r e
      let gen1 := primeMinusRootIdealBasis R p r
      let raw := R.productGenerators prev gen1
      basisOfArray (primeIdealHNFBasis R.rank raw) R.rank

/-- Diagonal of `𝔭^e`'s HNF basis, for visual inspection. -/
def primeIdealPowerDiag (R : ExactPowerBasisRing) (p r : ℤ) (e : ℕ) : List ℤ :=
  (List.range R.rank).map (fun i =>
    zcoeff ((primeIdealPowerBasis R p r e).getD i []) i)

/-- Search for the first unramified, degree-one prime below `maxP`: a prime
`p` and root `r` of the minimal polynomial mod `p` with nonzero derivative
mod `p`. This is the generic case, not a corner case -- for a separable
`rel`, a positive density of primes split this way. -/
def findUnramifiedPrime (R : ExactPowerBasisRing) (maxP : ℕ) : Option (ℤ × ℤ) := Id.run do
  for p in List.range maxP do
    if 2 ≤ p ∧ Nat.Prime p then
      for r in List.range p do
        if minPolyEval R (r : ℤ) % (p : ℤ) = 0 ∧
            minPolyDeriv R (r : ℤ) % (p : ℤ) ≠ 0 then
          return some ((p : ℤ), (r : ℤ))
  return none

def primeIdealPowerReport (rel : List ℤ) (maxP maxE : ℕ) : String :=
  let n := rel.length
  let R : ExactPowerBasisRing := ⟨n, rel.map Neg.neg⟩
  match findUnramifiedPrime R maxP with
  | none => "rel=" ++ reprStr rel ++ ": no unramified prime found below " ++ reprStr maxP
  | some (p, r) =>
      let rows := (List.range (maxE + 1)).map fun e =>
        "e=" ++ reprStr e ++ " diag=" ++ reprStr (primeIdealPowerDiag R p r e) ++
          " index=" ++ reprStr ((primeIdealPowerDiag R p r e).foldl
            (fun acc d => acc * d.natAbs) 1)
      "rel=" ++ reprStr rel ++ " p=" ++ reprStr p ++ " r=" ++ reprStr r ++ "\n" ++
        String.intercalate "\n" rows

-- #eval IO.println (primeIdealPowerReport [2, 2] 20 6)
-- #eval IO.println (primeIdealPowerReport [4, 2, 6] 20 6)
-- #eval IO.println (primeIdealPowerReport [1, 1] 20 6)
-- #eval IO.println (primeIdealPowerReport [1, 1, 1] 20 6)
-- #eval IO.println (primeIdealPowerReport [3, 5, 7] 20 6)
-- #eval IO.println (primeIdealPowerReport [1, 0, 0, 1] 20 6)
-- 
/-! ### One-shot closed form: `𝔭^e = (p^e, β - r_e)`, `r_e` the Hensel lift

Every row above needed `e` iterated multiplications to reach `𝔭^e`. Since `p`
was chosen so `f'(r) ≢ 0 mod p` (simple root), the classical Newton/Hensel
lift gives a *unique* `r_e ≡ r mod p` with `f(r_e) ≡ 0 mod p^e`, computed by
one elementary correction step `r_e - r_e * f(r_e) * (f'(r_e))⁻¹ mod p^e` at a
time. The claim, checked below natively: `𝔭^e` is *directly* the HNF of
`(p^e, β - r_e)` -- no iteration over `e` needed at all, for any rank, any
`rel` with an unramified degree-one prime. -/

/-- One Newton/Hensel correction step mod `p^k`: given `r ≡ root mod p^(k-1)`
with `f'(r)` invertible mod `p`, produce `r' ≡ root mod p^k`. -/
def henselStep (R : ExactPowerBasisRing) (p : ℤ) (k : ℕ) (r : ℤ) : ℤ :=
  let m := p ^ k
  let d := minPolyDeriv R r
  let dinv := Int.gcdA d m  -- `d * dinv ≡ 1 mod m` when `gcd(d, m) = 1`
  ((r - minPolyEval R r * dinv) % m + m) % m

/-- Iterate the Hensel step to reach precision `p^e`, starting from the
degree-one root mod `p`. -/
def henselLift (R : ExactPowerBasisRing) (p : ℤ) (r : ℤ) : ℕ → ℤ
  | 0 => r % p
  | e + 1 => henselStep R p (e + 1) (henselLift R p r e)

/-- `𝔭^e`, computed directly (no iteration over `e`): the HNF of
`(p^e, β - r_e)`. -/
def primeIdealPowerBasisDirect (R : ExactPowerBasisRing) (p r : ℤ) (e : ℕ) : List ZVector :=
  let re := henselLift R p r e
  let pe := p ^ e
  basisOfArray
    (primeIdealHNFBasis R.rank (primeMinusRootIdealGens R pe re)) R.rank

def primeIdealPowerDiagDirect (R : ExactPowerBasisRing) (p r : ℤ) (e : ℕ) : List ℤ :=
  (List.range R.rank).map (fun i =>
    zcoeff ((primeIdealPowerBasisDirect R p r e).getD i []) i)

def primeIdealDirectMatchReport (rel : List ℤ) (maxP maxE : ℕ) : String :=
  let n := rel.length
  let R : ExactPowerBasisRing := ⟨n, rel.map Neg.neg⟩
  match findUnramifiedPrime R maxP with
  | none => "rel=" ++ reprStr rel ++ ": no unramified prime found below " ++ reprStr maxP
  | some (p, r) =>
      let rows := (List.range (maxE + 1)).map fun e =>
        let iterated := primeIdealPowerDiag R p r e
        let direct := primeIdealPowerDiagDirect R p r e
        "e=" ++ reprStr e ++ " r_e=" ++ reprStr (henselLift R p r e) ++
          " iterated=" ++ reprStr iterated ++ " direct=" ++ reprStr direct ++
          " match=" ++ reprStr (iterated == direct)
      "rel=" ++ reprStr rel ++ " p=" ++ reprStr p ++ " r=" ++ reprStr r ++ "\n" ++
        String.intercalate "\n" rows

-- #eval IO.println (primeIdealDirectMatchReport [2, 2] 20 6)
-- #eval IO.println (primeIdealDirectMatchReport [4, 2, 6] 20 6)
-- #eval IO.println (primeIdealDirectMatchReport [1, 1] 20 6)
-- #eval IO.println (primeIdealDirectMatchReport [1, 1, 1] 20 6)
-- #eval IO.println (primeIdealDirectMatchReport [3, 5, 7] 20 6)
-- #eval IO.println (primeIdealDirectMatchReport [1, 0, 0, 1] 20 6)
-- #eval IO.println (primeIdealDirectMatchReport [1, 2, 3, 4, 5] 20 5)
-- 
/-! ### Hensel lift correctness, proved (not just checked)

The one elementary fact everything above rests on: the Newton/Hensel
correction genuinely produces a root mod `p^(k+1)` from a root mod `p^k`,
whenever the derivative is a unit mod `p`. This is a bounded, ordinary
integer-arithmetic induction -- no Mathlib `PadicInt`/`Polynomial.taylor`
machinery needed, since `minPolyEval` is one fixed explicit sum. -/

/-- The Taylor/binomial divisibility identity `x^(m+1) - (x-t)^(m+1) -
(m+1)*t*x^m` is always a multiple of `t^2`. Proved by induction on `m`
(exponent shifted by one to avoid `ℕ` subtraction entirely), tracking the
integer quotient explicitly. -/
theorem pow_sub_taylor_dvd (x t : ℤ) :
    ∀ m : ℕ, ∃ c : ℤ, x ^ (m + 1) - (x - t) ^ (m + 1) - ((m : ℤ) + 1) * t * x ^ m = t ^ 2 * c
  | 0 => ⟨0, by ring⟩
  | m + 1 => by
      obtain ⟨c, hc⟩ := pow_sub_taylor_dvd x t m
      have hc' : x ^ (m + 1) - (x - t) ^ (m + 1) =
          ((m : ℤ) + 1) * t * x ^ m + t ^ 2 * c := by linarith [hc]
      have hc'' : (x - t) ^ (m + 1) =
          x ^ (m + 1) - ((m : ℤ) + 1) * t * x ^ m - t ^ 2 * c := by linarith [hc]
      refine ⟨-((m : ℤ) + 1) * x ^ m - t * c + x * c, ?_⟩
      have hstep :
          x ^ (m + 1 + 1) - (x - t) ^ (m + 1 + 1) - ((↑(m + 1) : ℤ) + 1) * t * x ^ (m + 1) =
            x * (x ^ (m + 1) - (x - t) ^ (m + 1)) + t * (x - t) ^ (m + 1) -
              ((↑(m + 1) : ℤ) + 1) * t * x ^ (m + 1) := by
        ring
      rw [hstep, hc', hc'']
      push_cast
      ring

/-! ### `henselLift` stays congruent to `r` mod `p`, proved

The linear half of Hensel correctness: no quadratic remainder tracking
needed here, just that `minPolyEval`/`minPolyDeriv` respect `Int.ModEq` (a
polynomial with integer coefficients preserves congruences), and that each
`henselStep` only ever changes its input by a multiple of the *current*
prime power (hence by a multiple of `p`). -/

/-- A `foldl` accumulating `acc + f i` respects `Int.ModEq`, for arbitrary
(not necessarily equal) starting accumulators. General list fact, not
specific to `minPolyEval`/`minPolyDeriv`. -/
theorem foldl_add_modEq (m : ℤ) (l : List ℕ) (f g : ℕ → ℤ) (a b : ℤ)
    (hab : a ≡ b [ZMOD m]) (hfg : ∀ i ∈ l, f i ≡ g i [ZMOD m]) :
    l.foldl (fun acc i => acc + f i) a ≡ l.foldl (fun acc i => acc + g i) b [ZMOD m] := by
  induction l generalizing a b with
  | nil => simpa using hab
  | cons i tail ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (hab.add (hfg i (by simp)))
        (fun j hj => hfg j (List.mem_cons_of_mem i hj))

/-- `minPolyEval` respects congruence: a polynomial with integer
coefficients sends congruent inputs to congruent outputs. -/
theorem minPolyEval_modEq (R : ExactPowerBasisRing) (m x y : ℤ) (hxy : x ≡ y [ZMOD m]) :
    minPolyEval R x ≡ minPolyEval R y [ZMOD m] := by
  unfold minPolyEval
  exact (hxy.pow _).add
    (foldl_add_modEq m (List.range R.rank) _ _ 0 0 (Int.ModEq.refl 0)
      (fun i _ => (hxy.pow i).mul_left _))

/-- Likewise for `minPolyDeriv`. -/
theorem minPolyDeriv_modEq (R : ExactPowerBasisRing) (m x y : ℤ) (hxy : x ≡ y [ZMOD m]) :
    minPolyDeriv R x ≡ minPolyDeriv R y [ZMOD m] := by
  unfold minPolyDeriv
  exact ((hxy.pow _).mul_left _).add
    (foldl_add_modEq m (List.range R.rank) _ _ 0 0 (Int.ModEq.refl 0)
      (fun i _ => (hxy.pow (i - 1)).mul_left ((i : ℤ) * zcoeff R.relation i)))

/-! **Remaining, precisely:** `henselStep R p k x` is, before the final
`(· % (p^k) + p^k) % (p^k)` normalization, exactly `x - minPolyEval R x *
Int.gcdA (minPolyDeriv R x) (p^k)`; that normalization is a no-op on the
residue mod `p^k` (`Int.emod_emod_of_dvd _ dvd_rfl` applied to `a % n + n`
via `Int.add_mul_emod_self_left`), so `henselStep R p k x ≡ x -
minPolyEval R x * Int.gcdA (...) (p^k) [ZMOD p^k]`. Feeding that through
`Int.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero e))` down to `[ZMOD p]`,
and combining with `minPolyEval_modEq`/`hroot` to show the correction term
is itself `≡ 0 [ZMOD p]`, gives `henselLift R p r (e+1) ≡ henselLift R p r e
[ZMOD p]` at every step -- an ordinary induction from there to
`henselLift_modP : ∀ e, henselLift R p r e ≡ r [ZMOD p]`. The full
`p^(e+1)`-precision claim (`henselLift_spec`) needs one further piece not
yet built: a "Taylor for the whole `minPolyEval` sum" lemma, generalizing
`pow_sub_taylor_dvd` from a single monomial `x^i` to the weighted sum
`Σ c_i x^i` via the same `foldl`-generalized-accumulator technique used
for `foldl_add_modEq` above, giving `minPolyEval R (x - t) = minPolyEval R x
- t * minPolyDeriv R x + t² * (some integer)`, from which the `p^(e+1)`
induction closes exactly as sketched in the file header comment. -/

/-! The same constructor-facing observation, now at the Γ candidate seam:
emit every paired occurrence with its depth, source/positions, target, and
prefix data.  The rows are read below; no row is promoted as a theorem here. -/

/-- Whenever `lam` is an exact integer root (which happens for infinitely
many `rel`, e.g. `[2,1]`: `x²-x-2=(x-2)(x+1)` gives `lam=2` exactly), pure
bisection of `[1,20]` can never land on it -- the interval only halves
towards the root, and an exact rational root generically isn't a dyadic
point of that halving. That is not a "not enough precision" problem, it is
structural: no finite bisection depth closes the gap. This is exactly what
produced boundary artifacts like `rel=[2,1]` reading `in-window=true` for a
value that is mathematically *equal* to the box edge. The fix is to check
for an exact integer root directly (`k^n = Σ rel(j) k^j`, decidable exactly
over `ℤ`) before ever bisecting. -/
def dtLamExactInt (rel : List ℤ) : Option ℤ :=
  ((List.range (dtRelBound rel)).map (fun k => (k : ℤ) + 1)).reverse.find? (fun k =>
    decide (k ^ rel.length =
      (List.range rel.length).foldl (fun acc j => acc + rel.getD j 0 * k ^ j) 0))

def dtOmegaDualApprox (rel : List ℤ) (a : ℕ) (lam : ℚ) : ℚ :=
  ((companionPerronLeftRawQ rel).getD a PolyQ.zero).eval lam

/-- `E.value` of a `QCoord` difference, up to the same overall normalization
as `dtOmegaDualApprox` (the window comparison is scale-covariant, so the
missing `pairing_one` normalization cancels). -/
def dtValueApprox (rel : List ℤ) (v : List ℚ) (lam : ℚ) : ℚ :=
  (List.range v.length).foldl (fun acc a => acc + v.getD a 0 * lam ^ a) 0

/-! ### Stop approximating `lam` for the decision itself.

Evaluating at a single rational point and trusting the gap is not exact math
-- it is exactly what produced the `rel=[2,1]`/`rel=[6,1]` boundary
artifacts, and no amount of extra bisection precision fixes it when `lam`'s
true relationship to a candidate value is an exact equality or an
arbitrarily thin (but genuinely nonzero) gap. The actual exact method: `lam`
is the unique root of `p` in `[1,20]`; for any other polynomial `q` (built
here from an *exact* coordinate vector, never a `lam`-approximation), bisect
`p`'s isolating interval only until `rootCount q lower upper = 0` -- i.e.
until `q` is *proven* to have no root strictly inside that bracket. At that
point `q(lam)` and `q(lower)` provably share sign (continuity, no root
between them), so evaluating the already-exact rational `q(lower)` gives
`q(lam)`'s true sign with a certificate, not a guess. `none` means the
search ran out of budget -- an honest "can't decide" instead of a silent
wrong answer. -/

/-- The unique principal root bracket. Rational roots of this monic integer
relation are integers, so the largest integer root is exact; it is the
principal root only if an exact Sturm count shows nothing lies above it,
otherwise the relation is reported as not uniquely isolated. A returned bracket
always has `p` nonzero at both endpoints (or is a point bracket at an exact
integer root), the precondition of `dtSignAtIsolatedRoot`. -/
def dtPrincipalRootInterval (rel : List ℤ) (precision : ℕ) : Option RationalInterval :=
  match dtLamExactInt rel with
  | some k =>
      if rootCount (dtCharPolyQ rel) (k : ℚ) (dtRelBound rel) = 0 then
        some { lower := k, upper := k }
      else none
  | none =>
      let p := dtCharPolyQ rel
      let initial : RationalInterval := { lower := 1, upper := dtRelBound rel }
      if rootCountIncludingEndpoints p initial.lower initial.upper = 1 then
        let r := refine p precision initial
        -- the Tarski sign query requires `p` nonzero at both ends of the bracket
        if p.eval r.lower ≠ 0 ∧ p.eval r.upper ≠ 0 then some r else none
      else none

/-- Exact sign of `q` at the unique root of `p` in `root` (the Tarski query):
the Cauchy index of `p'q/p` over the bracket, read from the library's
generalized Sturm chain. Requires `p` nonzero at both ends and exactly one
root of `p` inside; a point bracket is evaluated directly. No bisection, no
fuel. -/
def dtSignAtIsolatedRoot (p q : PolyQ) (root : RationalInterval) : Int :=
  if root.lower = root.upper then rationalSign (q.eval root.lower)
  else
    let r := p.derivative.mul q
    let chain := sturmChainAux
      (p.normalize.coeffs.length + r.normalize.coeffs.length + 2) p r
    (signChanges (chain.map fun f => f.eval root.lower) : ℤ) -
      (signChanges (chain.map fun f => f.eval root.upper) : ℤ)

/-- Exact sign of `q` at the principal root of `dtCharPolyQ rel`, or `none`
when that root is not uniquely isolated. -/
def dtCertifiedSign (rel : List ℤ) (q : PolyQ) : Option Ordering :=
  (dtPrincipalRootInterval rel 8).map fun root =>
    compare (dtSignAtIsolatedRoot (dtCharPolyQ rel) q root) 0

/-- Midpoint of the principal root bracket, for display only; verdicts use
`dtCertifiedSign`. Meaningful only when the root is uniquely isolated. -/
def dtLamApprox (rel : List ℤ) (precision : ℕ) : ℚ :=
  match dtPrincipalRootInterval rel precision with
  | some iv => (iv.lower + iv.upper) / 2
  | none => 0

/-! ### Exact greedy beta-expansion traces

States are integer power-basis coordinates.  Every digit decision is made
with rational interval arithmetic over a Sturm-isolated root bracket; no
floating-point approximation participates in the decision or in the output.
-/

/-- The constructor-layer law invocation for the greedy carrier experiment.
The law remains an admissibility constraint, not a stored output witness. -/
def dtGreedyConstructorLaw : Foundations.Substitutions.Law :=
  Foundations.Substitutions.GreedyMethod.InternalLaw

/-- The constructor's supplied admissibility constraints imply the exact
embedding constraints used by the carrier theorem. The downstream carrier
machinery itself is independent of this named law. -/
theorem dtGreedyConstructorLaw_carrier_constraints (rel : List ℤ)
    (hadmissible : dtGreedyConstructorLaw rel) :
    ∃ beta : ℝ, 1 < beta ∧ ∃ hn : 0 < rel.length,
      ∃ f : Fin rel.length → ℂ, f ⟨0, hn⟩ = (beta : ℂ) ∧
        GreedyEmbeddingAdmissible f ⟨0, hn⟩ ∧
        ∀ j, (Foundations.RootIsolation.quotientRelationPolynomial rel).toPolynomial.eval₂
          (algebraMap ℚ ℂ) (f j) = 0 :=
  Foundations.Substitutions.GreedyMethod.carrier_admissibility
    rel hadmissible

structure DtGreedyStep where
  index : ℕ
  state : List ℤ
  betaState : List ℤ
  digit : Option ℕ
  nextState : Option (List ℤ)
  residualClass : Option String
  deriving Repr

structure DtGreedyRun where
  relation : List ℤ
  relationBound : ℕ
  rootInterval : Option (ℚ × ℚ)
  steps : List DtGreedyStep
  cycle : Option (ℕ × ℕ)
  stopReason : String
  deriving Repr

/-- Multiplication by `beta` in the integer power basis, reduced by the
relation `beta^n = ∑ rel[i] beta^i`. -/
def dtGreedyBetaMul (rel state : List ℤ) : List ℤ :=
  ((⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing)).betaMul state

/-- The shared exact-ring update is the same integer recurrence printed by
the greedy sweep. Signed relation coefficients are preserved. -/
theorem dtGreedyBetaMul_formula (rel state : List ℤ) :
    dtGreedyBetaMul rel state =
      (List.range rel.length).map (fun i =>
        (if i = 0 then 0 else state.getD (i - 1) 0) +
          state.getD (rel.length - 1) 0 * rel.getD i 0) := by
  have hmap : ∀ i, (rel.map Neg.neg).getD i 0 = -(rel.getD i 0) := by
    intro i
    induction rel generalizing i with
    | nil => simp [List.getD]
    | cons a rel ih => cases i <;> simp_all [List.getD]
  unfold dtGreedyBetaMul ExactPowerBasisRing.betaMul zcoeff
  apply List.map_congr_left
  intro i _
  rw [hmap]
  ring

/-- Q-native realization commutes with the exact integral greedy update. -/
theorem dtGreedyBetaMul_rationalize (rel state : List ℤ) :
    rationalizeZVector rel.length (dtGreedyBetaMul rel state) =
      rationalBetaMul ((⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing)) (rationalizeZVector rel.length state) :=
  (rationalBetaMul_rationalizeZVector ((⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing)) state).symm

def dtGreedySubtractDigit (state : List ℤ) (digit : ℕ) : List ℤ :=
  match state with
  | [] => []
  | c :: tail => (c - (digit : ℤ)) :: tail

def dtGreedyZeroState (state : List ℤ) : Bool :=
  state.all (· = 0)

inductive DtGreedyResidualClass where
  | negative
  | zero
  | inside
  | one
  | above
  deriving Repr, BEq

def dtGreedyResidualClassString : DtGreedyResidualClass → String
  | .negative => "negative"
  | .zero => "zero"
  | .inside => "inside-(0,1)"
  | .one => "one"
  | .above => "above-one"

/-- Total exact classification of the algebraic residual `q(beta)` relative
to the two greedy boundaries, by exact signs at the isolated root. -/
def dtGreedyClassifyResidual
    (p : PolyQ) (state : List ℤ) (root : RationalInterval) :
    DtGreedyResidualClass :=
  let q := PolyQ.fromIntegerCoeffs state
  let s0 := dtSignAtIsolatedRoot p q root
  let s1 := dtSignAtIsolatedRoot p (q.sub (PolyQ.fromIntegerCoeffs [1])) root
  if s0 = 0 then .zero
  else if s1 = 0 then .one
  else if s0 < 0 then .negative
  else if s1 < 0 then .inside
  else .above

/-- Exact enclosure of `sum c_i x^i` over `[l, u]` with `0 < l ≤ u`: a cheap
certified hint for the greedy digit. It orders the candidates only; the digit
itself is always decided by the exact classification. -/
def dtIntPolyEnclosure (coeffs : List ℤ) (l u : ℚ) : ℚ × ℚ :=
  (List.range coeffs.length).foldl (fun (acc : ℚ × ℚ) (i : ℕ) =>
    let c : ℚ := coeffs.getD i 0
    if 0 ≤ c then (acc.1 + c * l ^ i, acc.2 + c * u ^ i)
    else (acc.1 + c * u ^ i, acc.2 + c * l ^ i)) (0, 0)

def dtGreedyDigit (rel betaState : List ℤ) (root : RationalInterval) :
    Option (ℕ × List ℤ × DtGreedyResidualClass) :=
  let enc := dtIntPolyEnclosure betaState root.lower root.upper
  let hint : ℤ := min (Int.floor enc.1) (dtRelBound rel : ℤ)
  let p := dtCharPolyQ rel
  let candidates := (List.range (dtRelBound rel + 1)).mergeSort
    (fun a b => decide (((a : ℤ) - hint).natAbs ≤ ((b : ℤ) - hint).natAbs))
  candidates.findSome? fun digit =>
    let residual := dtGreedySubtractDigit betaState digit
    let cls := dtGreedyClassifyResidual p residual root
    if cls == .zero || cls == .inside then some (digit, residual, cls) else none

/-- Stop label when a run ends without delivering the choice. Inside the
method's exact domain a choice is guaranteed to exist, so the shortfall is
the computation's budget; outside it, nothing is guaranteed and the run is
only an observation. -/
def dtGreedyBudgetStop (inDomain : Bool) : String :=
  if inDomain then "choice-out-of-computational-budget"
  else "observation-horizon-reached-without-repeat"

def dtGreedyUnisolatedStop (inDomain : Bool) : String :=
  if inDomain then "choice-out-of-computational-budget"
  else "root-not-uniquely-isolated"

/-- The greedy orbit loop. `fuel = none` runs until the first repeat with no
cutoff: every relation inside the method's exact domain repeats (the proved
periodicity theorem), so no horizon is imposed there. `fuel = some k` is a
labeled observation horizon, used only outside the domain. -/
private partial def dtGreedyRunGo (rel : List ℤ) (root : RationalInterval)
    (inDomain : Bool) (fuel : Option ℕ) (index : ℕ) (state : List ℤ) (seen : List (List ℤ × ℕ))
    (rows : List DtGreedyStep) :
    List DtGreedyStep × Option (ℕ × ℕ) × String :=
  if fuel = some 0 then
    (rows.reverse, none, dtGreedyBudgetStop inDomain)
  else
    let betaState := dtGreedyBetaMul rel state
    match dtGreedyDigit rel betaState root with
    | none =>
        let row : DtGreedyStep :=
          { index := index, state := state, betaState := betaState,
            digit := none, nextState := none, residualClass := none }
        ((row :: rows).reverse, none,
          "INTERNAL-ERROR:no-certified-digit-within-Cauchy-bound")
    | some (digit, nextState, cls) =>
        let row : DtGreedyStep :=
          { index := index, state := state, betaState := betaState,
            digit := some digit, nextState := some nextState,
            residualClass := some (dtGreedyResidualClassString cls) }
        match seen.find? (fun prior => prior.1 == nextState) with
        | some prior =>
            ((row :: rows).reverse, some (prior.2, index + 1 - prior.2), "cycle")
        | none =>
            dtGreedyRunGo rel root inDomain (fuel.map (· - 1)) (index + 1) nextState
              ((nextState, index + 1) :: seen) (row :: rows)

def dtGreedyRun (rel : List ℤ) (precision : ℕ) (inDomain : Bool) (fuel : Option ℕ) :
    DtGreedyRun :=
  if h : 0 < rel.length then
    match dtPrincipalRootInterval rel precision with
    | none =>
        { relation := rel, relationBound := dtRelBound rel,
          rootInterval := none, steps := [], cycle := none,
          stopReason := dtGreedyUnisolatedStop inDomain }
    | some root =>
        let initial := 1 :: List.replicate (rel.length - 1) 0
        let result := dtGreedyRunGo rel root inDomain fuel 0 initial [(initial, 0)] []
        { relation := rel, relationBound := dtRelBound rel,
          rootInterval := some (root.lower, root.upper),
          steps := result.1, cycle := result.2.1,
          stopReason := result.2.2 }
  else
    { relation := rel, relationBound := dtRelBound rel,
      rootInterval := none, steps := [], cycle := none,
      stopReason := "empty-relation" }

def dtGreedyStepLine (row : DtGreedyStep) : String :=
  "step=" ++ reprStr row.index ++
    " state=" ++ reprStr row.state ++
    " betaState=" ++ reprStr row.betaState ++
    " digit=" ++ reprStr row.digit ++
    " nextState=" ++ reprStr row.nextState ++
    " stateHeight=" ++ reprStr (row.state.foldl (fun m c => max m c.natAbs) 0) ++
    " residualClass=" ++ reprStr row.residualClass

def dtGreedyRunDump (run : DtGreedyRun) : String :=
  "relation=" ++ reprStr run.relation ++
    " relBound=" ++ reprStr run.relationBound ++
    " rootInterval=" ++ reprStr run.rootInterval ++ "\n" ++
    "ladderCoefficients(low-to-high)=" ++
      reprStr ((List.range run.relation.length).map fun j =>
        (companionPerronLeftLadder run.relation j).normalize.coeffs) ++ "\n" ++
    "greedyDigits=" ++ reprStr (run.steps.map (fun row => row.digit)) ++ "\n" ++
    String.intercalate "\n" (run.steps.map dtGreedyStepLine) ++ "\n" ++
    "cycle(preperiod,period)=" ++ reprStr run.cycle ++
    " stop=" ++ run.stopReason

/-! ### A proven structural obstruction to cycle closure

The greedy orbit's state at step `k` is an exact integer vector; its value
under *any* root `γ` of the relation polynomial (not just the chosen `β`)
is a linear readout `y k := Σ v_k[i] * γ^i`, governed by the *same*
recursion `y (k+1) = γ * y k - d k` that `betaMul`/digit-subtraction
realizes at `β` -- `betaMul` is literally "multiply the formal vector by
`X` mod the relation", an operation that commutes with evaluation at any
root of that relation, not just the one the digits were chosen to control.

If some other root `γ` has `|γ| > 1`, that embedding is not being damped by
the digit choice (digits only force the `β`-embedding into `[0,1)`), and
once `|y k|` crosses the threshold `B/(|γ|-1)` (`B` a bound on the digits),
`|y k|` strictly increases forever after.  A strictly increasing real
sequence is injective, so the underlying integer vectors `v_k` are pairwise
distinct past that point: the orbit can never be eventually periodic.  This
is a genuine proof that *no* cycle closes, not a search that gave up. -/

theorem dtGreedy_threshold_strictMono
    (γ B : ℝ) (hγ : 1 < |γ|) (hB : 0 ≤ B)
    (y d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ B) (hrec : ∀ k, y (k + 1) = γ * y k - d k)
    (k0 : ℕ) (hcross : B / (|γ| - 1) < |y k0|) :
    ∀ k, B / (|γ| - 1) < |y (k0 + k)| ∧ |y (k0 + k)| < |y (k0 + k + 1)| := by
  have hpos : 0 < |γ| - 1 := by linarith
  have hγ0 : 0 < |γ| := by linarith
  have hstepLemma : ∀ j : ℕ, B / (|γ| - 1) < |y j| →
      B / (|γ| - 1) < |γ| * |y j| - B ∧ |y j| < |γ| * |y j| - B ∧
        |γ| * |y j| - B ≤ |y (j + 1)| := by
    intro j hj
    have h1 : |γ| * |y j| - B ≤ |y (j + 1)| := by
      rw [hrec j]
      calc |γ| * |y j| - B ≤ |γ| * |y j| - |d j| := by linarith [hd j]
        _ = |γ * y j| - |d j| := by rw [abs_mul]
        _ ≤ |γ * y j - d j| := abs_sub_abs_le_abs_sub _ _
    have heq : |γ| * (B / (|γ| - 1)) - B = B / (|γ| - 1) := by
      field_simp
      ring
    have hmul := mul_lt_mul_of_pos_left hj hγ0
    refine ⟨by nlinarith [hmul, heq], by nlinarith [hj], h1⟩
  intro k
  induction k with
  | zero =>
      simpa using ⟨hcross, by
        obtain ⟨_, hlt, hge⟩ := hstepLemma k0 hcross
        simpa using lt_of_lt_of_le hlt hge⟩
  | succ k ih =>
      obtain ⟨ihcross, ihlt⟩ := ih
      have hcross' : B / (|γ| - 1) < |y (k0 + k + 1)| := lt_trans ihcross ihlt
      obtain ⟨_, hlt, hge⟩ := hstepLemma (k0 + k + 1) hcross'
      refine ⟨by rwa [show k0 + (k + 1) = k0 + k + 1 from by omega], ?_⟩
      rw [show k0 + (k + 1) = k0 + k + 1 from by omega]
      exact lt_of_lt_of_le hlt hge

/-- The underlying real readout is injective past the threshold crossing, so
no two states of the exact integer orbit past that point ever coincide --
the orbit cannot be eventually periodic. -/
theorem dtGreedy_threshold_strictMonoOn
    (γ B : ℝ) (hγ : 1 < |γ|) (hB : 0 ≤ B)
    (y d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ B) (hrec : ∀ k, y (k + 1) = γ * y k - d k)
    (k0 : ℕ) (hcross : B / (|γ| - 1) < |y k0|) :
    StrictMono (fun k => |y (k0 + k)|) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact (dtGreedy_threshold_strictMono γ B hγ hB y d hd hrec k0 hcross k).2

/-- Direct corollary: no two readouts past the threshold crossing coincide,
hence no two underlying states past it coincide either (`y` is a function of
the state), hence the orbit never closes a cycle past `k0`. -/
theorem dtGreedy_threshold_ne
    (γ B : ℝ) (hγ : 1 < |γ|) (hB : 0 ≤ B)
    (y d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ B) (hrec : ∀ k, y (k + 1) = γ * y k - d k)
    (k0 : ℕ) (hcross : B / (|γ| - 1) < |y k0|) :
    ∀ a b, k0 ≤ a → a < b → |y a| ≠ |y b| := by
  intro a b ha hab
  have hmono := dtGreedy_threshold_strictMonoOn γ B hγ hB y d hd hrec k0 hcross
  have hlt : (fun k => |y (k0 + k)|) (a - k0) < (fun k => |y (k0 + k)|) (b - k0) :=
    hmono (by omega)
  simp only at hlt
  rw [show k0 + (a - k0) = a from by omega, show k0 + (b - k0) = b from by omega] at hlt
  exact ne_of_lt hlt

/-- Encode the exact ultimately periodic digit word returned by a repeat
search as its monic Parry polynomial, in ascending coefficient order. -/
def dtGreedyPeriodicPolynomial (digits : List ℕ) (m period : ℕ) : PolyQ :=
  let one := PolyQ.fromIntegerCoeffs [1]
  let leading := (one.shift (m + period)).sub (one.shift m)
  let prefixPoly := (List.range m).foldl (fun p i =>
    p.sub (((one.shift (m + period - 1 - i)).sub (one.shift (m - 1 - i))).scale
      (digits.getD i 0 : ℚ))) leading
  (List.range period).foldl (fun p i =>
    p.sub ((one.shift (period - 1 - i)).scale (digits.getD (m + i) 0 : ℚ))) prefixPoly

def dtGreedyFinitePolynomial (digits : List ℕ) : PolyQ :=
  let one := PolyQ.fromIntegerCoeffs [1]
  (List.range digits.length).foldl (fun p i =>
    p.sub ((one.shift (digits.length - 1 - i)).scale (digits.getD i 0 : ℚ)))
    (one.shift digits.length)

structure DtGreedyCarrierData where
  repeatStart : ℕ
  states : List (List ℤ)
  digits : List ℕ
  successors : List ℕ
  presentation : PolyQ

/-- Exact carrier choice from the finite search result. A zero absorbing
tail is encoded by the finite digit polynomial; other tails retain the
periodic-word presentation. -/
def dtGreedyCarrierChoice (run : DtGreedyRun) : Option DtGreedyCarrierData :=
  let initial := 1 :: List.replicate (run.relation.length - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin run.relation.length → ℤ := fun k i =>
    (states.getD k []).getD i.val 0
  (chooseGreedyCarrier v (states.length - 1)).map fun C =>
    let digits := run.steps.filterMap (fun row => row.digit)
    let presentation :=
      if dtGreedyZeroState (states.getD C.repeatStart []) then
        dtGreedyFinitePolynomial (digits.take C.repeatStart)
      else dtGreedyPeriodicPolynomial digits C.repeatStart (C.stateCount - C.repeatStart)
    { repeatStart := C.repeatStart
      states := states.take C.stateCount
      digits := digits.take C.stateCount
      successors := (List.range C.stateCount).map (fun (i : ℕ) =>
        if i + 1 < C.stateCount then i + 1 else C.repeatStart)
      presentation := presentation }

def dtGreedyCarrierDump (run : DtGreedyRun) : String :=
  match dtGreedyCarrierChoice run with
  | none => "carrierChoice=unresolved-within-observed-trace"
  | some C =>
      let division := C.presentation.divMod (dtCharPolyQ run.relation)
      let transitions := (List.range C.states.length).map fun i =>
        let next := C.successors.getD i 0
        let actual := dtGreedySubtractDigit
          (dtGreedyBetaMul run.relation (C.states.getD i [])) (C.digits.getD i 0)
        (i, C.states.getD i [], C.digits.getD i 0, next,
          actual, C.states.getD next [], actual == C.states.getD next [])
      "carrierStates=" ++ reprStr C.states ++
        " repeatStart=" ++ reprStr C.repeatStart ++ "\n" ++
        "carrierTransitions(index,state,digit,next,actual,expected,eq)=" ++
          reprStr transitions ++ "\n" ++
        "chosenPresentation=" ++ reprStr C.presentation.normalize.coeffs ++
        " sourceFactor=" ++ reprStr (dtCharPolyQ run.relation).normalize.coeffs ++
        " cofactor=" ++ reprStr division.1.normalize.coeffs ++
        " remainder=" ++ reprStr division.2.normalize.coeffs

/-- Re-run the proved finite ordered repeat search on the observed states.
Its horizon is exactly the available trace; no default state beyond that
trace is admitted as evidence. -/
def dtGreedyRepeatRaw (run : DtGreedyRun) : String :=
  let initial := 1 :: List.replicate (run.relation.length - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin run.relation.length → ℤ := fun k i =>
    (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => "orderedRepeatSearch=none-within-observed-trace"
  | some (a, b) =>
      let digits := run.steps.filterMap (fun row => row.digit)
      let period := b - a
      let p := dtGreedyPeriodicPolynomial digits a period
      "orderedRepeatSearch=" ++ reprStr (a, b) ++
        " repeatedState=" ++ reprStr (states.getD a []) ++ "\n" ++
        "prefixDigits=" ++ reprStr (digits.take a) ++
        " periodDigits=" ++ reprStr ((digits.drop a).take period) ++ "\n" ++
        "periodicPolynomial(low-to-high)=" ++ reprStr p.normalize.coeffs ++
        " relationRemainder=" ++ reprStr (p.remainder (dtCharPolyQ run.relation)).normalize.coeffs

/-! Exact arithmetic evidence for the target law, using the library's
Cayley/Routh method in PolyQ. Singular tables remain unclassified. These
observations do not yet constitute a kernel proof of the law predicate. -/

private def dtIntFactorRemainder (p factor : List ℤ) : List ℤ :=
  let d := factor.length - 1
  let reduced := ((List.range (p.length - d)).reverse).foldl (fun state offset =>
    let k := d + offset
    let top := state.getD k 0
    (List.range p.length).map fun i =>
      if k - d ≤ i && i ≤ k then
        state.getD i 0 - top * factor.getD (i - (k - d)) 0
      else state.getD i 0) p
  reduced.take d

private def dtIntBoxWords : List ℕ → List (List ℤ)
  | [] => [[]]
  | b :: rest => (List.range (2 * b + 1)).flatMap fun a =>
      (dtIntBoxWords rest).map (fun tail => ((a : ℤ) - b) :: tail)

/-- Exact, complete reducibility test for the monic integer relation
polynomial. By Gauss' lemma it is reducible over `Q` iff it has a monic
integer factor of degree `k ≤ n/2`; every root has modulus at most
`dtRelBound rel`, so coefficient `i` of such a factor is bounded by
`C(k,i) * dtRelBound^(k-i)`. The search is therefore a finite exhaustive
decision, not mod-p evidence. Returns the exhibited factor (low-to-high,
monic) when reducible, `none` exactly when irreducible. -/
def dtLawReducibleFactor (rel : List ℤ) : Option (List ℤ) :=
  if rel.isEmpty then none else
  let p := rel.map Neg.neg ++ [1]
  (List.range (rel.length / 2)).findSome? fun k0 =>
    let k := k0 + 1
    let bounds := (List.range k).map fun i => Nat.choose k i * dtRelBound rel ^ (k - i)
    (dtIntBoxWords bounds).findSome? fun word =>
      if (dtIntFactorRemainder p (word ++ [1])).all (· = 0) then some (word ++ [1])
      else none

def dtGreedyLawEvidenceDump (rel : List ℤ) : String :=
  let factor := dtLawReducibleFactor rel
  let above := rootCount (dtCharPolyQ rel) 1 (dtRelBound rel)
  let inertia := dtLawUnitDiskInertia rel
  "lawEvidence(unformalized-exact-arithmetic): reducibleFactor=" ++ reprStr factor ++
    " realRootsAboveOne=" ++ reprStr above ++
    " inertia(inside,on,outside)=" ++ reprStr inertia ++
    " inertiaSumsToDegree=" ++ reprStr (inertia.1 + inertia.2.1 + inertia.2.2 == rel.length) ++
    " targetLawEvidence=" ++ reprStr
      (factor.isNone && inertia.1 + 1 == rel.length && inertia.2.1 == 0 &&
        inertia.2.2 == 1) ++
    " closedFormDomainAgrees=" ++ reprStr
      (decide ((factor.isNone && inertia.1 + 1 == rel.length && inertia.2.1 == 0 &&
        inertia.2.2 == 1) = ((rel.getD 0 0 != 0) && inertia.1 + 1 == rel.length &&
        inertia.2.1 == 0 && inertia.2.2 == 1)))

/-- Cyclotomic polynomial `Φ_k` over `ℚ`, exactly: `X^k - 1` divided by `Φ_d`
for every proper divisor `d` of `k`. -/
def dtCyclo : ℕ → ℕ → PolyQ
  | 0, _ => PolyQ.fromIntegerCoeffs [1]
  | fuel + 1, k =>
      let xk1 : PolyQ := PolyQ.fromIntegerCoeffs ((-1 : ℤ) :: (List.replicate (k - 1) 0 ++ [1]))
      ((List.range k).filter fun d => 0 < d && k % d == 0).foldl
        (fun acc d => (acc.divMod (dtCyclo fuel d)).1) xk1

/-- `Φ_k` for `k ≤ 60`, built once. -/
def dtCycloTable : List PolyQ := (List.range 61).map fun k => dtCyclo k k

/-- Strip every cyclotomic factor `Φ_k`, `k ≤ 60`, from `g` with multiplicity;
returns the multiplicities found and the remaining cofactor. -/
def dtStripCyclotomic (g : PolyQ) : List (ℕ × ℕ) × PolyQ :=
  (List.range 61).foldl (fun (acc : List (ℕ × ℕ) × PolyQ) k =>
    if k = 0 then acc else
    let phi := dtCycloTable.getD k PolyQ.zero
    let step := (List.range (acc.2.degree + 1)).foldl
      (fun (mc : ℕ × PolyQ) _ =>
        let dm := mc.2.divMod phi
        if dm.2.isZero && !mc.2.isZero && phi.degree ≤ mc.2.degree then (mc.1 + 1, dm.1)
        else mc) (0, acc.2)
    ((if step.1 > 0 then acc.1 ++ [(k, step.1)] else acc.1), step.2)) ([], g)

/-- Raw identity data for one run: the witness polynomial `P = (X^l - 1)(X^m - A) - D`,
its cofactor `G = P / p` with cyclotomic factorization, the naive digits
`s = reverse rel`, the greedy digits `d`, the carries `d - s`, and the positions
`j` where the naive tail value `N_j(beta)` is at least one (exact signs). -/
def dtGreedyIdentityRaw (run : DtGreedyRun) : String :=
  let rel := run.relation
  let n := rel.length
  let initial := 1 :: List.replicate (n - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin n → ℤ := fun k i => (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => "identity=unresolved"
  | some (a, b) =>
      let digits := run.steps.filterMap (fun row => row.digit)
      let ell := b - a
      let P := dtGreedyPeriodicPolynomial digits a ell
      let p := dtCharPolyQ rel
      let dm := P.divMod p
      let cyc := dtStripCyclotomic dm.1
      let s := rel.reverse
      let dd := (digits.take (a + ell)).map (fun d => (d : ℤ))
      let delta := (List.range (max n dd.length)).map fun i => dd.getD i 0 - s.getD i 0
      let carryPositions :=
        match dtPrincipalRootInterval rel 8 with
        | none => []
        | some root =>
            (List.range (n - 1)).filterMap fun j0 =>
              let j := j0 + 1
              let nj := (List.range j).foldl (fun (acc : PolyQ) (i : ℕ) =>
                acc.sub (((PolyQ.fromIntegerCoeffs [1]).shift (j - 1 - i)).scale (s.getD i 0 : ℚ)))
                ((PolyQ.fromIntegerCoeffs [1]).shift j)
              if 0 ≤ dtSignAtIsolatedRoot p (nj.sub (PolyQ.fromIntegerCoeffs [1])) root
              then some j else none
      "identity: n=" ++ reprStr n ++ " m=" ++ reprStr a ++ " ell=" ++ reprStr ell ++
        " naiveDigits=" ++ reprStr s ++ " greedyDigits=" ++ reprStr dd ++
        " carries=" ++ reprStr delta ++ "\n" ++
        "identity: witnessCofactor(low-to-high)=" ++ reprStr dm.1.normalize.coeffs ++
        " remainder=" ++ reprStr dm.2.normalize.coeffs ++
        " cyclotomic(k,mult)=" ++ reprStr cyc.1 ++
        " leftover=" ++ reprStr cyc.2.normalize.coeffs ++
        " naiveTailAtLeastOne=" ++ reprStr carryPositions

/-- Exact reduced row echelon form over `ℚ` of a matrix given by rows; returns
the reduced rows and the pivot columns. -/
def dtRref (M : List (List ℚ)) (cols : ℕ) : List (List ℚ) × List ℕ :=
  (List.range cols).foldl (fun (st : List (List ℚ) × List ℕ) (c : ℕ) =>
    let rows := st.1
    let piv := st.2
    let r := piv.length
    match (List.range rows.length).find? (fun i =>
        decide (r ≤ i) && decide ((rows.getD i []).getD c 0 ≠ 0)) with
    | none => st
    | some i =>
        let pr := rows.getD i []
        let prn := pr.map (· / pr.getD c 0)
        let rows1 := (rows.set i (rows.getD r [])).set r prn
        let rows2 := (List.range rows1.length).map fun k =>
          if k = r then prn else
            let f := (rows1.getD k []).getD c 0
            List.zipWith (fun a b => a - f * b) (rows1.getD k []) prn
        (rows2, piv ++ [c])) (M, [])

/-- Exact kernel basis over `ℚ`: one vector per free column, with entry `1` at
its free column and `0` at every other free column, so a kernel vector's
coordinates in this basis are its entries at the free columns. -/
def dtKernelBasis (M : List (List ℚ)) (cols : ℕ) : List ℕ × List (List ℚ) :=
  let rr := dtRref M cols
  let free := (List.range cols).filter fun c => !(rr.2.contains c)
  (free, free.map fun f =>
    (List.range cols).map fun c =>
      if c = f then 1
      else match rr.2.findIdx? (· == c) with
        | some j => -((rr.1.getD j []).getD f 0)
        | none => 0)

/-- Product of two `n × n` rational matrices held as strict row lists. -/
def dtListMatMul (n : ℕ) (A B : List (List ℚ)) : List (List ℚ) :=
  let cols := (List.range n).map fun j => (List.range n).map fun k => (B.getD k []).getD j 0
  A.map fun row => cols.map fun col => (List.zipWith (· * ·) row col).foldl (· + ·) 0

/-- Exact characteristic polynomial (low-to-high, monic) of a rational matrix
held as strict rows: Faddeev-LeVerrier, `M_k = A M_{k-1} + c_{n-k+1} I`,
`c_{n-k} = -tr(A M_k) / k`. Strict data on purpose: the library's matrix
version over function-valued matrices re-evaluates every earlier matrix per
entry and is exponential when run, though it is proved correct. -/
def dtListCharPoly (n : ℕ) (A : List (List ℚ)) : List ℚ :=
  let zero := (List.range n).map fun _ => (List.range n).map fun _ => (0 : ℚ)
  ((List.range n).foldl (fun (st : List (List ℚ) × List ℚ) (k0 : ℕ) =>
      let k := k0 + 1
      let cprev := st.2.headD 1
      let AM := dtListMatMul n A st.1
      let Mk := (List.range n).map fun i => (List.range n).map fun j =>
        (AM.getD i []).getD j 0 + (if i = j then cprev else 0)
      let AMk := dtListMatMul n A Mk
      let tr := (List.range n).foldl (fun acc i => acc + (AMk.getD i []).getD i 0) 0
      (Mk, (-tr / (k : ℚ)) :: st.2)) (zero, [1])).2

/-- Audits of the orbit automaton `B` (`B e_k = e_succ(k) + d_{k+1} e_0`) and its
relation module `K = ker(e_k ↦ x_k)`: exact characteristic polynomial of `B` against the
witness polynomial `P`; exact characteristic polynomial of `B` restricted to `K` against the
cofactor `G`; the exact unit-disk inertia of `G`; and the exact signs at `beta`
of every orbit point and of `P` itself. -/
def dtGreedyAuditRaw (run : DtGreedyRun) : String :=
  let rel := run.relation
  let n := rel.length
  let initial := 1 :: List.replicate (n - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin n → ℤ := fun k i => (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => "audit=unresolved"
  | some (a, b) =>
      let digits := run.steps.filterMap (fun row => row.digit)
      let N := b
      let succ : ℕ → ℕ := fun k => if k + 1 < N then k + 1 else a
      let bfun : ℕ → ℕ → ℚ := fun i k =>
        (if i = succ k then 1 else 0) + (if i = 0 then (digits.getD k 0 : ℚ) else 0)
      let Brows : List (List ℚ) := (List.range N).map fun i => (List.range N).map fun k => bfun i k
      let P := dtGreedyPeriodicPolynomial digits a (b - a)
      let p := dtCharPolyQ rel
      let G := (P.divMod p).1.normalize.coeffs
      let auditA := (dtListCharPoly N Brows == P.normalize.coeffs)
      let M : List (List ℚ) := (List.range n).map fun i =>
        (List.range N).map fun k => ((states.getD k []).getD i 0 : ℚ)
      let kb := dtKernelBasis M N
      let d := kb.1.length
      let bapply (w : List ℚ) : List ℚ := (List.range N).map fun i =>
        (List.range N).foldl (fun acc k => acc + bfun i k * w.getD k 0) 0
      let MKrows : List (List ℚ) := (List.range d).map fun x => (List.range d).map fun y =>
        (bapply (kb.2.getD y [])).getD (kb.1.getD x 0) 0
      let auditB := (dtListCharPoly d MKrows == G)
      let gInertia :=
        if d = 0 then (0, 0, 0)
        else dtLawUnitDiskInertia ((G.take d).map fun q => -q.num)
      let signs := match dtPrincipalRootInterval rel 8 with
        | none => []
        | some root =>
            (List.range N).map fun k =>
              dtSignAtIsolatedRoot p (PolyQ.fromIntegerCoeffs (states.getD k [])) root
      let pSign := match dtPrincipalRootInterval rel 8 with
        | none => 2
        | some root => dtSignAtIsolatedRoot p P root
      "audit: charpoly(B)=P:" ++ reprStr auditA ++ " kernelDim=" ++ reprStr d ++
        " N-n=" ++ reprStr (N - n) ++ " charpoly(B|K)=G:" ++ reprStr auditB ++
        " Ginertia=" ++ reprStr gInertia ++ " orbitSigns(x_k at beta)=" ++ reprStr signs ++
        " signP(beta)=" ++ reprStr pSign

def dtCompanionRowsQ (rel : List ℤ) : List (List ℚ) :=
  let n := rel.length
  let cols := (List.range n).map fun j =>
    dtGreedyBetaMul rel ((List.range n).map fun i => if i = j then (1 : ℤ) else 0)
  (List.range n).map fun i => (List.range n).map fun j =>
    (((cols.getD j []).getD i 0 : ℤ) : ℚ)

def dtListMatIdentity (n : ℕ) : List (List ℚ) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

/-- Exact determinant from the exact characteristic polynomial:
`det A = (-1)^n c_0`. -/
def dtListDet (n : ℕ) (A : List (List ℚ)) : ℚ :=
  let c0 := (dtListCharPoly n A).headD 0
  if n % 2 = 0 then c0 else -c0

/-- Exact norm of `sum v_i beta^i`: the determinant of multiplication by it,
`sum v_i C^i` by Horner over the companion matrix `C`. -/
def dtNormOfVector (rel : List ℤ) (v : List ℤ) : ℚ :=
  let n := rel.length
  let C := dtCompanionRowsQ rel
  let M := (List.range n).reverse.foldl (fun (acc : List (List ℚ)) (i : ℕ) =>
    let accC := dtListMatMul n C acc
    (List.range n).map fun r => (List.range n).map fun c =>
      (accC.getD r []).getD c 0 + (if r = c then ((v.getD i 0 : ℤ) : ℚ) else 0))
    ((List.range n).map fun _ => (List.range n).map fun _ => (0 : ℚ))
  dtListDet n M

/-- Finite-place columns, all exact rational arithmetic: the norms
`N(beta^k - 1)` for `k = 1..12` and the norm of each orbit point `x_k`. -/
def dtGreedyPlaceRaw (run : DtGreedyRun) : String :=
  let rel := run.relation
  let n := rel.length
  let initial := 1 :: List.replicate (n - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin n → ℤ := fun k i => (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => "place=unresolved"
  | some (a, b) =>
      let C := dtCompanionRowsQ rel
      let powNorms := ((List.range 12).foldl
        (fun (st : List (List ℚ) × List ℚ) (_ : ℕ) =>
          let Ck := dtListMatMul n C st.1
          let M := (List.range n).map fun r => (List.range n).map fun c =>
            (Ck.getD r []).getD c 0 - (if r = c then 1 else 0)
          (Ck, st.2 ++ [dtListDet n M])) (dtListMatIdentity n, [])).2
      let orbitNorms := (List.range b).map fun k => dtNormOfVector rel (states.getD k [])
      "place: period=" ++ reprStr (b - a) ++ " preperiod=" ++ reprStr a ++
        " N(beta^k-1),k=1..12=" ++ reprStr powNorms ++
        " N(x_k),k<N=" ++ reprStr orbitNorms

def dtGreedySweepDumpFor (rows : List (List ℤ)) : String :=
  String.intercalate "\n\n"
    (rows.map fun rel =>
      let inDom := dtGreedyInDomain rel
      let run := dtGreedyRun rel 8 inDom (if inDom then none else some 48)
      dtGreedyLawEvidenceDump rel ++ "\n" ++
        dtGreedyRunDump run ++ "\n" ++ dtGreedyRepeatRaw run ++ "\n" ++
        dtGreedyCarrierDump run ++ "\n" ++ dtGreedyIdentityRaw run ++
        (if inDom then "\n" ++ dtGreedyAuditRaw run else ""))

def dtGreedySweepDump : String := dtGreedySweepDumpFor dtSweepRels

def dtIdentitySweepDumpFor (rows : List (List ℤ)) : String :=
  String.intercalate "\n"
    ((rows.filter dtGreedyInDomain).map fun rel =>
      let run := dtGreedyRun rel 8 true none
      "rel=" ++ reprStr rel ++ " " ++ dtGreedyIdentityRaw run ++ "\n" ++
        dtGreedyPlaceRaw run ++ "\n" ++ dtGreedyAuditRaw run)

def dtIdentitySweepDump : String := dtIdentitySweepDumpFor dtIdentityCandidates

/-- The Parry substitution of greedy digits: letter `k` maps to
`0^{d_{k+1}}` followed by its successor; the last letter's successor is the
repeat start `wrap` for a periodic tail, and absent for a finite expansion.
the Parry substitution of an admissible relation is the finite case. -/
def dtParrySubstitution (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (h : 0 < N) :
    Foundations.WordSubstitution.Substitution (Fin N) :=
  fun i =>
    List.replicate (digits.getD i.val 0) (⟨0, h⟩ : Fin N) ++
      (if hs : i.val + 1 < N then [(⟨i.val + 1, hs⟩ : Fin N)]
       else match wrap with
         | some m => if hm : m < N then [(⟨m, hm⟩ : Fin N)] else []
         | none => [])

/-- The library's coincidence test, for any substitution: the same letter at
some position in both `sigma^n(a)` and `sigma^n(b)` with equal prefix Parikh
vectors or equal suffix Parikh vectors. -/
def dtSubstPairCoincidenceAt {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N))
    (a b : Fin N) (n : ℕ) : Bool :=
  let u := Foundations.WordSubstitution.substituteIterate σ n a
  let v := Foundations.WordSubstitution.substituteIterate σ n b
  (List.range u.length).any fun i =>
    (List.range v.length).any fun j =>
      match u[i]?, v[j]? with
      | some x, some y =>
          x == y &&
            (decide (Foundations.WordSubstitution.parikh (u.take i) =
                Foundations.WordSubstitution.parikh (v.take j)) ||
              decide (Foundations.WordSubstitution.parikh (u.drop (i + 1)) =
                Foundations.WordSubstitution.parikh (v.drop (j + 1))))
      | _, _ => false

/-- Exact first-coincidence index `k` of a substitution within `depth`, and each
ordered pair's first rank. -/
def dtSubstCoincidenceK {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N))
    (depth : ℕ) : Option ℕ × List ((ℕ × ℕ) × Option ℕ) :=
  let alphabet := List.finRange N
  let firstRank := alphabet.flatMap fun a => alphabet.map fun b =>
    ((a.val, b.val), (List.range (depth + 1)).find? fun n => dtSubstPairCoincidenceAt σ a b n)
  (if firstRank.all (fun x => x.2.isSome) then
    some (firstRank.foldl (fun m x => max m (x.2.getD 0)) 0) else none, firstRank)

/-- Longest run of consecutive zero digits in `digits`. -/
def dtLongestZeroRun (digits : List ℕ) : ℕ :=
  (digits.foldl (fun (st : ℕ × ℕ) d =>
    if d = 0 then (st.1 + 1, max st.2 (st.1 + 1)) else (0, st.2)) (0, 0)).2

/-- Zero-run length `r_k` for each letter of a Parry substitution: the number of
consecutive zero digits met following the successor chain from letter `k`. -/
def dtZeroRuns (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) : List ℕ :=
  let succ : ℕ → Option ℕ := fun k =>
    if k + 1 < N then some (k + 1) else wrap
  (List.range N).map fun k =>
    ((List.range (N + 1)).foldl (fun (st : ℕ × Option ℕ × Bool) _ =>
      match st.2.1 with
      | none => st
      | some cur =>
          if st.2.2 then st
          else if digits.getD cur 0 = 0 then (st.1 + 1, succ cur, false)
          else (st.1, some cur, true)) (0, some k, false)).1

/-- Coincidence census of the Parry substitution of a relation's greedy digits,
for a relation in the exact domain (signed relations included). A finite
expansion drops its zero state; a periodic one wraps to the repeat start. The
rank tested is the predicted `1 + max r_k`, so a found `k` equal to the
prediction confirms both that it is attained and (via the shallower test) that
it is exact; every ordered pair whose first rank differs from the earlier of the head-letter
merge time and the last-letter merge time is listed. -/
def dtParryCensus (rel : List ℤ) : String :=
  let run := dtGreedyRun rel 8 true none
  let n := rel.length
  let initial := 1 :: List.replicate (n - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin n → ℤ := fun k i => (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => "parry rel=" ++ reprStr rel ++ " unresolved"
  | some (a, b) =>
      let digits := run.steps.filterMap (fun row => row.digit)
      let finite := (states.getD a []).all (· = 0)
      let N := if finite then a else b
      let ds := digits.take N
      let wrap : Option ℕ := if finite then none else some a
      if h : 0 < N then
        let σ := dtParrySubstitution ds N wrap h
        let r := dtZeroRuns ds N wrap
        let predicted := 1 + r.foldl max 0
        let found := dtSubstCoincidenceK σ (min predicted 7)
        let shallow := if predicted = 1 then (none : Option ℕ)
          else (dtSubstCoincidenceK σ (predicted - 1)).1
        -- The two endpoint witnesses, read off the substitution itself: the head
        -- letter map (witness at positions (0,0), empty prefixes) and the last
        -- letter map (witness at the last positions, empty suffixes).
        let hm : ℕ → ℕ := fun k =>
          if hk : k < N then ((σ ⟨k, hk⟩).head?.map (·.val)).getD k else k
        let lm : ℕ → ℕ := fun k =>
          if hk : k < N then ((σ ⟨k, hk⟩).getLast?.map (·.val)).getD k else k
        let iter : (ℕ → ℕ) → ℕ → ℕ → ℕ := fun f k t => (List.range t).foldl (fun c _ => f c) k
        let mergeTime : (ℕ → ℕ) → ℕ → ℕ → Option ℕ := fun f a b =>
          (List.range (N + 2)).find? fun t => decide (0 < t) && iter f a t == iter f b t
        let pairPred : ℕ → ℕ → Option ℕ := fun a b =>
          match mergeTime hm a b, mergeTime lm a b with
          | some x, some y => some (min x y)
          | some x, none => some x
          | none, some y => some y
          | none, none => none
        let deviations := (found.2.filter fun x =>
          x.1.1 < x.1.2 && x.2 != pairPred x.1.1 x.1.2).map fun x =>
            (x.1, x.2, pairPred x.1.1 x.1.2)
        let pairs := found.2.filter fun x => x.1.1 < x.1.2
        let prefixOnly := (pairs.filter fun x =>
          match mergeTime hm x.1.1 x.1.2, mergeTime lm x.1.1 x.1.2 with
          | some a, some b => a < b
          | some _, none => true
          | _, _ => false).length
        let suffixOnly := (pairs.filter fun x =>
          match mergeTime hm x.1.1 x.1.2, mergeTime lm x.1.1 x.1.2 with
          | some a, some b => b < a
          | none, some _ => true
          | _, _ => false).length
        let both := pairs.length - prefixOnly - suffixOnly
        "parry rel=" ++ reprStr rel ++ (if finite then " finite" else " periodic") ++
          " N=" ++ reprStr N ++ " wrap=" ++ reprStr wrap ++ " digits=" ++ reprStr ds ++
          " r=" ++ reprStr r ++ " predictedK=" ++ reprStr predicted ++
          " foundK=" ++ reprStr found.1 ++ " shallowFound=" ++ reprStr shallow ++
          " pairsOffEndpointLaw=" ++ reprStr deviations ++
          " firstWitnessType(prefixOnly,suffixOnly,tie)=" ++
          reprStr (prefixOnly, suffixOnly, both)
      else "parry rel=" ++ reprStr rel ++ " empty"

/-! ### Pools for the remaining pillars, on the Parry substitution of the greedy digits

* return pool: return vectors (consecutive equal letters, prefix-Parikh difference),
  their HNF, rank and index, which unit vectors lie in the return lattice, and the
  first depth at which each letter has an adjacent repeat;
* primitivity / expansion pool: primitivity exponent, image-length growth;
* Gamma pool: sizes of the translation-pair sets `(sum of tile weights over a proper
  prefix, next letter)` per depth, the weights being the orbit states;
* finite-place pool: the norm of `beta`. -/

def dtParikhZ {N : ℕ} (w : List (Fin N)) : List ℤ :=
  (List.range N).map fun a => ((w.countP fun x => x.val == a : ℕ) : ℤ)

/-- Prefix-Parikh differences between consecutive occurrences of equal letters. -/
def dtReturnVectorsOfWord {N : ℕ} (u : List (Fin N)) : List (List ℤ) :=
  (List.range u.length).filterMap fun j =>
    match (List.range j).reverse.find? (fun i => u[i]? == u[j]?) with
    | some i => some (List.zipWith (· - ·) (dtParikhZ (u.take j)) (dtParikhZ (u.take i)))
    | none => none

def dtHnfDiag (basis : List (List ℤ)) (j : ℕ) : ℤ := (basis.getD j []).getD j 0

/-- Exact membership of an integer vector in the lattice of an HNF basis. -/
def dtHnfMember (N : ℕ) (basis : List (List ℤ)) (v : List ℤ) : Bool :=
  let r := (List.range N).reverse.foldl (fun (st : Option (List ℤ)) (j : ℕ) =>
    match st with
    | none => none
    | some w =>
        let d := dtHnfDiag basis j
        let c := w.getD j 0
        if d = 0 then (if c = 0 then some w else none)
        else if c % d = 0 then
          some (List.zipWith (fun a b => a - (c / d) * b) w (basis.getD j []))
        else none) (some v)
  match r with
  | some w => w.all (· = 0)
  | none => false

def dtSubstImage {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N)) (b : ℕ) :
    List (Fin N) :=
  if hb : b < N then σ ⟨b, hb⟩ else []

def dtBoolMatMul (N : ℕ) (A B : List (List Bool)) : List (List Bool) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    (List.range N).any fun k => (A.getD i []).getD k false && (B.getD k []).getD j false

def dtPrimGo (N : ℕ) (step : List (List Bool)) : ℕ → ℕ → List (List Bool) → Option ℕ
  | 0, _, _ => none
  | fuel + 1, n, M =>
      if M.all (fun r => r.all id) then some n
      else dtPrimGo N step fuel (n + 1) (dtBoolMatMul N step M)

/-- Least `n` with every entry of the incidence matrix to the power `n` positive. -/
def dtPrimitivityExponent {N : ℕ}
    (σ : Foundations.WordSubstitution.Substitution (Fin N)) : Option ℕ :=
  let step : List (List Bool) := (List.range N).map fun a => (List.range N).map fun b =>
    (dtSubstImage σ b).any fun x => x.val == a
  dtPrimGo N step (N * N + 2) 1 step

def dtHasAdjacent {N : ℕ} (u : List (Fin N)) (c : ℕ) : Bool :=
  (List.range u.length).any fun i =>
    (u[i]?.map (·.val)) == some c && (u[i + 1]?.map (·.val)) == some c

def dtGammaItems {N : ℕ} (n : ℕ) (weights : List (List ℤ)) (u : List (Fin N)) :
    List (List ℤ × ℕ) :=
  (u.foldl (fun (st : List ℤ × List (List ℤ × ℕ)) (x : Fin N) =>
    (List.zipWith (· + ·) st.1 (weights.getD x.val []), (st.1, x.val) :: st.2))
    (List.replicate n 0, [])).2

/-! Exact adjacency by composition: the adjacent pairs of `sigma^d(x)` follow from
those of `sigma^(d-1)(x)` through the internal pairs of each present image and the
junction (last letter of `sigma a`, first letter of `sigma b`). The joint state over all
roots lives in a finite set, so a repeat closes the scan and "never" is exact. -/

abbrev DtAdj := List Bool × List (List Bool)

def dtAdjInit (N x : ℕ) : DtAdj :=
  ((List.range N).map fun a => a == x,
    (List.range N).map fun _ => (List.range N).map fun _ => false)

def dtAdjStep {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N)) (st : DtAdj) :
    DtAdj :=
  let img : ℕ → List ℕ := fun y => (dtSubstImage σ y).map (·.val)
  let present := (List.range N).filter fun y => st.1.getD y false
  let letters' := (List.range N).map fun z => present.any fun y => (img y).contains z
  let inner : ℕ → ℕ → Bool := fun a b => present.any fun y =>
    let w := img y
    (List.zip w w.tail).any fun pr => pr.1 == a && pr.2 == b
  let junction : ℕ → ℕ → Bool := fun a b =>
    (List.range N).any fun a0 => (List.range N).any fun b0 =>
      ((st.2.getD a0 []).getD b0 false) && (img a0).getLast? == some a && (img b0).head? == some b
  (letters', (List.range N).map fun a => (List.range N).map fun b => inner a b || junction a b)

def dtAdjGo {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N)) :
    ℕ → ℕ → List DtAdj → List (List DtAdj) → List (Option ℕ) → List (Option ℕ) × String
  | 0, d, _, _, first => (first, "censored@depth" ++ reprStr d)
  | fuel + 1, d, cur, past, first =>
      let first' := (List.range N).map fun c =>
        match first.getD c none with
        | some x => some x
        | none =>
            if cur.any (fun st => (st.2.getD c []).getD c false) then some d else none
      if past.contains cur then (first', "closed@depth" ++ reprStr d)
      else dtAdjGo σ fuel (d + 1) (cur.map (dtAdjStep σ)) (cur :: past) first'

/-- Exact image lengths from integer matrix powers: `len_{d+1}(x) = sum_a M[a][x] len_d(a)`. -/
def dtImageLengths {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N))
    (depths : ℕ) : List (ℕ × List ℕ) :=
  let count : ℕ → ℕ → ℕ := fun a x => ((dtSubstImage σ x).filter fun z => z.val == a).length
  ((List.range depths).foldl (fun (st : List (ℕ × List ℕ)) _ =>
    let prev := (st.getLast?.map (·.2)).getD []
    let d := st.length
    st ++ [(d, (List.range N).map fun x =>
      (List.range N).foldl (fun acc a => acc + count a x * prev.getD a 0) 0)])
    [(0, List.replicate N 1)])

def dtGammaStepSets (rel : List ℤ) (inner : List (List (List ℤ × ℕ))) (cap : ℕ)
    (cur : List (List ℤ × ℕ)) : List (List ℤ × ℕ) × Bool :=
  let out := cur.foldl (fun (st : Std.HashSet (List ℤ × ℕ) × Bool) (qy : List ℤ × ℕ) =>
      if st.2 then st else
      let q' := dtGreedyBetaMul rel qy.1
      let st' := (inner.getD qy.2 []).foldl (fun (s : Std.HashSet (List ℤ × ℕ) × Bool)
          (rc : List ℤ × ℕ) =>
        if s.2 then s else
        let s1 := s.1.insert (List.zipWith (· + ·) q' rc.1, rc.2)
        (s1, decide (s1.size > cap))) st
      st') ({}, false)
  (out.1.toList, out.2)

/-- Union over all roots and depths of the adjacent-pair sets, run to the same
fixed point as `dtAdjGo`: the 2-factors of the language of `sigma`. -/
def dtAdjUnionGo {N : ℕ} (σ : Foundations.WordSubstitution.Substitution (Fin N)) :
    ℕ → List DtAdj → List (List DtAdj) → List (List Bool) → List (List Bool)
  | 0, _, _, acc => acc
  | fuel + 1, cur, past, acc =>
      let acc' := (List.range N).map fun a => (List.range N).map fun b =>
        (acc.getD a []).getD b false ||
          cur.any (fun st => (st.2.getD a []).getD b false)
      if past.contains cur then acc'
      else dtAdjUnionGo σ fuel (cur.map (dtAdjStep σ)) (cur :: past) acc'

/-- Connected components of the letters under the hyperedges
`R(a) = {b : ab is a 2-factor}` (union-find by repeated merging), together with
whether every letter has a right neighbour. -/
def dtRightNeighborComponents (N : ℕ) (F : List (List Bool)) : ℕ × Bool :=
  let right : ℕ → List ℕ := fun a => (List.range N).filter fun b => (F.getD a []).getD b false
  let comp0 : List ℕ := List.range N
  let comp := (List.range (N + 1)).foldl (fun (c : List ℕ) _ =>
    (List.range N).foldl (fun (c' : List ℕ) a =>
      match right a with
      | [] => c'
      | b0 :: rest =>
          let target := c'.getD b0 b0
          rest.foldl (fun (c'' : List ℕ) b =>
            let old := c''.getD b b
            c''.map fun x => if x == old then target else x) c') c) comp0
  ((comp.eraseDups).length, (List.range N).all fun a => !(right a).isEmpty)

/-- All pools for one domain row, as plain text, with explicit censoring. -/
def dtPoolsRaw (rel : List ℤ) : String :=
  let run := dtGreedyRun rel 8 true none
  let n := rel.length
  let initial := 1 :: List.replicate (n - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin n → ℤ := fun k i => (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => "pools rel=" ++ reprStr rel ++ " unresolved"
  | some (a, b) =>
      let digits := run.steps.filterMap (fun row => row.digit)
      let finite := (states.getD a []).all (· = 0)
      let N := if finite then a else b
      let ds := digits.take N
      let wrap : Option ℕ := if finite then none else some a
      if h : 0 < N then
        let σ := dtParrySubstitution ds N wrap h
        let weights : List (List ℤ) := (List.range N).map fun k => states.getD k []
        -- exact adjacency by composition
        let adj := dtAdjGo σ 200 0 ((List.range N).map (dtAdjInit N)) [] (List.replicate N none)
        let twoFactors := dtAdjUnionGo σ 200 ((List.range N).map (dtAdjInit N)) []
          ((List.range N).map fun _ => List.replicate N false)
        let hyper := dtRightNeighborComponents N twoFactors
        -- word-based return pool, with every dropped word counted
        let capLen := 3000
        let words : ℕ → List (List (Fin N)) := fun d =>
          (List.finRange N).map fun x => Foundations.WordSubstitution.substituteIterate σ d x
        let retDepths := List.range 5
        let retInfo := retDepths.map fun d =>
          let ws := words d
          let kept := ws.filter (fun u => u.length ≤ capLen)
          (d, ws.length - kept.length, kept.flatMap dtReturnVectorsOfWord)
        let basis := Foundations.Spectral.hnfBasis N (retInfo.flatMap (·.2.2))
        let diag := (List.range N).map (dtHnfDiag basis)
        let rank := (diag.filter (· != 0)).length
        let index := if rank = N then diag.foldl (fun acc d => acc * d.natAbs) 1 else 0
        let unitIn := (List.range N).map fun c =>
          dtHnfMember N basis ((List.range N).map fun i => if i = c then (1 : ℤ) else 0)
        let droppedByDepth := retInfo.map fun x => (x.1, x.2.1)
        -- Gamma by composition
        let gammaCap := 20000
        let inner : List (List (List ℤ × ℕ)) := (List.range N).map fun y =>
          (dtGammaItems n weights (dtSubstImage σ y)).reverse
        let g0 : List (List ℤ × ℕ) := (List.range N).map fun x => (List.replicate n 0, x)
        let gammaRows := ((List.range 7).foldl
          (fun (st : List (ℕ × ℕ × ℕ × Bool) × List (List ℤ × ℕ) × Bool) (d : ℕ) =>
            if st.2.2 then st else
            let cur := st.2.1
            let r := if d = 0 then (cur, false) else dtGammaStepSets rel inner gammaCap cur
            let maxAbs := r.1.foldl (fun m x => x.1.foldl (fun m' c => max m' c.natAbs) m) 0
            (st.1 ++ [(d, r.1.length, maxAbs, r.2)], r.1, r.2)) ([], g0, false)).1
        let lens := dtImageLengths σ 12
        let normBeta : ℚ :=
          if n = 1 then ((rel.getD 0 0 : ℤ) : ℚ)
          else dtNormOfVector rel ((List.range n).map fun i => if i = 1 then (1 : ℤ) else 0)
        "pools rel=" ++ reprStr rel ++ (if finite then " finite" else " periodic") ++
          " N=" ++ reprStr N ++ " wrap=" ++ reprStr wrap ++ " digits=" ++ reprStr ds ++
          " rel0=" ++ reprStr (rel.getD 0 0) ++ " firstDigit=" ++ reprStr (ds.getD 0 0) ++ "\n" ++
          "  images=" ++ reprStr ((List.range N).map fun k => (dtSubstImage σ k).map (·.val)) ++ "\n" ++
          "  adjacencyPool(exact): firstDepthOfAdjacentRepeatByLetter=" ++ reprStr adj.1 ++
          " scan=" ++ adj.2 ++ "\n" ++
          "  rightNeighborHypergraph: components=" ++ reprStr hyper.1 ++
          " everyLetterHasRightNeighbor=" ++ reprStr hyper.2 ++ "\n" ++
          "  returnPool(word-based): droppedWordsByDepth(cap " ++ reprStr capLen ++ ")=" ++
          reprStr droppedByDepth ++ " hnfRank=" ++ reprStr rank ++ " hnfIndex=" ++ reprStr index ++
          " hnfDiag=" ++ reprStr diag ++ " unitVectorInLattice=" ++ reprStr unitIn ++ "\n" ++
          "  primitivityPool(exact): exponent=" ++ reprStr (dtPrimitivityExponent σ) ++
          " imageLengthsByDepth=" ++ reprStr lens ++ "\n" ++
          "  gammaPool(exact sets, cap " ++ reprStr gammaCap ++
          "): (depth,distinctPairs,maxAbsCoord,hitCap)=" ++ reprStr gammaRows ++ "\n" ++
          "  finitePlacePool: normBeta=" ++ reprStr normBeta ++
          " betaIsUnit=" ++ reprStr (decide (normBeta.num.natAbs = 1 ∧ normBeta.den = 1))
      else "pools rel=" ++ reprStr rel ++ " empty"

-- #eval IO.println "=== DT_POOLS_BEGIN ==="
-- #eval do
--   let dump := String.intercalate "\n" ((parryShowcaseRels.filter dtGreedyInDomain).map dtPoolsRaw)
--   IO.FS.writeFile "deliverables/dt-showcase-pools-raw.txt" dump
--   IO.println dump.length
-- #eval IO.println "=== DT_POOLS_END ==="
-- 
/-- Prefix-Parikh differences between consecutive occurrences of the letter `c`. -/
def dtReturnVectorsToLetter {N : ℕ} (u : List (Fin N)) (c : ℕ) : List (List ℤ) :=
  (List.range u.length).filterMap fun j =>
    if (u[j]?.map (·.val)) == some c then
      match (List.range j).reverse.find? (fun i => u[i]? == u[j]?) with
      | some i => some (List.zipWith (· - ·) (dtParikhZ (u.take j)) (dtParikhZ (u.take i)))
      | none => none
    else none

/-- Linear-time consecutive-occurrence return vectors (all letters, or only one). -/
def dtReturnVectorsFast {N : ℕ} (u : List (Fin N)) (only : Option ℕ) : List (List ℤ) :=
  (u.foldl (fun (st : List ℤ × List (Option (List ℤ)) × List (List ℤ)) (x : Fin N) =>
      let c := x.val
      let out' := match st.2.1.getD c none with
        | some pv =>
            if (only.map (· == c)).getD true then
              (List.zipWith (· - ·) st.1 pv) :: st.2.2 else st.2.2
        | none => st.2.2
      (List.zipWith (· + ·) st.1 ((List.range N).map fun i => if i = c then (1 : ℤ) else 0),
        st.2.1.set c (some st.1), out'))
    (List.replicate N (0 : ℤ), List.replicate N none, [])).2.2

def dtDedupVecs (vs : List (List ℤ)) : List (List ℤ) :=
  (vs.foldl (fun (s : Std.HashSet (List ℤ) × List (List ℤ)) (v : List ℤ) =>
    if s.1.contains v then s else (s.1.insert v, v :: s.2)) ({}, [])).2

/-- Deep return-lattice row, only for rows that are not already full with an
adjacent `00` by depth 4: the cumulative lattice by depth to 6 (cap 20000 per word,
dropped words counted), the first full depth, `det` of the incidence matrix, and for
rows without an adjacent `00` the distinct return vectors to the letter `0`. -/
def dtDeepRow (rel : List ℤ) : Option String :=
  let run := dtGreedyRun rel 8 true (some 800)
  let n := rel.length
  let initial := 1 :: List.replicate (n - 1) 0
  let states := initial :: run.steps.filterMap (fun row => row.nextState)
  let v : ℕ → Fin n → ℤ := fun k i => (states.getD k []).getD i.val 0
  match greedyRepeatSearch v (states.length - 1) with
  | none => some ("deep rel=" ++ reprStr rel ++ " " ++ run.stopReason)
  | some (a, b) =>
      let digits := run.steps.filterMap (fun row => row.digit)
      let finite := (states.getD a []).all (· = 0)
      let N := if finite then a else b
      let ds := digits.take N
      let wrap : Option ℕ := if finite then none else some a
      if h : 0 < N then
        let σ := dtParrySubstitution ds N wrap h
        let adj := dtAdjGo σ 200 0 ((List.range N).map (dtAdjInit N)) [] (List.replicate N none)
        let has00 := (adj.1.getD 0 none).isSome
        let capLen := 20000
        let words : ℕ → List (List (Fin N)) := fun d =>
          (List.finRange N).map fun x => Foundations.WordSubstitution.substituteIterate σ d x
        let unit : ℕ → List ℤ := fun c => (List.range N).map fun i => if i = c then (1 : ℤ) else 0
        let latt := ((List.range 7).foldl
          (fun (st : List (List ℤ) × List (ℕ × ℕ × ℕ × Bool × ℕ)) (d : ℕ) =>
            let ws := words d
            let kept := ws.filter (·.length ≤ capLen)
            let basis := Foundations.Spectral.hnfBasis N
              (st.1 ++ dtDedupVecs (kept.flatMap fun u => dtReturnVectorsFast u none))
            let diag := (List.range N).map (dtHnfDiag basis)
            let rank := (diag.filter (· != 0)).length
            let index := if rank = N then diag.foldl (fun acc x => acc * x.natAbs) 1 else 0
            let full := (List.range N).all fun c => dtHnfMember N basis (unit c)
            (basis.filter (fun r => r.any (· != 0)),
              st.2 ++ [(d, rank, index, full, ws.length - kept.length)])) ([], [])).2
        let fullBy4 := latt.any fun x => x.1 ≤ 4 && x.2.2.2.1 && x.2.2.2.2 = 0
        if has00 && fullBy4 then none else
        let firstFull := (latt.find? fun x => x.2.2.2.1).map (·.1)
        let Mrows : List (List ℚ) := (List.range N).map fun a => (List.range N).map fun b =>
          (((dtSubstImage σ b).countP fun z => z.val == a : ℕ) : ℚ)
        let detM := dtListDet N Mrows
        let to0 := (dtDedupVecs ((List.range 5).flatMap fun d =>
          ((words d).filter (·.length ≤ capLen)).flatMap fun u =>
            dtReturnVectorsFast u (some 0))).reverse.take 16
        some ("deep rel=" ++ reprStr rel ++ (if finite then " finite" else " periodic") ++
          " N=" ++ reprStr N ++ " wrap=" ++ reprStr wrap ++ " digits=" ++ reprStr ds ++
          " allDigitsAtMost1=" ++ reprStr (decide (ds.all (· ≤ 1))) ++
          " has00=" ++ reprStr has00 ++ " adjFirst0=" ++ reprStr (adj.1.getD 0 none) ++ "\n" ++
          "  latticeByDepth(depth,rank,index,full,droppedWords)=" ++ reprStr latt ++
          " firstFullDepth=" ++ reprStr firstFull ++ " detIncidence=" ++ reprStr detM ++ "\n" ++
          "  images=" ++ reprStr ((List.range N).map fun k => (dtSubstImage σ k).map (·.val)) ++
          (if has00 then "" else "\n  returnVectorsTo0(distinct,<=16)=" ++ reprStr to0))
      else none

-- #eval IO.println "=== DT_DEEP_RETURN_BEGIN ==="
-- #eval do
--   let dump := String.intercalate "\n" ((parryShowcaseRels.filter dtGreedyInDomain).filterMap dtDeepRow)
--   IO.FS.writeFile "deliverables/dt-showcase-deep-return-raw.txt" dump
--   IO.println dump.length
-- #eval IO.println "=== DT_DEEP_RETURN_END ==="
-- 
-- #eval IO.println "=== DT_PARRY_CENSUS_BEGIN ==="
-- #eval do
--   let dump := String.intercalate "\n" ((parryShowcaseRels.filter dtGreedyInDomain).map dtParryCensus)
--   IO.FS.writeFile "deliverables/dt-showcase-parry-census-raw.txt" dump
--   IO.println dump.length
-- 
-- #eval IO.println "=== DT_IDENTITY_SWEEP_BEGIN ==="
-- #eval do
--   let dump := dtIdentitySweepDumpFor parryShowcaseRels
--   IO.FS.writeFile "deliverables/dt-showcase-greedy-identity-raw.txt" dump
--   IO.println (dump.length)
-- #eval IO.println "=== DT_IDENTITY_SWEEP_END ==="
-- 
-- #eval IO.println "=== DT_GREEDY_SWEEP_BEGIN ==="
-- #eval do
--   let dump := dtGreedySweepDumpFor parryShowcaseRels
--   IO.FS.writeFile "deliverables/dt-showcase-greedy-sweep-raw.txt" dump
--   IO.println dump
-- #eval IO.println "=== DT_GREEDY_SWEEP_END ==="
-- 
/-- Certified membership: `some true`/`some false` decide `0 ≤ E.value v ∧
E.value v < omega_dual(label)` exactly (no `lam` approximation used for the
verdict itself); `none` means undecided within budget. -/
def dtCertifiedInWindow (rel : List ℤ) (v : List ℚ) (label : ℕ) :
    Option Bool :=
  let qVal : PolyQ := ⟨v⟩
  let qGap : PolyQ := PolyQ.sub qVal (companionPerronLeftLadder rel label)
  match dtCertifiedSign rel qVal, dtCertifiedSign rel qGap with
  | some sNonneg, some sGap => some (sNonneg ≠ Ordering.lt ∧ sGap = Ordering.lt)
  | _, _ => none

def dtCertifiedInWindowStr (rel : List ℤ) (v : List ℚ) (label : ℕ) : String :=
  match dtCertifiedInWindow rel v label with
  | some true => "true"
  | some false => "false"
  | none => "UNDECIDED"

/-! ### The nontrivial machinery: `box_splitting`/`exists_child_of_box` traced

Not a yes/no check -- the exact mechanism. `exists_child_of_box` says: given
`x` in the box for `b`, form `z := lam * E.value x` (the value of `β·x`, by
`E.beta`), find the greedy digit `j` via the partial sums of `omega_dual`
over the letters of `σ b` (`exists_partition_index`), and
`y := β·x − digit(b,j)` lands in the box for `(σ b)[j]`. This trace
computes exactly that arithmetic step by step, on the real nonzero `Γ`
elements the sweep above actually found (not synthetic examples), so the
partial sums are visible and the reason `y` lands where it does is legible,
not just the fact that it does. -/

def dtPartialSums (rel : List ℤ) (lam : ℚ) (letters : List ℕ) : List ℚ :=
  (List.range (letters.length + 1)).map (fun k =>
    ((letters.take k).map (fun a => dtOmegaDualApprox rel a lam)).foldl (· + ·) 0)

/-- First `j` with `sums[j] ≤ z < sums[j+1]` -- the greedy digit of
`exists_partition_index`, computed directly rather than merely asserted to
exist. -/
def dtGreedyIndex (sums : List ℚ) (z : ℚ) : ℕ :=
  ((List.range (sums.length - 1)).filter (fun j =>
    decide (sums.getD j 0 ≤ z ∧ z < sums.getD (j + 1) 0))).headD 0

/-- Exact `λ·v` reduced modulo the defining relation `λ^n = Σ rel(j) λ^j` --
plain rational vector arithmetic, no `lam` approximation anywhere in this
step. This is what the earlier trace was missing: it approximated `lam` once
and then multiplied by that approximation every single step, so error
compounded geometrically over the iteration (exactly what produced the
"0≤y<box=false" wall before the `omega_dual` fix, and would still corrupt
later steps even after it). Carrying the exact coordinate vector instead
means every step starts from an exact rational value; only the one-off
comparison against a box needs a `lam` approximation, and that approximation
never accumulates. -/
def dtQMulReduce (rel : List ℤ) (v : List ℚ) : List ℚ :=
  let n := rel.length
  let top := v.getD (n - 1) 0
  (List.range n).map (fun k =>
    (if k = 0 then 0 else v.getD (k - 1) 0) + top * (rel.getD k 0 : ℚ))

def dtLetterVec (rel : List ℤ) (a : ℕ) : List ℚ :=
  (List.range rel.length).map (fun k => if k = a then (1 : ℚ) else 0)

/-! Reachability is emitted as keyed ordered-letter rows.  `none` is retained
in the output: it means only that this finite bound did not witness the pair,
not that a witness exists by opaque choice. -/
def boundedReachabilityTest
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (bound : ℕ) : Bool :=
  decide (∀ i j, ∃ k : Fin (bound + 1),
    0 < ((incidenceMatrix σ) ^ k.val) i j)

def firstPositivePower
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (bound : ℕ) (i j : A) :
    Option (Fin (bound + 1)) :=
  (List.finRange (bound + 1)).find? (fun k =>
    decide (0 < ((incidenceMatrix σ) ^ k.val) i j))

theorem firstPositivePower_spec
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {bound : ℕ} {i j : A}
    {k : Fin (bound + 1)}
    (h : firstPositivePower σ bound i j = some k) :
    0 < ((incidenceMatrix σ) ^ k.val) i j := by
  have hk := List.find?_some h
  exact of_decide_eq_true hk

open Foundations.RauzyAdelic in
/-- **The genuine `ExactQAffineRealization` at a shrinking companion root.**
`mtExactStep`'s recursion is literally `latticePowerBasisVector`'s
step-scaling identity, so this satisfies `step` for free. -/
noncomputable def shrinkingRootRealization
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ (i : ℕ))
    (T : AlphabetTable A) :
    ExactQAffineRealization σ ℂ where
  point x := qEvalCZ R γ (latticePowerBasisVector R.rank T weight x)
  affine e z := qEvalCZ R γ (e.powerBasisDigit R.rank weight) + γ * z
  step e x := by
    show qEvalCZ R γ (latticePowerBasisVector R.rank T weight (mtExactStep σ e x)) =
      qEvalCZ R γ (e.powerBasisDigit R.rank weight) +
        γ * qEvalCZ R γ (latticePowerBasisVector R.rank T weight x)
    unfold mtExactStep
    have hsplit : qEvalCZ R γ (latticePowerBasisVector R.rank T weight
        (e.digit + (incidenceMatrixInt σ).mulVec x)) =
        qEvalCZ R γ (latticePowerBasisVector R.rank T weight e.digit) +
          qEvalCZ R γ (latticePowerBasisVector R.rank T weight
            ((incidenceMatrixInt σ).mulVec x)) := by
      rw [qEvalCZ_latticePowerBasisVector, qEvalCZ_latticePowerBasisVector,
        qEvalCZ_latticePowerBasisVector, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      show ((e.digit a + (incidenceMatrixInt σ).mulVec x a : ℤ):ℂ) *
          qEvalCZ R γ (weight a) = _
      push_cast; ring
    rw [hsplit, qEvalCZ_latticePowerBasisVector_digit_eq,
      qEvalCZ_latticePowerBasisVector_mulVec R σ weight hvalid γ hn hroot T]

/-! ### Root-isolation and local-power diagnostic on the shared relation sweep

These are raw exact observations, not new hypotheses. Real roots are counted
with the existing Sturm implementation and refined only in one-root cells with
nonzero endpoints. Integer boundary roots are printed separately. Modular roots
and their derivatives expose which local branches are units; simple branches
are lifted with the existing Hensel code. Failure of a power check is not a
failure of the irreducible Pisot law.
-/

def primaryRootIsolationReport (rel : List ℤ) : String := Id.run do
  let p := quotientRelationPolynomial rel
  let R : ExactPowerBasisRing := ⟨rel.length, rel.map Neg.neg⟩
  let A := betaCompanionMatrix R
  let radius := dtRelBound rel
  let integers := (List.range (2 * radius + 1)).map fun j => (j : ℤ) - radius
  let exactRoots := integers.filter fun j => p.eval (j : ℚ) = 0
  let mut lines := ["rel=" ++ reprStr rel ++ " polynomial=" ++ reprStr p.coeffs ++
    " rootBound=" ++ reprStr radius ++ " exactIntegerRoots=" ++ reprStr exactRoots ++
    " inertia(inside,on,outside)=" ++ reprStr (dtLawUnitDiskInertia rel) ++
    " reducibleFactor=" ++ reprStr (dtLawReducibleFactor rel)]
  for j in (List.range (2 * radius)).map (fun k => (k : ℤ) - radius) do
    let lo : ℚ := j
    let hi : ℚ := j + 1
    let count := rootCountIncludingEndpoints p lo hi
    if count > 0 then
      if count = 1 && p.eval lo != 0 && p.eval hi != 0 then
        let bracket := refine p 16 { lower := lo, upper := hi }
        lines := lines ++ ["  realRoot bracket=" ++ reprStr (bracket.lower, bracket.upper) ++
          " sturmCount=" ++ reprStr (rootCountIncludingEndpoints p bracket.lower bracket.upper) ++
          " endpointSigns=" ++ reprStr (rationalSign (p.eval bracket.lower), rationalSign (p.eval bracket.upper))]
      else
        lines := lines ++ ["  boundary/multiple cell=" ++ reprStr (lo,hi) ++
          " sturmCount=" ++ reprStr count ++ " endpointValues=" ++ reprStr (p.eval lo,p.eval hi)]
  for prime in betaPrimes R do
    let modularRoots := (List.range prime).filter fun r => minPolyEval R (r : ℤ) % (prime : ℤ) = 0
    lines := lines ++ ["  prime=" ++ reprStr prime ++
      " polynomialModPrime=" ++ reprStr (p.coeffs.map fun c => c.num % (prime : ℤ))]
    for r in modularRoots do
      let deriv := minPolyDeriv R (r : ℤ) % (prime : ℤ)
      lines := lines ++ ["    modularRoot=" ++ reprStr r ++ " derivativeModPrime=" ++ reprStr deriv ++
        " simpleRoot=" ++ reprStr (deriv != 0) ++
        " henselResidues=" ++ reprStr (if deriv != 0 then
          (List.range 5).map fun e => (e+1, henselLift R prime r (e+1)) else [])]
    for k in List.range (rel.length + 2) do
      let residues := (List.finRange R.rank).map fun i =>
        (List.finRange R.rank).map fun j => ((A^k) i j) % (prime : ℤ)
      lines := lines ++ ["    power=" ++ reprStr k ++ " matrixModPrime=" ++ reprStr residues ++
        " powerDivisible=" ++ reprStr (Foundations.Spectral.BetaPrimary.powerDivisible prime A k)]
  return String.intercalate "\n" lines

def primaryRootIsolationSweep : String :=
  String.intercalate "\n\n" (dtSweepRels.map primaryRootIsolationReport)

-- #eval do
--   IO.FS.writeFile "deliverables/primary-root-isolation-showcase.txt"
--     (String.intercalate "\n\n" (parryShowcaseRels.map primaryRootIsolationReport))
--   for rel in parryShowcaseRels do
--     IO.println (primaryRootIsolationReport rel)
-- 
/-! Wide, ring/basis-native witness observations. The source list is the
existing Kitchen Sink corpus, with its invalid controls retained. No printed
observation supplies a mathematical hypothesis. -/

-- Wide ring/hierarchy observation is promoted to ParryNeighborRingAssembly.
