import Foundations.Substitutions.ComponentActions.HistoryComponents
import Foundations.Substitutions.Geometry.ConstantDegree

/-! Ordered contact dynamics and geometric covering multiplicity.
No Parry presentation or search bound is used. Eventual contact coincidence
is an explicit method obligation; irreducibility alone is not asserted to
produce it. -/
namespace Foundations.Substitutions.ComponentActions
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.FiniteAdelicCarrier.Executable

/-- Chained finite existence, with pair-dependent completion times. The seed
may be any invariant set; no zero-seed or head-map restriction is imposed. -/
theorem eventual_coincidence_of_seed_coverage {Z : Type*} (f : Z → Z)
    (U : Set Z) (closed : ∀ x ∈ U, f x ∈ U)
    (merges : ∀ x ∈ U, ∀ y ∈ U, ∃ n : ℕ, f^[n] x = f^[n] y)
    (p q : Z) (reaches_p : ∃ n : ℕ, f^[n] p ∈ U)
    (reaches_q : ∃ n : ℕ, f^[n] q ∈ U) :
    ∃ n : ℕ, f^[n] p = f^[n] q := by
  obtain ⟨np,hp⟩ := reaches_p
  obtain ⟨nq,hq⟩ := reaches_q
  have iter_closed : ∀ n x, x ∈ U → f^[n] x ∈ U := by
    intro n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply]
        exact ih _ (closed x hx)
  let L := max np nq
  have enter_p : f^[L] p ∈ U := by
    have split : L = (L-np)+np := by dsimp [L]; omega
    rw [split, Function.iterate_add_apply]
    exact iter_closed _ _ hp
  have enter_q : f^[L] q ∈ U := by
    have split : L = (L-nq)+nq := by dsimp [L]; omega
    rw [split, Function.iterate_add_apply]
    exact iter_closed _ _ hq
  obtain ⟨n,equal⟩ := merges _ enter_p _ enter_q
  exact ⟨n+L, by simpa only [Function.iterate_add_apply] using equal⟩

section Geometry
variable {T B E Q Y : Type*} [NormedAddCommGroup T] [Fintype B]
  [DecidableEq B] [Fintype E] [AddCommGroup Q]
  [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

omit [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q] in
/-- At a good geometric point, every chronological subdivision remains
injective on the original covering fibre. -/
theorem contact_iterate_injective (z : T) (good : z ∈ S.goodSet) (n : ℕ) :
    Set.InjOn (S.pmap^[n]) (S.cov z) := by
  have avoids : ∀ k, S.Φ^[k] z ∉ ⋃ i, S.badSet i := by
    intro k present
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 present
    exact (Set.mem_iInter.1 (Set.mem_iInter.1 good k) i) hi
  have all : ∀ n k, Set.InjOn (S.pmap^[n]) (S.cov (S.Φ^[k] z)) := by
    intro n
    induction n with
    | zero => intro k; exact Set.injOn_id _
    | succ n ih =>
        intro k
        rw [Function.iterate_succ]
        refine Set.InjOn.comp (ih (k+1)) (S.pmap_injOn_cov _ (avoids k)) ?_
        intro p hp
        have transported := S.pmap_mem_cov _ p hp
        have step : S.Φ^[k+1] z = S.Φ (S.Φ^[k] z) :=
          Function.iterate_succ_apply' _ _ _
        rw [step]
        exact transported
  simpa using all n 0

omit [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q] in
/-- Multiplicity greater than one is precisely a pair of same-fibre contacts
that remain distinct at every chronological depth, including depth zero. -/
theorem degree_gt_one_iff_persistent_contacts (z : T) (good : z ∈ S.goodSet)
    (observe : Q × B → Y) (faithful : Function.Injective observe) :
    1 < S.degree z ↔
      ∃ p ∈ S.cov z, ∃ q ∈ S.cov z,
        ∀ n : ℕ, observe (S.pmap^[n] p) ≠ observe (S.pmap^[n] q) := by
  classical
  constructor
  · intro multiple
    obtain ⟨p,hp,q,hq,distinct⟩ := (Set.one_lt_ncard (S.cov_finite z)).mp multiple
    refine ⟨p,hp,q,hq,?_⟩
    intro n equal
    exact distinct (contact_iterate_injective S z good n hp hq (faithful equal))
  · rintro ⟨p,hp,q,hq,persistent⟩
    apply (Set.one_lt_ncard (S.cov_finite z)).mpr
    refine ⟨p,hp,q,hq,?_⟩
    intro equal
    exact persistent 0 (by simp [equal])

omit [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q] in
/-- An exact method that produces observed labelled-contact coincidence for
every pair over a good point forces actual geometric multiplicity one. -/
theorem degree_eq_one_of_observed_contact_coincidence
    (z : T) (good : z ∈ S.goodSet)
    (observe : Q × B → Y) (faithful : Function.Injective observe)
    (coincides : ∀ p ∈ S.cov z, ∀ q ∈ S.cov z,
      ∃ n : ℕ, observe (S.pmap^[n] p) = observe (S.pmap^[n] q)) :
    S.degree z = 1 := by
  have at_most : S.degree z ≤ 1 := by
    by_contra h
    obtain ⟨p,hp,q,hq,persistent⟩ :=
      (degree_gt_one_iff_persistent_contacts S z good observe faithful).mp (by omega)
    obtain ⟨n,equal⟩ := coincides p hp q hq
    exact persistent n equal
  have positive : 0 < S.degree z := by
    obtain ⟨q,b,h0,h1,present⟩ := S.cover z
    exact (Set.ncard_pos (S.cov_finite z)).mpr ⟨(q,b),⟨h0,h1⟩,present⟩
  omega

/-- The row-free geometric conclusion: method-level contact coverage at all
good fibres gives degree one everywhere off the tile frontiers. -/
theorem all_off_degree_one_of_observed_contact_coverage
    (observe : Q × B → Y) (faithful : Function.Injective observe)
    (coverage : ∀ z ∈ S.goodSet, ∀ p ∈ S.cov z, ∀ q ∈ S.cov z,
      ∃ n : ℕ, observe (S.pmap^[n] p) = observe (S.pmap^[n] q)) :
    ∀ y ∈ S.Off, S.degree y = 1 := by
  obtain ⟨z,good,off⟩ := S.exists_good_off
  have one := degree_eq_one_of_observed_contact_coincidence S z good observe
    faithful (coverage z good)
  intro y hy
  exact (S.degree_eq_of_off y z hy off).trans one

/-- Existing exact seed-entry and seed-coincidence methods compose into the
general multiplicity result without a fixed computational budget. -/
theorem all_off_degree_one_of_seed_coverage
    (U : Set (Q × B)) (closed : ∀ p ∈ U, S.pmap p ∈ U)
    (entry : ∀ p ∈ S.Gam, ∃ n : ℕ, S.pmap^[n] p ∈ U)
    (merges : ∀ p ∈ U, ∀ q ∈ U, ∃ n : ℕ, S.pmap^[n] p = S.pmap^[n] q) :
    ∀ y ∈ S.Off, S.degree y = 1 := by
  apply all_off_degree_one_of_observed_contact_coverage S id Function.injective_id
  intro z _ p hp q hq
  exact eventual_coincidence_of_seed_coverage S.pmap U closed merges p q
    (entry p hp.1) (entry q hq.1)

/-- Degree one excludes actual interior overlap of distinct admissible
translated tiles; the rational positions and labels remain separate. -/
theorem translated_interiors_disjoint_of_degree_one
    (one : ∀ y ∈ S.Off, S.degree y = 1)
    (p q : Q × B) (hp : p ∈ S.Gam) (hq : q ∈ S.Gam) (distinct : p ≠ q) :
    Disjoint
      {z : T | z - S.γ p.1 ∈ interior (S.tile p.2)}
      {z : T | z - S.γ q.1 ∈ interior (S.tile q.2)} := by
  classical
  apply Set.disjoint_left.mpr
  intro z zp zq
  let U : Set T := {x | x - S.γ p.1 ∈ interior (S.tile p.2)} ∩
    {x | x - S.γ q.1 ∈ interior (S.tile q.2)}
  have openU : IsOpen U :=
    (isOpen_interior.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
  obtain ⟨x,off,inside⟩ := S.Off_gδ_dense.2.exists_mem_open openU ⟨z,zp,zq⟩
  have multiple : 1 < S.degree x :=
    (Set.one_lt_ncard (S.cov_finite x)).mpr
      ⟨p,⟨hp,interior_subset inside.1⟩,q,⟨hq,interior_subset inside.2⟩,distinct⟩
  rw [one x off] at multiple
  exact Nat.lt_irrefl 1 multiple
end Geometry

section Source
variable {A Q : Type*} [Fintype A] [DecidableEq A] [AddCommGroup Q]

/-- Keep the terminal letter alongside the exact observation. Rational
positions alone do not identify labelled contacts. -/
def observedSourceContact (I : Input A) (R : ExactPowerBasisRing)
    (weights : A → QCoordinateState R.rank) (coordinates : Q →+ Coord A)
    (p : Q × A) : QCoordinateState R.rank × A :=
  (coordinateMap I weights (coordinates p.1), p.2)

theorem observedSourceContact_injective (I : Input A) (R : ExactPowerBasisRing)
    (weights : A → QCoordinateState R.rank) (coordinates : Q →+ Coord A)
    (coordinates_faithful : Function.Injective coordinates)
    (nonzero : sourceObservation I weights ≠ 0)
    (compatible : LetterIntertwines I R weights)
    (irreducible : Irreducible (sourceOperator I).charpoly) :
    Function.Injective (observedSourceContact I R weights coordinates) := by
  intro p q equal
  apply Prod.ext
  · exact coordinates_faithful (sourceObservation_injective I R weights nonzero
      compatible irreducible (congrArg Prod.fst equal))
  · exact congrArg (fun r : QCoordinateState R.rank × A => r.2) equal
end Source

/-- Composition with the actual irreducible source observation. Coverage
means finite eventual coincidence for each same-fibre pair, with no common
budget imposed. Proving that coverage under a supplied law is separate. -/
theorem irreducible_source_degree_one_of_contact_coverage
    {A Q E T : Type*} [Fintype A] [DecidableEq A] [AddCommGroup Q]
    [Countable Q] [Fintype E] [NormedAddCommGroup T] [ProperSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (S : SelfReplicatingTiling T A E Q) (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (coordinates : Q →+ Coord A)
    (coordinates_faithful : Function.Injective coordinates)
    (nonzero : sourceObservation I weights ≠ 0)
    (compatible : LetterIntertwines I R weights)
    (irreducible : Irreducible (sourceOperator I).charpoly)
    (coverage : ∀ z ∈ S.goodSet, ∀ p ∈ S.cov z, ∀ q ∈ S.cov z,
      ∃ n : ℕ,
        observedSourceContact I R weights coordinates (S.pmap^[n] p) =
        observedSourceContact I R weights coordinates (S.pmap^[n] q)) :
    ∀ y ∈ S.Off, S.degree y = 1 :=
  all_off_degree_one_of_observed_contact_coverage S
    (observedSourceContact I R weights coordinates)
    (observedSourceContact_injective I R weights coordinates coordinates_faithful
      nonzero compatible irreducible) coverage

#print axioms degree_gt_one_iff_persistent_contacts
#print axioms eventual_coincidence_of_seed_coverage
#print axioms all_off_degree_one_of_seed_coverage
#print axioms all_off_degree_one_of_observed_contact_coverage
#print axioms translated_interiors_disjoint_of_degree_one
#print axioms observedSourceContact_injective
#print axioms irreducible_source_degree_one_of_contact_coverage
end Foundations.Substitutions.ComponentActions
