import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics.BalancedState
import Foundations.Substitutions.Dynamics
import Foundations.RauzyAdelic
import Foundations.AdelicPowerBasis
import Foundations.PrimeIdealLattices
import Foundations.RauzyBoundaryGraph
import Foundations.RauzyCentralTile
import Foundations.RauzyTiling
import Foundations.FiniteDescent
import Foundations.CentralTileGeometricBridge
import Foundations.ErgodicWindowCoincidence

/-!
# Natural-extension dynamics and its return-vector / flow-spectrum layer

The `NaturalExtension` inverse-limit-of-a-self-map apparatus (`backward`,
`forward`, `shiftEquiv`, `map`/`mapEquiv` transport along a semiconjugacy,
extensionality) and everything built generically on top of it: return-vector
level naturality, natural-extension windows, affine-prefix/first-entry/
history-exhaustion views, the recurrence carrier, flow spectra, the
Minervino–Thuswaldner non-unimodular inverse-limit target, geometric
realization, degree-one measure bridges, exclusive-region geometry, and the
replay-to-geometry certificate.

Promoted from the former `BargeKwapiszGeometricTheory` scratch workbench (the
"Core §§2–21 geometric and dynamical substrate", rounds ~121–150); that retired file is
provenance, not a dependency.  The organization follows Barge--Kwapisz for the
natural-extension/return-vector/flow-spectrum route and Minervino--Thuswaldner where the
non-unit inverse-limit target enters.  Every declaration retained here was separated from
one-substitution-specific data.  It builds on `Foundations.CentralTileGeometricBridge`
for `RealFlow`, `IsFlowEigenfunction`, `IntegralMatrixInverse`, and the
homoclinic-return/Fourier-dual/duality-isomorphism layer (§§9,11–13,15–17).
-/

open scoped BigOperators Matrix
open Foundations (PairwiseNoncoincident PairwiseNoncoincident.mono finiteFiber
  mem_finiteFiber noncoincident_family_card_le_fiber)

namespace Foundations

open Foundations.Substitutions.Dynamics.BalancedEnumeration

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.FiniteAdelicCarrier.Executable

@[ext] structure NaturalExtension {X : Type*} (f : X → X) where
  coord : ℕ → X
  bond : ∀ n, f (coord (n + 1)) = coord n

/-- Drop coordinate zero: the inverse-limit backward shift. -/
def NaturalExtension.backward {X : Type*} {f : X → X}
    (x : NaturalExtension f) : NaturalExtension f where
  coord n := x.coord (n + 1)
  bond n := by
    simpa [add_assoc] using x.bond (n + 1)

/-- Prepend the forward image of coordinate zero. -/
def NaturalExtension.forward {X : Type*} {f : X → X}
    (x : NaturalExtension f) : NaturalExtension f where
  coord
    | 0 => f (x.coord 0)
    | n + 1 => x.coord n
  bond
    | 0 => rfl
    | n + 1 => x.bond n

theorem NaturalExtension.forward_backward
    {X : Type*} {f : X → X} (x : NaturalExtension f) :
    x.backward.forward = x := by
  ext n
  cases n with
  | zero => simpa [NaturalExtension.backward, NaturalExtension.forward] using x.bond 0
  | succ n => rfl

theorem NaturalExtension.backward_forward
    {X : Type*} {f : X → X} (x : NaturalExtension f) :
    x.forward.backward = x := by
  ext n
  rfl

/-- The natural extension shift is an actual equivalence even when `f` itself
is not invertible.  This is the basic inverse-limit mechanism used in §21. -/
def NaturalExtension.shiftEquiv {X : Type*} (f : X → X) :
    NaturalExtension f ≃ NaturalExtension f where
  toFun := NaturalExtension.forward
  invFun := NaturalExtension.backward
  left_inv := NaturalExtension.backward_forward
  right_inv := NaturalExtension.forward_backward


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! §2: quotient-ready re-pointing algebra. -/

/-! §3: finite boundary dynamics. -/

omit [DecidableEq A] in
/-- Every self-map of a finite alphabet has an eventual collision along each
forward orbit.  This is the finite combinatorial input behind the boundary
orbit arguments used for prefix/suffix coincidences. -/
theorem finite_orbit_collision (f : A → A) (a : A) :
    ∃ m n : ℕ, m < n ∧ (f^[m]) a = (f^[n]) a := by
  let g : Fin (Fintype.card A + 1) → A := fun i => (f^[i.1]) a
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hc := Fintype.card_le_of_injective g hinj
    simp at hc
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i,j,hg,hij⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i.1, j.1, hlt, hg⟩
  · exact ⟨j.1, i.1, hgt, hg.symm⟩

/-! §4: period subgroups along an orbit. -/

theorem periodSubgroup_flow_orbit
    {X : Type*} (T : RealFlow X) (s : ℝ) (x : X) :
    T.periodSubgroup (T.act s x) = T.periodSubgroup x := by
  ext t
  constructor
  · intro ht
    have ht' : T.act t (T.act s x) = T.act s x := ht
    have h := congrArg (T.act (-s)) ht'
    simp only [← T.add_act] at h
    ring_nf at h
    show T.act t x = x
    rwa [T.zero_act] at h
  · intro ht
    have ht' : T.act t x = x := ht
    show T.act t (T.act s x) = T.act s x
    rw [← T.add_act]
    have hcomm : (t + s : ℝ) = s + t := by ring
    rw [hcomm, T.add_act, ht']

/-! §5–6: integral incidence automorphisms. -/

/-- An integral inverse turns an integer matrix into a genuine lattice
equivalence, the object that descends to the canonical torus automorphism. -/
def integralMatrixInverse_toEquiv
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) :
    (A → ℤ) ≃ (A → ℤ) where
  toFun := M.mulVec
  invFun := U.inv.mulVec
  left_inv := U.inv_mulVec
  right_inv := U.mulVec_inv

theorem integralMatrixInverse_map_zsmul
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℤ) (x : A → ℤ) :
    integralMatrixInverse_toEquiv U (n • x) =
      n • integralMatrixInverse_toEquiv U x := by
  funext a
  show M.mulVec (n • x) a = n • M.mulVec x a
  unfold Matrix.mulVec dotProduct
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-! §7–8: coincidence is inflation-monotone. -/

/-! §9: conjugating eigenfunctions. -/

/-- Flow eigenfunctions pull back through a flow conjugacy without changing
frequency. -/
theorem IsFlowEigenfunction.comp_equivariant
    {X Y : Type*} (T : RealFlow X) (S : RealFlow Y)
    (e : X → Y) (he : ∀ t x, e (T.act t x) = S.act t (e x))
    {α : ℝ} {f : Y → ℂ}
    (hf : IsFlowEigenfunction S α f) :
    IsFlowEigenfunction T α (f ∘ e) := by
  intro t x
  simp only [Function.comp_apply, he]
  exact hf t (e x)

/-! §10: coincidence rank on finite fibers. -/

/-- Maximum size of a pairwise noncoincident family in a finite fiber. -/
noncomputable def finiteCoincidenceRank
    {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (R : X → X → Prop) [DecidableRel R] (h : X → Y) (y : Y) : ℕ :=
  haveI := Classical.decPred (fun s : Finset X => PairwiseNoncoincident R s)
  ((finiteFiber h y).powerset.filter
    (fun s => PairwiseNoncoincident R s)).sup Finset.card

theorem finiteCoincidenceRank_le_fiber
    {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (R : X → X → Prop) [DecidableRel R] (h : X → Y) (y : Y) :
    finiteCoincidenceRank R h y ≤ (finiteFiber h y).card := by
  unfold finiteCoincidenceRank
  apply Finset.sup_le
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_powerset] at hs
  exact Finset.card_le_card hs.1

/-! §11: stable relation is transitive. -/

section StableMetric
variable {X : Type*} [PseudoMetricSpace X]

theorem StableRelated.trans
    (S : InflationFlowSystem X) {x y z : X}
    (hxy : StableRelated S x y) (hyz : StableRelated S y z) :
    StableRelated S x z := by
  unfold StableRelated at *
  have hsum :
      Filter.Tendsto
        (fun n : ℕ =>
          dist ((S.inflate^[n]) x) ((S.inflate^[n]) y) +
          dist ((S.inflate^[n]) y) ((S.inflate^[n]) z))
        Filter.atTop (nhds 0) := by
    simpa using hxy.add hyz
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => dist_nonneg)
    (Filter.Eventually.of_forall fun n => dist_triangle _ _ _) hsum

end StableMetric

/-! §12: basis generation is stable under integral automorphisms. -/

theorem addSubgroup_eq_top_of_preimage_basis_mem
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ))
    (hforward : ∀ x ∈ H, M.mulVec x ∈ H)
    (hbasis : ∀ a, U.inv.mulVec (intBasis a) ∈ H) :
    H = ⊤ := by
  apply addSubgroup_eq_top_of_basis_mem H
  intro a
  have hmem := hforward (U.inv.mulVec (intBasis a)) (hbasis a)
  simpa [U.mulVec_inv] using hmem

/-! §13: Fourier annihilators of generated return modules. -/

theorem mem_FourierAnnihilator_zmultiples
    (r α : ℝ) :
    α ∈ FourierAnnihilator (AddSubgroup.zmultiples r) ↔
      IsIntegralReal (α * r) := by
  constructor
  · intro h
    exact h r (by simp)
  · intro h t ht
    rcases ht with ⟨n, rfl⟩
    rcases h with ⟨m, hm⟩
    refine ⟨n * m, ?_⟩
    show α * (n • r) = ((n * m : ℤ) : ℝ)
    rw [zsmul_eq_mul, ← mul_assoc, mul_comm α (n:ℝ), mul_assoc, hm]
    norm_num

/-! §14: stable projection is idempotent. -/

/-! §15: conjugacy transports periodic points. -/

/-- A dynamical conjugacy transports periodic points exactly. -/
theorem dynamicalConjugacy_periodic_iff
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g) (n : ℕ) (x : X) :
    (f^[n]) x = x ↔ (g^[n]) (C.equiv x) = C.equiv x := by
  rw [← C.intertwine_iterate]
  exact C.equiv.injective.eq_iff.symm

/-! §16: commuting actions transport periods in both directions. -/

theorem period_mem_along_commuting_orbit
    {X : Type*} (T S : RealFlow X)
    (hcomm : ActionsCommute T S)
    {t s : ℝ} {x : X}
    (ht : t ∈ T.periodSubgroup x) :
    t ∈ T.periodSubgroup (S.act s x) := by
  rw [periodSubgroup_eq_along_commuting_orbit T S hcomm s x]
  exact ht

/-! §17: balanced-pair children and finite certificates. -/

/-- A finite list is closed under a child relation when every child of every
listed state is listed.  This is deliberately not declared as `List.ChildClosed`:
`List` is a core type outside `Scratch.BargeKwapisz`, so such a declaration
would create a new local `List` namespace rather than extend the core one. -/
def ChildClosed {State : Type*} (child : State → State → Prop)
    (L : List State) : Prop :=
  ∀ s ∈ L, ∀ t, child s t → t ∈ L

theorem ChildClosed.transGen_mem
    {State : Type*} {child : State → State → Prop}
    {L : List State} (hclosed : ChildClosed child L)
    {s t : State} (hs : s ∈ L)
    (hst : Relation.TransGen child s t) :
    t ∈ L := by
  induction hst with
  | single h => exact hclosed s hs _ h
  | tail hxy hyz ih =>
      exact hclosed _ ih _ hyz

/-- For a finite closed state list, the actual offspring set is finite. -/
theorem finite_offspring_of_closed_list
    {State : Type*} [DecidableEq State] {child : State → State → Prop}
    (L : List State) (hclosed : ChildClosed child L)
    (s : State) (hs : s ∈ L) :
    Set.Finite {t | Relation.TransGen child s t} := by
  apply Set.Finite.subset L.toFinset.finite_toSet
  intro t ht
  simp only [List.coe_toFinset, Set.mem_ofPred_eq]
  exact hclosed.transGen_mem hs ht

/-! §18: stable prefix cocycle. -/

/-! §19: strong-coincidence witnesses.

The coincidence notions and prefix--suffix geometry here follow the Arnoux--Ito,
Canterini--Siegel, and Barge--Kwapisz treatments of dominant-contracting substitutions.  Where the
first-entry organization below follows Nakaishi's Proposition 4 argument, that dependence
is mathematical attribution rather than a new coincidence principle.  The formalization
makes the witness data proof-relevant so that later executable searches can return the
objects required by the corresponding mathematical statement.
-/


/-! §19b: finite balanced-pair enumeration and closure certificates.

This block turns the balanced-pair offspring relation into finite proof data: a computed
state set is certified to contain the seed, to be closed under every mathematical child,
and, when a decreasing rank is supplied, to reach coincidence.  The point of the
executable enumeration is therefore not merely to search for examples; it constructs a
finite witness for the closure/reachability statements used in the Barge--Kwapisz
argument.
-/

/-! §20: suffix-code dual of prefix recognizability. -/

/-! §21: natural-extension coordinates are forced by coordinate zero forward. -/

theorem NaturalExtension.coord_zero_forward
    {X : Type*} {f : X → X} (x : NaturalExtension f) (n : ℕ) :
    (f^[n]) (x.coord n) = x.coord 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, x.bond n]
      exact ih

open BalancedEnumeration
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! §§2,7–8: close the exact letter-alignment seam for strand substitution. -/

/-! §§3–4: finite boundary dynamics and periodic points. -/

omit [DecidableEq A] in
/-- A collision in a finite forward orbit produces a genuinely periodic point
on that orbit, with explicitly positive period `n-m`. -/
theorem finite_orbit_has_periodic_tail (f : A → A) (a : A) :
    ∃ m p : ℕ, 0 < p ∧ (f^[p]) ((f^[m]) a) = (f^[m]) a := by
  rcases finite_orbit_collision f a with ⟨m,n,hmn,hEq⟩
  refine ⟨m, n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  rw [← Function.iterate_add_apply]
  have hmn' : n - m + m = n := Nat.sub_add_cancel (Nat.le_of_lt hmn)
  simpa [hmn'] using hEq.symm

/-! §§5–6,12: lattice automorphisms transport generated return modules. -/

/-- The image of an additive subgroup under an integral incidence
automorphism, written without committing to the eventual Foundations module. -/
def latticeImage
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) : AddSubgroup (A → ℤ) where
  carrier := {x | U.inv.mulVec x ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simpa [Matrix.mulVec_add] using H.add_mem hx hy
  neg_mem' := by
    intro x hx
    show U.inv.mulVec (-x) ∈ H
    rw [Matrix.mulVec_neg]
    exact H.neg_mem hx

theorem mem_latticeImage_iff
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) (x : A → ℤ) :
    x ∈ latticeImage U H ↔ U.inv.mulVec x ∈ H := Iff.rfl

theorem latticeImage_preimage
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) (x : A → ℤ) :
    M.mulVec x ∈ latticeImage U H ↔ x ∈ H := by
  simp [latticeImage, U.inv_mulVec]

/-! §§11–13: homoclinic returns and Fourier modules. -/

/-- Stable relation is preserved by applying any fixed number of inflations. -/
theorem StableRelated.iterate
    {X : Type*} [PseudoMetricSpace X]
    (S : InflationFlowSystem X) {x y : X}
    (h : StableRelated S x y) (k : ℕ) :
    StableRelated S ((S.inflate^[k]) x) ((S.inflate^[k]) y) := by
  unfold StableRelated at *
  have heq : (fun n : ℕ =>
      dist ((S.inflate^[n]) ((S.inflate^[k]) x)) ((S.inflate^[n]) ((S.inflate^[k]) y))) =
      (fun n : ℕ => dist ((S.inflate^[n + k]) x) ((S.inflate^[n + k]) y)) := by
    funext n
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
  rw [heq]
  exact h.comp (Filter.tendsto_add_atTop_nat k)

/-- A homoclinic return remains homoclinic after inflation, with its return
time scaled by the expansion factor. -/
theorem homoclinicReturn_inflate
    {X : Type*} [PseudoMetricSpace X]
    (S : InflationFlowSystem X) {x : X} {t : ℝ}
    (ht : t ∈ homoclinicReturnSet S x) :
    S.lambda * t ∈ homoclinicReturnSet S (S.inflate x) := by
  unfold homoclinicReturnSet at *
  show StableRelated S (S.inflate x) (S.act (S.lambda * t) (S.inflate x))
  rw [← S.inflate_flow]
  simpa using StableRelated.iterate S ht 1

/-! §§14–16: commuting actions and stabilizers. -/

/-- For commuting actions, every stable-action translate has the same
Euclidean stabilizer.  This is the algebraic core of the stabilizer argument
in Proposition 16.1. -/
theorem stabilizer_eq_of_commuting_actions
    {X : Type*} (Eu Es : RealFlow X)
    (hcomm : ∀ u s x, Eu.act u (Es.act s x) = Es.act s (Eu.act u x))
    (s : ℝ) (x : X) :
    Eu.periodSubgroup (Es.act s x) = Eu.periodSubgroup x := by
  ext u
  constructor
  · intro hu
    have hu' : Eu.act u (Es.act s x) = Es.act s x := hu
    have h := congrArg (Es.act (-s)) hu'
    simp only [hcomm, ← Es.add_act] at h
    have heq : (-s + s : ℝ) = 0 := by ring
    rw [heq, Es.zero_act, Es.zero_act] at h
    exact h
  · intro hu
    have hu' : Eu.act u x = x := hu
    show Eu.act u (Es.act s x) = Es.act s x
    rw [hcomm, hu']

/-! §17: finite balanced-pair certificates with coincidence reachability. -/


/-! §§18–19: projected prefix translations. -/

/-! §20: code hypotheses and one-letter desubstitution uniqueness. -/

/-! §21: natural-extension coordinate transport. -/

/-- A map commuting with bonding maps acts coordinatewise on natural
extensions. -/
def NaturalExtension.map
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X → Y) (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) : NaturalExtension g where
  coord n := e (x.coord n)
  bond n := by
    rw [← he, x.bond]

theorem NaturalExtension.map_forward
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X → Y) (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) :
    NaturalExtension.map e he x.forward =
      (NaturalExtension.map e he x).forward := by
  ext n
  cases n with
  | zero => exact he _
  | succ n => rfl

open BalancedEnumeration
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! §§2,7–8: coincidence is persistent under every further inflation. -/

/-! §§3–4: periodic boundary data survives passage to an iterate. -/

omit [Fintype A] [DecidableEq A] in
theorem periodic_tail_fixed_by_multiple
    (f : A → A) {x : A} {p : ℕ}
    (hp : (f^[p]) x = x) (q : ℕ) :
    (f^[q*p]) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]

/-! §§5–6,12: integral lattice automorphisms really give inverse subgroup
transports.  This is the algebra needed when return modules are moved through
the incidence action. -/

def latticePreimage
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) : AddSubgroup (A → ℤ) where
  carrier := {x | M.mulVec x ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simpa [Matrix.mulVec_add] using H.add_mem hx hy
  neg_mem' := by
    intro x hx
    show M.mulVec (-x) ∈ H
    rw [Matrix.mulVec_neg]
    exact H.neg_mem hx

theorem latticePreimage_latticeImage
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) :
    latticePreimage U (latticeImage U H) = H := by
  ext x
  simp [latticePreimage, latticeImage, U.inv_mulVec]

theorem latticeImage_latticePreimage
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) :
    latticeImage U (latticePreimage U H) = H := by
  ext x
  simp [latticePreimage, latticeImage, U.mulVec_inv]

/-! §9: eigenfunctions and factors. -/

theorem eigenfunction_iterate
    {X : Type*} (T : X → X) (f : X → ℂ) (z : ℂ)
    (h : ∀ x, f (T x) = z * f x) :
    ∀ n x, f ((T^[n]) x) = z^n * f x
  | 0, x => by simp
  | n+1, x => by
      rw [Function.iterate_succ_apply', h, eigenfunction_iterate T f z h n]
      ring

/-! §§11–13: homoclinic return sets are stable under all inflation powers. -/

theorem homoclinicReturn_inflate_iterate
    {X : Type*} [PseudoMetricSpace X]
    (S : InflationFlowSystem X) {x : X} {t : ℝ}
    (ht : t ∈ homoclinicReturnSet S x) :
    ∀ n, S.lambda^n * t ∈
      homoclinicReturnSet S ((S.inflate^[n]) x)
  | 0 => by simpa using ht
  | n+1 => by
      rw [pow_succ', mul_assoc,
        show (S.inflate^[n+1]) x = S.inflate ((S.inflate^[n]) x) from
          Function.iterate_succ_apply' S.inflate n x]
      exact homoclinicReturn_inflate S
        (homoclinicReturn_inflate_iterate S ht n)

/-! §§14–16: stabilizers are constant on the full orbit of a commuting
transverse action. -/

theorem stabilizer_eq_of_commuting_actions_iterate
    {X : Type*} (Eu Es : RealFlow X)
    (hcomm : ∀ u s x, Eu.act u (Es.act s x) = Es.act s (Eu.act u x))
    (s : ℝ) (x : X) :
    Eu.periodSubgroup (Es.act s x) = Eu.periodSubgroup x :=
  stabilizer_eq_of_commuting_actions Eu Es hcomm s x

theorem period_mem_after_commuting_translate
    {X : Type*} (Eu Es : RealFlow X)
    (hcomm : ∀ u s x, Eu.act u (Es.act s x) = Es.act s (Eu.act u x))
    {u s : ℝ} {x : X} (hu : u ∈ Eu.periodSubgroup x) :
    u ∈ Eu.periodSubgroup (Es.act s x) := by
  rw [stabilizer_eq_of_commuting_actions Eu Es hcomm s x]
  exact hu

/-! §17: turn a ranked finite certificate into the precise reachability
property used by the balanced-pair algorithm. -/

namespace BalancedEnumeration

end BalancedEnumeration

/-! §18: stable projection kills Perron-direction displacement. -/

/-! §20: prefix/suffix code hypotheses are preserved by restricting to
actually occurring image words. -/

/-! §21: natural-extension maps compose exactly. -/

theorem NaturalExtension.map_id
    {X : Type*} {f : X → X} (x : NaturalExtension f) :
    NaturalExtension.map (g := f) id (fun _ => rfl) x = x := by
  ext n
  rfl

theorem NaturalExtension.map_comp
    {X Y Z : Type*} {f : X → X} {g : Y → Y} {h : Z → Z}
    (e : X → Y) (k : Y → Z)
    (he : ∀ x, e (f x) = g (e x))
    (hk : ∀ y, k (g y) = h (k y))
    (x : NaturalExtension f) :
    NaturalExtension.map k hk (NaturalExtension.map e he x) =
      NaturalExtension.map (k ∘ e)
        (fun x => by simp only [Function.comp_apply, he, hk]) x := by
  ext n
  rfl


open BalancedEnumeration
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§2, 7–8. Coincidence persists through every later inflation level
========================================================================= -/

/-! =========================================================================
§3. Finite boundary dynamics produces periodic tails
========================================================================= -/

omit [Fintype A] [DecidableEq A] in
/-- A periodic boundary state is fixed by every multiple of one period. -/
theorem periodic_fixed_by_multiple
    (f : A → A) {x : A} {p : ℕ}
    (hp : (f^[p]) x = x) (q : ℕ) :
    (f^[q * p]) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]

/-! =========================================================================
§§5–6,12. Unimodular incidence transport of return modules
========================================================================= -/

@[simp] theorem latticeImage_top
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) :
    latticeImage U (⊤ : AddSubgroup (A → ℤ)) = ⊤ := by
  ext x
  simp [latticeImage]

@[simp] theorem latticePreimage_top
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) :
    latticePreimage U (⊤ : AddSubgroup (A → ℤ)) = ⊤ := by
  ext x
  simp [latticePreimage]

/-- Generation of the whole return lattice is invariant under a unimodular
incidence automorphism. -/
theorem latticeImage_eq_top_iff
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) :
    latticeImage U H = ⊤ ↔ H = ⊤ := by
  constructor
  · intro h
    have h' := congrArg (latticePreimage U) h
    simpa [latticePreimage_latticeImage] using h'
  · rintro rfl
    exact latticeImage_top U

/-! =========================================================================
§9. Algebra of flow eigenfunctions
========================================================================= -/

/-- Complex conjugation negates a real flow eigenfrequency. -/
theorem IsFlowEigenfunction.conj
    {X : Type*} {T : RealFlow X} {α : ℝ} {f : X → ℂ}
    (hf : IsFlowEigenfunction T α f) :
    IsFlowEigenfunction T (-α) (fun x => star (f x)) := by
  intro t x
  show star (f (T.act t x)) = circleCharacter (-α) t * star (f x)
  rw [hf, star_mul']
  congr 1
  unfold circleCharacter
  rw [show star (Complex.exp (2 * Real.pi * Complex.I * (α * t))) =
      Complex.exp (star (2 * Real.pi * Complex.I * (α * t))) from
    (Complex.exp_conj _).symm]
  congr 1
  simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-! =========================================================================
§§11–13. Homoclinic returns under all inflation powers
========================================================================= -/

/-! =========================================================================
§§14–16. Stabilizers under commuting Eu/Es actions
========================================================================= -/

theorem period_iff_after_commuting_translate
    {X : Type*} (Eu Es : RealFlow X)
    (hcomm : ∀ u s x,
      Eu.act u (Es.act s x) = Es.act s (Eu.act u x))
    (u s : ℝ) (x : X) :
    u ∈ Eu.periodSubgroup (Es.act s x) ↔
      u ∈ Eu.periodSubgroup x := by
  rw [stabilizer_eq_of_commuting_actions Eu Es hcomm s x]

/-! =========================================================================
§17. Finite balanced-pair transition graphs
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

abbrev State := BalancedEnumeration.State (A := A)

/-- Coincidence states for the balanced-pair graph are the diagonal singleton pairs
`([a],[a])`. -/
def IsCoincidence (p : State (A := A)) : Prop :=
  ∃ a : A, p = ([a], [a])

/-! The converse certification direction: if the genuine offspring set is
finite, adjoining the seed yields a finite child-closed certificate.  This
shows the finite-certificate notion is not merely sufficient; it exactly
captures finiteness of the positive offspring closure. -/

end BalancedGraph

/-! =========================================================================
§17 / generalized multinacci.  Source-mined universal strong coincidence
========================================================================= -/

namespace CommonHeadCoincidence


end CommonHeadCoincidence

/-! A fully internalized generalized-multinacci family.

We parameterize the dimension as `d+2` and the zero multiplicity as `m+1`, so
the mathematical side conditions `dimension ≥ 2` and `multiplicity ≥ 1` are
built into the type.  The corresponding regression rule is

    sigma(i) = 0^(m+1) (i+1)    for i < d+1
    sigma(d+1) = 0.

The strong-coincidence regression checks dimensions 2..24 and
multiplicities 1..8 (184 instances); the Lean theorem below proves the common
depth-one witness uniformly for every `d,m`, so those finite executions are
diagnostics rather than trusted proof.
-/


/-! =========================================================================
§18. Stable Rauzy-prefix geometry factors through abelianization
========================================================================= -/

/-! =========================================================================
§20. Prefix/suffix code consequences used by recognizability
========================================================================= -/

/-! =========================================================================
§21. Natural-extension functoriality and conjugacy
========================================================================= -/

theorem NaturalExtension.map_injective
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X → Y) (he : ∀ x, e (f x) = g (e x))
    (hinj : Function.Injective e) :
    Function.Injective (NaturalExtension.map e he) := by
  intro x y hxy
  ext n
  apply hinj
  exact congrArg (fun z => z.coord n) hxy

/-- A genuine conjugacy of bonding maps induces an equivalence of their
inverse limits.  This is the reusable categorical core of Appendix §21. -/
def NaturalExtension.mapEquiv
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x)) :
    NaturalExtension f ≃ NaturalExtension g where
  toFun := NaturalExtension.map e he
  invFun := NaturalExtension.map e.symm (by
    intro y
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    rw [he]
    simp)
  left_inv := by
    intro x
    ext n
    simp [NaturalExtension.map]
  right_inv := by
    intro y
    ext n
    simp [NaturalExtension.map]

/-- The induced inverse-limit equivalence conjugates the natural-extension
forward shifts. -/
theorem NaturalExtension.mapEquiv_forward
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) :
    NaturalExtension.mapEquiv e he x.forward =
      (NaturalExtension.mapEquiv e he x).forward := by
  exact NaturalExtension.map_forward e he x

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§3, 11 and Nakaishi Proposition 4: the first-entry carrier
========================================================================= -/

namespace FirstEntryCarrier

variable {Ω : Type*}

/-- The `n`th genuine first-entry piece for a sequence of hit sets: hit at
time `n`, but at no selected earlier time.

Using `Fin n` rather than an informal "first return" predicate makes the
pairwise-disjoint partition theorem below completely explicit. -/
def firstEntry (hit : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  hit n \ ⋃ k : Fin n, hit k.1

theorem firstEntry_subset_hit
    (hit : ℕ → Set Ω) (n : ℕ) :
    firstEntry hit n ⊆ hit n := by
  intro x hx
  exact hx.1

theorem firstEntry_avoids_earlier
    (hit : ℕ → Set Ω) {m n : ℕ} (hmn : m < n) :
    Disjoint (firstEntry hit n) (hit m) := by
  rw [Set.disjoint_left]
  intro x hxn hxm
  exact hxn.2 (Set.mem_iUnion.2
    ⟨⟨m, hmn⟩, hxm⟩)

theorem firstEntry_unique
    (hit : ℕ → Set Ω) {x : Ω} {m n : ℕ}
    (hm : x ∈ firstEntry hit m)
    (hn : x ∈ firstEntry hit n) :
    m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact (Set.disjoint_left.1
      (firstEntry_avoids_earlier hit hmn)) hn hm.1
  · exact (Set.disjoint_left.1
      (firstEntry_avoids_earlier hit hnm)) hm hn.1

theorem firstEntry_pairwise_disjoint
    (hit : ℕ → Set Ω) :
    Set.Pairwise (Set.univ : Set ℕ)
      (fun m n => Disjoint (firstEntry hit m) (firstEntry hit n)) := by
  intro m _ n _ hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  exact hmn (firstEntry_unique hit hxm hxn)

/-- Every point which ever hits has a genuine least first-entry time. -/
theorem exists_firstEntry_of_exists_hit
    (hit : ℕ → Set Ω) {x : Ω}
    (h : ∃ n, x ∈ hit n) :
    ∃ n, x ∈ firstEntry hit n := by
  classical
  let n := Nat.find h
  refine ⟨n, Nat.find_spec h, ?_⟩
  intro hx
  rcases Set.mem_iUnion.1 hx with ⟨k, hk⟩
  exact Nat.find_min h k.2 hk

/-- The first-entry pieces partition exactly the points which ever hit. -/
theorem iUnion_firstEntry
    (hit : ℕ → Set Ω) :
    (⋃ n, firstEntry hit n) = ⋃ n, hit n := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n, hn.1⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    rcases exists_firstEntry_of_exists_hit hit ⟨n, hn⟩ with ⟨k, hk⟩
    exact Set.mem_iUnion.2 ⟨k, hk⟩

/-- The set-theoretic carrier underlying the Proposition 4 first-entry route.
No recurrence theorem is bundled into the structure: recurrence/completeness
is a property proved separately. -/
structure System (Ω : Type*) where
  base : Set Ω
  hit : ℕ → Set Ω

def System.firstPiece (S : System Ω) (n : ℕ) : Set Ω :=
  S.base ∩ firstEntry S.hit n

def System.hitUnion (S : System Ω) : Set Ω :=
  S.base ∩ ⋃ n, S.hit n

theorem System.firstPiece_subset_base
    (S : System Ω) (n : ℕ) :
    S.firstPiece n ⊆ S.base := by
  intro x hx
  exact hx.1

theorem System.firstPiece_pairwise_disjoint
    (S : System Ω) :
    Set.Pairwise (Set.univ : Set ℕ)
      (fun m n => Disjoint (S.firstPiece m) (S.firstPiece n)) := by
  intro m _ n _ hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  exact hmn (firstEntry_unique S.hit hxm.2 hxn.2)

theorem System.iUnion_firstPiece
    (S : System Ω) :
    (⋃ n, S.firstPiece n) = S.hitUnion := by
  ext x
  simp only [System.firstPiece, System.hitUnion, Set.mem_iUnion,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨n, hb, hn⟩
    exact ⟨hb, n, hn.1⟩
  · rintro ⟨hb, n, hn⟩
    rcases exists_firstEntry_of_exists_hit S.hit ⟨n, hn⟩ with ⟨k, hk⟩
    exact ⟨k, hb, hk⟩

/-- Exact recurrence/completeness of the selected return channels, at every
point of the specified base. -/
def System.Complete (S : System Ω) : Prop :=
  S.base ⊆ ⋃ n, S.hit n

theorem System.iUnion_firstPiece_eq_base
    (S : System Ω) (hS : S.Complete) :
    (⋃ n, S.firstPiece n) = S.base := by
  rw [S.iUnion_firstPiece]
  apply Set.inter_eq_left.2
  exact hS

/-- Measurable first-entry carrier used in Proposition 4.  The recurrence
hypothesis is explicitly `ae` with respect to the restricted base measure,
matching the first-entry proof route rather than pretending every point returns. -/
structure MeasurableSystem
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    extends System Ω where
  base_measurable : MeasurableSet base
  hit_measurable : ∀ n, MeasurableSet (hit n)
  ae_hit : ∀ᵐ x ∂(μ.restrict base), ∃ n, x ∈ hit n

theorem MeasurableSystem.firstEntry_measurable
    [MeasurableSpace Ω] {μ : Measure Ω}
    (S : MeasurableSystem Ω μ) (n : ℕ) :
    MeasurableSet (firstEntry S.hit n) := by
  apply (S.hit_measurable n).diff
  exact MeasurableSet.iUnion fun k => S.hit_measurable k.1

theorem MeasurableSystem.firstPiece_measurable
    [MeasurableSpace Ω] {μ : Measure Ω}
    (S : MeasurableSystem Ω μ) (n : ℕ) :
    MeasurableSet (S.toSystem.firstPiece n) := by
  exact S.base_measurable.inter (S.firstEntry_measurable n)

end FirstEntryCarrier

/-! =========================================================================
§§5–6, 12, 18: completed p-adic semantic realization
========================================================================= -/

namespace PadicReturnCarrier

variable (p : ℕ) [Fact p.Prime]

end PadicReturnCarrier

/-! =========================================================================
§18. Finite affine Rauzy recursion before taking the attractor limit
========================================================================= -/

namespace RauzyAffinePrefix

variable {E Edge : Type*} [AddCommMonoid E]

/-- The finite affine realization of an address.  Defining it by the same
head/tail recursion as the convergent Rauzy series makes the exact affine
equation available before any analytic convergence theorem is invoked. -/
def realizePrefix
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) : ℕ → E
  | 0 => 0
  | n + 1 =>
      digit (addr 0) +
        h (realizePrefix h digit (fun k => addr (k + 1)) n)

@[simp] theorem realizePrefix_zero
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) :
    realizePrefix h digit addr 0 = 0 :=
  rfl

@[simp] theorem realizePrefix_succ
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) :
    realizePrefix h digit addr (n + 1) =
      digit (addr 0) +
        h (realizePrefix h digit (fun k => addr (k + 1)) n) :=
  rfl

theorem realizePrefix_one
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) :
    realizePrefix h digit addr 1 = digit (addr 0) := by
  simp [realizePrefix]

/-- If two addresses have the same first `n` digits, their finite Rauzy
realizations agree through level `n`. -/
theorem realizePrefix_congr
    (h : E →+ E) (digit : Edge → E)
    {a b : ℕ → Edge} :
    ∀ n, (∀ k < n, a k = b k) →
      realizePrefix h digit a n =
        realizePrefix h digit b n
  | 0, _ => rfl
  | n + 1, hab => by
      rw [realizePrefix_succ, realizePrefix_succ, hab 0 (Nat.zero_lt_succ n)]
      congr 1
      congr 1
      apply realizePrefix_congr h digit n
      intro k hk
      exact hab (k + 1) (Nat.succ_lt_succ hk)

end RauzyAffinePrefix

/-! =========================================================================
§9. Flow eigenfrequencies form the expected additive algebra
========================================================================= -/

namespace FlowSpectrum

variable {X : Type*} (T : RealFlow X)

/-- Frequencies represented by nonzero continuous eigenfunctions would form
the dynamical spectrum.  At the algebraic level, multiplication adds
frequencies. -/
theorem add
    {α β : ℝ} {f g : X → ℂ}
    (hf : IsFlowEigenfunction T α f)
    (hg : IsFlowEigenfunction T β g) :
    IsFlowEigenfunction T (α + β) (fun x => f x * g x) :=
  hf.mul hg

/-- Complex conjugation supplies the inverse frequency. -/
theorem neg
    {α : ℝ} {f : X → ℂ}
    (hf : IsFlowEigenfunction T α f) :
    IsFlowEigenfunction T (-α) (fun x => star (f x)) :=
  IsFlowEigenfunction.conj hf

end FlowSpectrum

/-! =========================================================================
§§11–13. Exact return vectors and generated return lattices
========================================================================= -/

/-- A full-rank return lattice remains full-rank after a unimodular incidence
step, in both forward and inverse directions. -/
theorem latticeImage_eq_top_iff'
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (H : AddSubgroup (A → ℤ)) :
    latticeImage U H = ⊤ ↔ H = ⊤ :=
  latticeImage_eq_top_iff U H

/-! =========================================================================
§§14–16. Commutation is stable under dynamical conjugacy
========================================================================= -/

/-- Transporting two commuting real actions through the same equivalence
preserves commutation. -/
theorem actionsCommute_transport
    {X Y : Type*} (e : X ≃ Y) (T S : RealFlow X)
    (h : ActionsCommute T S) :
    ActionsCommute (T.transport e) (S.transport e) := by
  intro t s y
  show e (T.act t (e.symm (e (S.act s (e.symm y))))) =
      e (S.act s (e.symm (e (T.act t (e.symm y)))))
  simp only [Equiv.symm_apply_apply]
  congr 1
  exact h t s (e.symm y)

/-! =========================================================================
§17. Graph certificate bookkeeping: exact successors imply closure
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

end BalancedGraph

/-! =========================================================================
§20. Prefix-code recognizability: no image can hide inside another
========================================================================= -/

/-! =========================================================================
§21. Natural-extension equivalences preserve both time directions
========================================================================= -/

theorem NaturalExtension.mapEquiv_backward
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) :
    NaturalExtension.mapEquiv e he x.backward =
      (NaturalExtension.mapEquiv e he x).backward := by
  ext n
  rfl

/-- Therefore a conjugacy of the bonding maps induces a conjugacy of the
invertible natural extensions, not merely a coordinatewise equivalence. -/
theorem NaturalExtension.mapEquiv_shiftEquiv
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) :
    NaturalExtension.mapEquiv e he
        (NaturalExtension.shiftEquiv f x) =
      NaturalExtension.shiftEquiv g
        (NaturalExtension.mapEquiv e he x) :=
  NaturalExtension.mapEquiv_forward e he x

open PadicReturnCarrier
open FirstEntryCarrier
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§11–12,18. Exact all-level return-vector naturality
========================================================================= -/

namespace LevelNaturality

abbrev Lattice := A → ℤ

/-- Iterated action of an integer bonding matrix.  Keeping this as a recursive
definition avoids committing the return-carrier API to a particular matrix
power convention. -/
def advance (M : Matrix A A ℤ) : ℕ → Lattice (A := A) → Lattice (A := A)
  | 0, x => x
  | n + 1, x => M.mulVec (advance M n x)

omit [DecidableEq A] in
@[simp] theorem advance_zero
    (M : Matrix A A ℤ) (x : Lattice (A := A)) :
    advance M 0 x = x := rfl

@[simp] theorem advance_succ
    (M : Matrix A A ℤ) (n : ℕ) (x : Lattice (A := A)) :
    advance M (n + 1) x = M.mulVec (advance M n x) := rfl

omit [DecidableEq A] in
theorem advance_add
    (M : Matrix A A ℤ) (m n : ℕ) (x : Lattice (A := A)) :
    advance M (m + n) x = advance M m (advance M n x) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Nat.succ_add, advance_succ, ih]

omit [DecidableEq A] in
theorem advance_add'
    (M : Matrix A A ℤ) (m n : ℕ) (x : Lattice (A := A)) :
    advance M (m + n) x = advance M n (advance M m x) := by
  rw [Nat.add_comm, advance_add]

omit [DecidableEq A] in
theorem advance_additive
    (M : Matrix A A ℤ) (n : ℕ)
    (x y : Lattice (A := A)) :
    advance M n (x + y) = advance M n x + advance M n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [advance_succ, ih, Matrix.mulVec_add]

omit [DecidableEq A] in
theorem advance_neg
    (M : Matrix A A ℤ) (n : ℕ)
    (x : Lattice (A := A)) :
    advance M n (-x) = - advance M n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [advance_succ, ih, Matrix.mulVec_neg]

/-- A source-linked forward return tower.

`carrier n` is the genuine level-`n` return subgroup.  `step` is not a rank,
HNF, or sampled-equality assertion: it is the actual source-linked theorem
that every carried return at level `n` is sent by incidence to level `n+1`. -/
structure ForwardLevelTower (M : Matrix A A ℤ) where
  carrier : ℕ → AddSubgroup (Lattice (A := A))
  step : ∀ n x, x ∈ carrier n → M.mulVec x ∈ carrier (n + 1)

/-- Exact source-linked return-vector history through all levels. -/
structure CompatibleSection
    (M : Matrix A A ℤ) (T : ForwardLevelTower M) where
  value : ℕ → Lattice (A := A)
  mem : ∀ n, value n ∈ T.carrier n
  natural : ∀ n, value (n + 1) = M.mulVec (value n)

theorem ForwardLevelTower.advance_mem
    {M : Matrix A A ℤ} (T : ForwardLevelTower M)
    {n : ℕ} {x : Lattice (A := A)}
    (hx : x ∈ T.carrier n) :
    ∀ k, advance M k x ∈ T.carrier (n + k)
  | 0 => by simpa using hx
  | k + 1 => by
      rw [advance_succ, Nat.add_succ]
      exact T.step (n + k) _ (T.advance_mem hx k)

theorem CompatibleSection.value_add
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s : CompatibleSection M T) (n k : ℕ) :
    s.value (n + k) = advance M k (s.value n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, s.natural, ih, advance_succ]

omit [DecidableEq A] in
/-- A level-`n` return witness and its incidence image represent the same
source-linked history one level later.  This is the primitive level-naturality
square from which longer towers are obtained. -/
theorem CompatibleSection.one_step_square
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s : CompatibleSection M T) (n : ℕ) :
    M.mulVec (s.value n) = s.value (n + 1) :=
  (s.natural n).symm

/-- All finite level squares commute, not merely the first sampled one. -/
theorem CompatibleSection.all_level_square
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s : CompatibleSection M T) (n k : ℕ) :
    advance M k (s.value n) = s.value (n + k) :=
  (s.value_add n k).symm

/-- The subgroup generated by transported level-`n` return vectors is still
inside the genuine level-`n+k` carrier. -/
theorem ForwardLevelTower.transport_subset
    {M : Matrix A A ℤ} (T : ForwardLevelTower M)
    (n k : ℕ) :
    {x | ∃ y ∈ T.carrier n, advance M k y = x} ⊆
      (T.carrier (n + k) : Set (Lattice (A := A))) := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  exact T.advance_mem hy k

/-! -------------------------------------------------------------------------
Unimodular exactness: every level is not merely reached but canonically
identified with every other level.
------------------------------------------------------------------------- -/

/-- Iterated action of the certified integral inverse. -/
def retreat
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) :
    ℕ → Lattice (A := A) → Lattice (A := A)
  | 0, x => x
  | n + 1, x => U.inv.mulVec (retreat U n x)

@[simp] theorem retreat_zero
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (x : Lattice (A := A)) :
    retreat U 0 x = x := rfl

@[simp] theorem retreat_succ
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) (x : Lattice (A := A)) :
    retreat U (n + 1) x = U.inv.mulVec (retreat U n x) := rfl

/-- `retreat` may also peel its first (innermost) step immediately, rather
than waiting for the outer recursion to unwind. -/
theorem retreat_succ'
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) (y : Lattice (A := A)) :
    retreat U (n + 1) y = retreat U n (U.inv.mulVec y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [retreat_succ, ih, ← retreat_succ]

/-- `advance` may also peel its first (innermost) step immediately. -/
theorem advance_succ'
    (M : Matrix A A ℤ) (n : ℕ) (y : Lattice (A := A)) :
    advance M (n + 1) y = advance M n (M.mulVec y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [advance_succ, ih, ← advance_succ]

theorem retreat_advance
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) (x : Lattice (A := A)) :
    retreat U n (advance M n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [advance_succ, retreat_succ', U.inv_mulVec, ih]

theorem advance_retreat
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) (x : Lattice (A := A)) :
    advance M n (retreat U n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [retreat_succ, advance_succ', U.mulVec_inv, ih]

theorem advance_injective
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) :
    Function.Injective (advance M n) := by
  intro x y hxy
  have := congrArg (retreat U n) hxy
  simpa [retreat_advance] using this

/-- A genuine exact stationary return tower.  The reverse implication is the
missing ingredient finite HNF equality alone does not provide: every return
at level `n+1` must come from a source-linked return one level earlier. -/
structure ExactLevelTower
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    extends ForwardLevelTower M where
  exact_step : ∀ n x,
    M.mulVec x ∈ carrier (n + 1) ↔ x ∈ carrier n

theorem ExactLevelTower.forward_eq
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U) (n : ℕ) :
    T.carrier (n + 1) =
      latticeImage U (T.carrier n) := by
  ext y
  constructor
  · intro hy
    have hx : U.inv.mulVec y ∈ T.carrier n := by
      rw [← T.exact_step n (U.inv.mulVec y)]
      simpa [U.mulVec_inv] using hy
    exact hx
  · intro hy
    show y ∈ T.carrier (n + 1)
    have hx : U.inv.mulVec y ∈ T.carrier n := hy
    rw [← T.exact_step n (U.inv.mulVec y)] at hx
    simpa [U.mulVec_inv] using hx

/-- Pulling one exact level back through the inverse incidence map recovers the
previous level on the nose. -/
theorem ExactLevelTower.backward_eq
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U) (n : ℕ) :
    latticePreimage U
        (T.carrier (n + 1)) =
      T.carrier n := by
  rw [T.forward_eq n,
    latticePreimage_latticeImage]

/-- Membership at level `n+k` is exactly membership of the pulled-back vector
at level `n`. -/
theorem ExactLevelTower.advance_mem_iff
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    (n k : ℕ) (x : Lattice (A := A)) :
    advance M k x ∈ T.carrier (n + k) ↔
      x ∈ T.carrier n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, advance_succ, T.exact_step, ih]

/-- Every element at a later exact level has a unique ancestor at the earlier
level.  This is the actual direct-system uniqueness statement that sampled
lattice equality was missing. -/
theorem ExactLevelTower.existsUnique_ancestor
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    {n k : ℕ} {y : Lattice (A := A)}
    (hy : y ∈ T.carrier (n + k)) :
    ∃! x, x ∈ T.carrier n ∧ advance M k x = y := by
  refine ⟨retreat U k y, ?_, ?_⟩
  · constructor
    · have hmem :
          advance M k (retreat U k y) ∈ T.carrier (n + k) := by
          simpa [advance_retreat] using hy
      exact (T.advance_mem_iff n k _).1 hmem
    · exact advance_retreat U k y
  · intro x hx
    apply advance_injective U k
    rw [hx.2, advance_retreat U k y]

/-- Canonical normalization of a level-`n` representative back to level zero. -/
def normalize
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) (x : Lattice (A := A)) : Lattice (A := A) :=
  retreat U n x

/-- The normal form is literally invariant under a bonding step. -/
theorem normalize_succ
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M)
    (n : ℕ) (x : Lattice (A := A)) :
    normalize U (n + 1) (M.mulVec x) =
      normalize U n x := by
  unfold normalize
  rw [retreat_succ', U.inv_mulVec]

/-- Hence every source-linked compatible history has one level-independent
normalized representative.  This is the stationary direct-limit naturality
statement in the unimodular case. -/
theorem CompatibleSection.normalize_constant
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    {T : ExactLevelTower U}
    (s : CompatibleSection M T.toForwardLevelTower) (n : ℕ) :
    normalize U n (s.value n) = s.value 0 := by
  have hv := s.value_add 0 n
  simp only [Nat.zero_add] at hv
  rw [hv]
  exact retreat_advance U n (s.value 0)

/-- Level membership itself is independent of the chosen representative once
we normalize to level zero. -/
theorem ExactLevelTower.mem_iff_normalize_mem_zero
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    (n : ℕ) (x : Lattice (A := A)) :
    x ∈ T.carrier n ↔ normalize U n x ∈ T.carrier 0 := by
  constructor
  · intro hx
    have h :=
      T.advance_mem_iff 0 n (normalize U n x)
    unfold normalize at h
    rw [Nat.zero_add, advance_retreat] at h
    exact h.mp hx
  · intro hx
    have h :=
      T.advance_mem_iff 0 n (normalize U n x)
    unfold normalize at h
    rw [Nat.zero_add, advance_retreat] at h
    exact h.mpr hx

/-- Exact level naturality promotes full-lattice generation at one level to
every level. -/
theorem ExactLevelTower.top_all_levels
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    (h0 : T.carrier 0 = ⊤) :
    ∀ n, T.carrier n = ⊤ := by
  intro n
  ext x
  rw [T.mem_iff_normalize_mem_zero, h0]
  simp

end LevelNaturality

/-! =========================================================================
§18. All-level compatibility of the Proposition 4 adelic return carrier
========================================================================= -/

namespace PadicReturnCarrier

open LevelNaturality

variable (p : ℕ) [Fact p.Prime]

end PadicReturnCarrier

/-! =========================================================================
§18. Finite families of non-archimedean places
========================================================================= -/

namespace FiniteAdelicCarrier

/-- A finite list of relevant rational primes.  `PrimeAt` carries the proof
needed to form the corresponding `ℚ_[p]`. -/
structure PrimeFamily where
  count : ℕ
  prime : Fin count → ℕ
  prime_fact : ∀ i, Nat.Prime (prime i)

/-! ### Executable constructor-side adelic snapshots

This block is intentionally finite and exact.  A Rauzy approximant is stored by
its integer lattice address; local non-Archimedean information is exposed only
to a requested finite precision as residues modulo `p^(k+1)`.  No `ℝ`,
completed `ℚ_[p]`, quotient representative, choice principle, or topological
limit appears in the state.

The completed carriers later in this namespace are *realizations* of these
exact states used in correctness theorems.

Finite enumerators in this block are constructor/inspection routines, not proof
search.  When a finite diagnostic exposes a witness (return, coincidence,
address, holonomy, etc.), downstream proofs should transcribe that witness and
verify it directly rather than ask the Lean kernel to search an expanding pool.
-/

namespace Executable

/-- Per-prime requested precision.  `precision i = k` means reduction modulo
`p^(k+1)`, so the modulus is always positive. -/
abbrev Precision (S : PrimeFamily) := Fin S.count → ℕ

/-- Exact finite modulus used by the constructor at one selected prime. -/
def modulus (S : PrimeFamily) (precision : Precision S)
    (i : Fin S.count) : ℕ :=
  S.prime i ^ (precision i + 1)

/-- Finite local snapshot at all selected primes.  Unlike `ℚ_[p]`, every
coordinate is a finite ring and is suitable for evaluation/serialization. -/
abbrev ResiduePart (A : Type*) (S : PrimeFamily)
    (precision : Precision S) :=
  (i : Fin S.count) → A → ZMod (modulus S precision i)

end Executable

/-- The finite-place coordinate is an indexed dependent product of completed
p-adic alphabet lattices.  This is the semantic finite adelic target for the
non-unit theory; constructor code uses finite `ZMod (p^k)` snapshots instead. -/
abbrev FinitePart (S : PrimeFamily) :=
  (i : Fin S.count) → letI := Fact.mk (S.prime_fact i); A → ℚ_[S.prime i]

end FiniteAdelicCarrier

/-! =========================================================================
§18. Return channels + level histories: keep return time and tower level distinct
========================================================================= -/

namespace Proposition4LevelCarrier

end Proposition4LevelCarrier

/-! =========================================================================
§§14–16. Commuting actions: stabilizer preservation along an entire stable orbit
========================================================================= -/

/-- Pairwise commutation transports periods along any finite chain of stable
translations. -/
theorem stabilizer_eq_after_stable_chain
    {X : Type*} (Eu Es : RealFlow X)
    (hcomm : ∀ u s x,
      Eu.act u (Es.act s x) = Es.act s (Eu.act u x))
    (ss : List ℝ) (x : X) :
    Eu.periodSubgroup
        (ss.foldl (fun y s => Es.act s y) x) =
      Eu.periodSubgroup x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.foldl_cons]
      rw [ih, stabilizer_eq_of_commuting_actions
        Eu Es hcomm s x]

/-! =========================================================================
§17. Finite graph certificates: a global descending rank is acyclic off coincidence
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

end BalancedGraph

/-! =========================================================================
§21. Natural extension: conjugacies preserve all integer-time coordinates
========================================================================= -/

namespace NaturalExtension

/-- Coordinate zero of a natural-extension conjugacy is the original
conjugacy. -/
@[simp] theorem mapEquiv_coord
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) (n : ℕ) :
    (NaturalExtension.mapEquiv e he x).coord n =
      e (x.coord n) := rfl

/-- Equality after natural-extension conjugacy is equivalent to equality before
it; the inverse-limit model introduces no spurious identifications. -/
theorem mapEquiv_eq_iff
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    {x y : NaturalExtension f} :
    NaturalExtension.mapEquiv e he x =
      NaturalExtension.mapEquiv e he y ↔ x = y := by
  constructor
  · exact fun h => (NaturalExtension.mapEquiv e he).injective h
  · intro h
    exact congrArg (NaturalExtension.mapEquiv e he) h

end NaturalExtension

open LevelNaturality
open PadicReturnCarrier
open FiniteAdelicCarrier
open Proposition4LevelCarrier
open PadicReturnCarrier
open FirstEntryCarrier
open RauzyAffinePrefix
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§11–12,18. Canonical-history exhaustion of the intrinsic return carrier
========================================================================= -/

namespace HistoryExhaustion

open LevelNaturality

abbrev Lattice := A → ℤ

/-- The subgroup at a fixed level generated by a family of exact return
histories.  This is an actual algebraic carrier, not a rank/HNF summary. -/
def generatedAt
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T) (n : ℕ) :
    AddSubgroup (Lattice (A := A)) :=
  AddSubgroup.closure {x | ∃ i, (hist i).value n = x}

omit [DecidableEq A] in
theorem history_mem_generatedAt
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (i : ι) (n : ℕ) :
    (hist i).value n ∈ generatedAt hist n := by
  apply AddSubgroup.subset_closure
  exact ⟨i, rfl⟩

omit [DecidableEq A] in
/-- Every generated canonical return is a genuine return at that level,
because the intrinsic carrier is an additive subgroup containing each
source-linked history vector. -/
theorem generatedAt_le_intrinsic
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (n : ℕ) :
    generatedAt hist n ≤ T.carrier n := by
  apply (AddSubgroup.closure_le _).2
  intro x hx
  rcases hx with ⟨i, rfl⟩
  exact (hist i).mem n

/-- Strong all-history exhaustion: every intrinsic compatible return history
is one of the canonical histories.

This is deliberately stronger than finite target coverage: it asserts that the chosen
canonical family exhausts the entire inverse-limit return history space. -/
def Exhaustive
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T) : Prop :=
  ∀ s : CompatibleSection M T, ∃ i, hist i = s

/-- A weaker but often sufficient pointwise exhaustion statement: every
intrinsic return vector at every level is realized by some canonical history.
Unlike equality of sampled HNF lattices, this has explicit source provenance. -/
def PointwiseExhaustive
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T) : Prop :=
  ∀ n x, x ∈ T.carrier n → ∃ i, (hist i).value n = x

omit [DecidableEq A] in
theorem pointwiseExhaustive_generatedAt_eq
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (hexh : PointwiseExhaustive hist) (n : ℕ) :
    generatedAt hist n = T.carrier n := by
  apply le_antisymm
  · exact generatedAt_le_intrinsic hist n
  · intro x hx
    rcases hexh n x hx with ⟨i, rfl⟩
    exact history_mem_generatedAt hist i n

omit [DecidableEq A] in
/-- Once every intrinsic vector is canonically represented, equality of the
canonical and intrinsic return lattices is no longer a finite-computation
heuristic: it is a theorem at every level. -/
theorem pointwiseExhaustive_all_levels
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (hexh : PointwiseExhaustive hist) :
    ∀ n, generatedAt hist n = T.carrier n :=
  fun n => pointwiseExhaustive_generatedAt_eq hist hexh n

omit [DecidableEq A] in
/-- A convenient constructor for pointwise exhaustion from a canonical
history-extension operation.  The extension is required to hit the supplied
level and vector exactly; no choice of an unrelated history is accepted. -/
theorem pointwiseExhaustive_of_extension
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (extend :
      ∀ n (x : Lattice (A := A)), x ∈ T.carrier n →
        Σ' i, (hist i).value n = x) :
    PointwiseExhaustive hist := by
  intro n x hx
  rcases extend n x hx with ⟨i, hi⟩
  exact ⟨i, hi⟩

omit [DecidableEq A] in
/-- Full history exhaustion implies pointwise exhaustion whenever every
intrinsic level vector admits a compatible history through that level.  This
separates the inverse-system extension theorem from the exhaustion theorem. -/
theorem pointwiseExhaustive_of_historyExhaustive
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (hexh : Exhaustive hist)
    (extend :
      ∀ n (x : Lattice (A := A)), x ∈ T.carrier n →
        ∃ s : CompatibleSection M T, s.value n = x) :
    PointwiseExhaustive hist := by
  intro n x hx
  rcases extend n x hx with ⟨s, hs⟩
  rcases hexh s with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [hi]
  exact hs

/-- In an exact unimodular tower, every level vector canonically extends to a
bi-infinite stationary history by normalizing to level zero and advancing.
For the one-sided `CompatibleSection` API this gives the required extension
without any finite search. -/
def exactSectionFromLevel
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    (n : ℕ) (x : Lattice (A := A))
    (hx : x ∈ T.carrier n) :
    CompatibleSection M T.toForwardLevelTower where
  value k := advance M k (normalize U n x)
  mem k := by
    have h0 : normalize U n x ∈ T.carrier 0 :=
      (T.mem_iff_normalize_mem_zero n x).1 hx
    simpa using T.toForwardLevelTower.advance_mem h0 k
  natural k := rfl

theorem exactSectionFromLevel_hits
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    (n : ℕ) (x : Lattice (A := A))
    (hx : x ∈ T.carrier n) :
    (exactSectionFromLevel T n x hx).value n = x := by
  simp only [exactSectionFromLevel]
  exact advance_retreat U n x

/-- Therefore, for exact unimodular towers, full history exhaustion alone
already identifies the canonical generated lattice with the intrinsic return
lattice at every level. -/
theorem exhaustive_generatedAt_eq_intrinsic
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    {ι : Type*}
    (hist : ι → CompatibleSection M T.toForwardLevelTower)
    (hexh : Exhaustive hist) :
    ∀ n, generatedAt hist n = T.carrier n := by
  apply pointwiseExhaustive_all_levels hist
  apply pointwiseExhaustive_of_historyExhaustive hist hexh
  intro n x hx
  exact ⟨exactSectionFromLevel T n x hx,
    exactSectionFromLevel_hits T n x hx⟩

omit [DecidableEq A] in
/-- If the canonical histories generate the full integer lattice at one level
and history exhaustion identifies them with the intrinsic carrier, then the
intrinsic recurrence carrier is full at that level. -/
theorem intrinsic_top_of_generated_top
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    {ι : Type*} (hist : ι → CompatibleSection M T)
    (hexh : PointwiseExhaustive hist) {n : ℕ}
    (hgen : generatedAt hist n = ⊤) :
    T.carrier n = ⊤ := by
  rw [← pointwiseExhaustive_generatedAt_eq hist hexh n]
  exact hgen

/-- In the exact unimodular case, a full canonical level-zero carrier plus
all-history exhaustion promotes to full intrinsic recurrence lattice at every
level. -/
theorem exhaustive_top_all_levels
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U)
    {ι : Type*}
    (hist : ι → CompatibleSection M T.toForwardLevelTower)
    (hexh : Exhaustive hist)
    (h0 : generatedAt hist 0 = ⊤) :
    ∀ n, T.carrier n = ⊤ := by
  have hcarrier0 : T.carrier 0 = ⊤ := by
    rw [← exhaustive_generatedAt_eq_intrinsic T hist hexh 0]
    exact h0
  exact T.top_all_levels hcarrier0

end HistoryExhaustion

/-! =========================================================================
§18. Finite adelic incidence action and substitution naturality
========================================================================= -/

namespace FiniteAdelicCarrier

end FiniteAdelicCarrier

/-! =========================================================================
§18. Proposition 4 channels generate a level-natural geometric carrier
========================================================================= -/

namespace Proposition4UniversalCarrier

open LevelNaturality
open HistoryExhaustion

end Proposition4UniversalCarrier

/-! =========================================================================
§18. Finite affine Rauzy prefixes: concatenating an address prefix
========================================================================= -/

namespace RauzyAffinePrefix

/-- Dropping the first address digit after one finite affine realization step
is exactly the tail used by the recursive Rauzy equation. -/
theorem realizePrefix_two
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E) (addr : ℕ → Edge) :
    realizePrefix h digit addr 2 =
      digit (addr 0) + h (digit (addr 1)) := by
  simp [realizePrefix]

/-- Zero digits give the zero finite realization at every depth. -/
theorem realizePrefix_zero_digit
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (addr : ℕ → Edge) (n : ℕ) :
    realizePrefix h (fun _ => 0) addr n = 0 := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp [realizePrefix, ih]

end RauzyAffinePrefix

/-! =========================================================================
§§14–16. Stable-action chains preserve the whole Eu stabilizer
========================================================================= -/

/-- Stabilizer equality along stable chains is symmetric in the chosen chain:
any two points obtained from the same base by finite stable translations have
the same expanding stabilizer. -/
theorem stabilizer_eq_between_stable_chains
    {X : Type*} (Eu Es : RealFlow X)
    (hcomm : ∀ u s x,
      Eu.act u (Es.act s x) = Es.act s (Eu.act u x))
    (ss tt : List ℝ) (x : X) :
    Eu.periodSubgroup (ss.foldl (fun y s => Es.act s y) x) =
      Eu.periodSubgroup (tt.foldl (fun y s => Es.act s y) x) := by
  rw [stabilizer_eq_after_stable_chain Eu Es hcomm ss x,
      stabilizer_eq_after_stable_chain Eu Es hcomm tt x]

/-! =========================================================================
§17. Coincidence certificates: rank gives an explicit path-length bound
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

end BalancedGraph

/-! =========================================================================
§21. Natural extension: forward conjugacy iterates
========================================================================= -/

namespace NaturalExtension

theorem mapEquiv_forward_iterate
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) :
    ∀ n,
      NaturalExtension.mapEquiv e he
          (NaturalExtension.forward^[n] x) =
        NaturalExtension.forward^[n]
          (NaturalExtension.mapEquiv e he x)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        NaturalExtension.mapEquiv_forward, mapEquiv_forward_iterate e he x n]

end NaturalExtension

/-! =========================================================================
Source-linked recurrence carrier and Rauzy translation algebra

This block continues after the history-exhaustion gate rather than replacing it
with finite rank evidence.  The central object is now the intrinsic recurrence
carrier generated by all source-complete histories.  In the exact unimodular
case it is level-independent after normalization; in the non-unit realization
its exact integer vectors feed the finite-adelic translation carrier.

The Rauzy part below is deliberately finite/algebraic first: address-prefix
translations satisfy exact concatenation laws before any compactness or
Hausdorff-limit argument is invoked.  This is the reusable core of the GIFS
equations in §18.
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace RecurrenceCarrier

open LevelNaturality
open HistoryExhaustion

/-- The normalized level-zero subgroup generated by a family of compatible
return histories in an exact stationary tower.  This is the intrinsic
direct-limit carrier in the unimodular case once history exhaustion is known. -/
def normalizedGenerated
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    {T : ExactLevelTower U} {ι : Type*}
    (hist : ι → CompatibleSection M T.toForwardLevelTower) :
    AddSubgroup (A → ℤ) :=
  generatedAt hist 0

/-- Every level gives the same normalized generator for a compatible history. -/
theorem normalized_history_value
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    {T : ExactLevelTower U}
    (s : CompatibleSection M T.toForwardLevelTower) (n : ℕ) :
    normalize U n (s.value n) = s.value 0 :=
  s.normalize_constant n

/-- Under all-history exhaustion, the normalized generated carrier is exactly
the intrinsic level-zero recurrence carrier. -/
theorem normalizedGenerated_eq_intrinsic
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U) {ι : Type*}
    (hist : ι → CompatibleSection M T.toForwardLevelTower)
    (hexh : Exhaustive hist) :
    normalizedGenerated hist = T.carrier 0 :=
  exhaustive_generatedAt_eq_intrinsic T hist hexh 0

/-- Membership in every level is detected by one fixed normalized recurrence
carrier.  This is the direct-limit formulation of level naturality. -/
theorem mem_iff_normalizedGenerated
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U) {ι : Type*}
    (hist : ι → CompatibleSection M T.toForwardLevelTower)
    (hexh : Exhaustive hist) (n : ℕ) (x : A → ℤ) :
    x ∈ T.carrier n ↔ normalize U n x ∈ normalizedGenerated hist := by
  rw [normalizedGenerated_eq_intrinsic T hist hexh]
  exact T.mem_iff_normalize_mem_zero n x

/-- If the normalized recurrence carrier is the full alphabet lattice, then
every intrinsic level carrier is full. -/
theorem all_levels_top_of_normalized_top
    {M : Matrix A A ℤ} {U : IntegralMatrixInverse M}
    (T : ExactLevelTower U) {ι : Type*}
    (hist : ι → CompatibleSection M T.toForwardLevelTower)
    (hexh : Exhaustive hist)
    (hfull : normalizedGenerated hist = ⊤) :
    ∀ n, T.carrier n = ⊤ := by
  have h0 : T.carrier 0 = ⊤ := by
    rw [← normalizedGenerated_eq_intrinsic T hist hexh]
    exact hfull
  exact T.top_all_levels h0

end RecurrenceCarrier


namespace RauzyAffinePrefix

/-- Iterate the linear part of a finite affine Rauzy address. -/
def linearIterate
    {E : Type*} [AddCommMonoid E] (h : E →+ E) : ℕ → E → E
  | 0, x => x
  | n + 1, x => h (linearIterate h n x)

@[simp] theorem linearIterate_zero
    {E : Type*} [AddCommMonoid E] (h : E →+ E) (x : E) :
    linearIterate h 0 x = x := rfl

@[simp] theorem linearIterate_succ
    {E : Type*} [AddCommMonoid E] (h : E →+ E) (n : ℕ) (x : E) :
    linearIterate h (n + 1) x = h (linearIterate h n x) := rfl

theorem linearIterate_add
    {E : Type*} [AddCommMonoid E] (h : E →+ E)
    (m n : ℕ) (x : E) :
    linearIterate h (m + n) x =
      linearIterate h m (linearIterate h n x) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp [Nat.succ_add, linearIterate, ih]

/-- Exact concatenation law for finite Rauzy translations.  The first `m`
digits contribute the first term; the remaining `n` digits are acted on by
the `m`th iterate of the linear contraction. -/
theorem realizePrefix_add
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E) (addr : ℕ → Edge) :
    ∀ m n,
      realizePrefix h digit addr (m + n) =
        realizePrefix h digit addr m +
          linearIterate h m
            (realizePrefix h digit (fun k => addr (m + k)) n) := by
  intro m n
  induction m generalizing addr with
  | zero => simp [realizePrefix, linearIterate]
  | succ m ih =>
      rw [Nat.succ_add, realizePrefix_succ, realizePrefix_succ]
      rw [ih (addr := fun k => addr (k + 1))]
      simp only [linearIterate_succ, map_add]
      rw [add_assoc]
      congr 2
      apply congrArg h
      apply congrArg (linearIterate h m)
      apply realizePrefix_congr h digit n
      intro k hk
      congr 1
      omega

/-- Changing an address after level `n` cannot change its level-`n` Rauzy
translation. -/
theorem realizePrefix_depends_only_on_prefix
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    {a b : ℕ → Edge} {n : ℕ}
    (hab : ∀ k < n, a k = b k) :
    realizePrefix h digit a n = realizePrefix h digit b n :=
  realizePrefix_congr h digit n hab

end RauzyAffinePrefix

namespace FirstEntryCarrier

noncomputable section
open Classical

/-- First-entry time as a proof-relevant partial function on the union of hit
sets.  This packages the least-hit construction used repeatedly in the
Proposition 4 first-entry route. -/
noncomputable def firstTime
    {Ω : Type*} (hit : ℕ → Set Ω)
    (x : {x // x ∈ ⋃ n, hit n}) : ℕ :=
  Nat.find (by
    rcases Set.mem_iUnion.1 x.property with ⟨n, hn⟩
    exact ⟨n, hn⟩)

theorem firstTime_mem
    {Ω : Type*} (hit : ℕ → Set Ω)
    (x : {x // x ∈ ⋃ n, hit n}) :
    x.1 ∈ firstEntry hit (firstTime hit x) := by
  let hex : ∃ n, x.1 ∈ hit n := by
    rcases Set.mem_iUnion.1 x.property with ⟨n, hn⟩
    exact ⟨n, hn⟩
  constructor
  · exact Nat.find_spec hex
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨k, hk⟩
    have hle : firstTime hit x ≤ k.1 := by
      exact Nat.find_min' hex hk
    exact (Nat.not_le_of_gt k.2) hle

/-- The least-hit time is unique among first-entry pieces. -/
theorem mem_firstEntry_iff_firstTime_eq
    {Ω : Type*} (hit : ℕ → Set Ω)
    (x : {x // x ∈ ⋃ n, hit n}) (n : ℕ) :
    x.1 ∈ firstEntry hit n ↔ firstTime hit x = n := by
  constructor
  · intro hn
    exact firstEntry_unique hit (firstTime_mem hit x) hn
  · rintro rfl
    exact firstTime_mem hit x

end

end FirstEntryCarrier

namespace BalancedGraph

open BalancedEnumeration

end BalancedGraph

namespace NaturalExtension

/-- A bonding-map conjugacy intertwines every coordinate of the inverse-limit
orbit after every forward iterate. -/
theorem mapEquiv_forward_iterate_coord
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y)
    (he : ∀ x, e (f x) = g (e x))
    (x : NaturalExtension f) (m n : ℕ) :
    (NaturalExtension.mapEquiv e he
      (NaturalExtension.forward^[m] x)).coord n =
      e ((NaturalExtension.forward^[m] x).coord n) := rfl

end NaturalExtension

/-! =========================================================================
Additive compatible histories and affine Rauzy tails
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality

/-- Compatible return histories are closed under pointwise addition. -/
def CompatibleSection.add
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) : CompatibleSection M T where
  value n := s.value n + t.value n
  mem n := (T.carrier n).add_mem (s.mem n) (t.mem n)
  natural n := by
    rw [Matrix.mulVec_add, s.natural, t.natural]

omit [DecidableEq A] in
@[simp] theorem CompatibleSection.add_value
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) (n : ℕ) :
    (CompatibleSection.add s t).value n = s.value n + t.value n := rfl

/-- Compatible return histories are closed under pointwise negation. -/
def CompatibleSection.neg
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s : CompatibleSection M T) : CompatibleSection M T where
  value n := -s.value n
  mem n := (T.carrier n).neg_mem (s.mem n)
  natural n := by
    rw [Matrix.mulVec_neg, s.natural]

omit [DecidableEq A] in
@[simp] theorem CompatibleSection.neg_value
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s : CompatibleSection M T) (n : ℕ) :
    (CompatibleSection.neg s).value n = -s.value n := rfl

end LevelNaturality

namespace RauzyAffinePrefix

/-- Attach a tail point after a finite Rauzy address prefix. -/
def realizeWithTail
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) (tail : E) : E :=
  realizePrefix h digit addr n + linearIterate h n tail

@[simp] theorem realizeWithTail_zero
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (tail : E) :
    realizeWithTail h digit addr 0 tail = tail := by
  simp [realizeWithTail, realizePrefix, linearIterate]

/-- One more address symbol is one affine contraction/translation step. -/
theorem realizeWithTail_succ
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) (tail : E) :
    realizeWithTail h digit addr (n + 1) tail =
      digit (addr 0) +
        h (realizeWithTail h digit (fun k => addr (k + 1)) n tail) := by
  simp [realizeWithTail, realizePrefix_succ, linearIterate, map_add, add_assoc]

end RauzyAffinePrefix

namespace NaturalExtension

/-- Equality of natural-extension points is coordinatewise. -/
theorem ext_coord
    {X : Type*} {f : X → X}
    {x y : NaturalExtension f}
    (h : ∀ n, x.coord n = y.coord n) : x = y := by
  cases x with
  | mk xc hx =>
    cases y with
    | mk yc hy =>
      congr
      funext n
      exact h n

end NaturalExtension

/-! =========================================================================
Recovered adelic semantic architecture

The executable constructor boundary is the exact finite layer above.  The
following recovered objects are semantic/certificate targets only.

The previous recovery pass found the right existing module but over-assumed
field shapes in several wrappers.  This pass keeps the full adelic direction
and exposes only identities that are already present in the recovered
Foundations API.  It deliberately does not introduce a competing prime-family
or representation-space abstraction.
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

end AdelicRecovery

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

end AdelicRecovery

namespace LevelNaturality

/-- Pointwise subtraction of two exact return histories is again a compatible
history.  This is the return-vector operation used in homoclinic/stabilizer
arguments. -/
def CompatibleSection.sub
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) : CompatibleSection M T :=
  LevelNaturality.CompatibleSection.add s
    (LevelNaturality.CompatibleSection.neg t)

omit [DecidableEq A] in
@[simp] theorem CompatibleSection.sub_value
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) (n : ℕ) :
    (CompatibleSection.sub s t).value n = s.value n - t.value n := by
  rfl

end LevelNaturality

namespace RauzyAffinePrefix

/-- The tail contribution is functorially transported by the nth linear
iterate; this isolates the exact finite-prefix part from the future address. -/
theorem realizeWithTail_eq_prefix_add_tail
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) (tail : E) :
    realizeWithTail h digit addr n tail =
      realizePrefix h digit addr n + linearIterate h n tail := rfl

/-- A zero tail recovers the finite prefix realization. -/
@[simp] theorem realizeWithTail_zero_tail
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) :
    realizeWithTail h digit addr n 0 =
      realizePrefix h digit addr n := by
  rw [realizeWithTail_eq_prefix_add_tail]
  have hz : linearIterate h n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [linearIterate_succ, ih, map_zero]
  rw [hz, add_zero]

end RauzyAffinePrefix

namespace NaturalExtension
/-- Coordinatewise equality is preserved by every forward iterate. -/
theorem forward_iterate_coord_eq
    {X : Type*} {f : X → X}
    {x y : NaturalExtension f}
    (h : ∀ n, x.coord n = y.coord n) (k n : ℕ) :
    ((NaturalExtension.forward^[k] x).coord n) =
      ((NaturalExtension.forward^[k] y).coord n) := by
  have hxy : x = y := NaturalExtension.ext_coord h
  rw [hxy]

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
omit [DecidableEq A] in
/-- The difference history has the expected forward compatibility. -/
theorem sub_value_succ
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) (n : ℕ) :
    M *ᵥ (LevelNaturality.CompatibleSection.sub s t).value n =
      (LevelNaturality.CompatibleSection.sub s t).value (n + 1) := by
  exact ((LevelNaturality.CompatibleSection.sub s t).natural n).symm

omit [DecidableEq A] in
/-- Equal values at one level give a zero return difference at that level. -/
theorem sub_value_eq_zero
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) (n : ℕ)
    (h : s.value n = t.value n) :
    (LevelNaturality.CompatibleSection.sub s t).value n = 0 := by
  rw [LevelNaturality.CompatibleSection.sub_value, h, sub_self]

end LevelNaturality

namespace AdelicRecovery

end AdelicRecovery

namespace RauzyAffinePrefix
/-- The affine realization obeys the exact head/tail recursion:
the first digit is separated and the whole remaining realization is acted on
by the linear part.  This is the finite-address equation used by the GIFS
coding. -/
theorem realizeWithTail_head
    {E Edge : Type*} [AddCommMonoid E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) (tail : E) :
    realizeWithTail h digit addr (n + 1) tail =
      digit (addr 0) +
        h (realizeWithTail h digit (fun k => addr (k + 1)) n tail) := by
  exact RauzyAffinePrefix.realizeWithTail_succ
    h digit addr n tail

end RauzyAffinePrefix

namespace NaturalExtension

/-- Equality at all coordinates is equivalent to equality in the inverse
limit.  This packages the extensionality direction together with the trivial
converse for later recognizability/inverse-limit arguments. -/
theorem eq_iff_coord_eq
    {X : Type*} {f : X → X} (x y : NaturalExtension f) :
    x = y ↔ ∀ n, x.coord n = y.coord n := by
  constructor
  · intro h n
    rw [h]
  · exact NaturalExtension.ext_coord

/-- Distinct inverse-limit points are separated at some finite coordinate. -/
theorem exists_coord_ne_of_ne
    {X : Type*} {f : X → X} {x y : NaturalExtension f}
    (h : x ≠ y) :
    ∃ n, x.coord n ≠ y.coord n := by
  by_contra hn
  apply h
  apply (eq_iff_coord_eq x y).2
  intro n
  by_contra hne
  exact hn ⟨n, hne⟩

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
omit [DecidableEq A] in
/-- Once two compatible histories agree at a level, forward naturality forces
agreement at the next level. -/
theorem eq_next_of_eq
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) {n : ℕ}
    (h : s.value n = t.value n) :
    s.value (n + 1) = t.value (n + 1) := by
  rw [s.natural n, t.natural n, h]

omit [DecidableEq A] in
/-- Equality propagates through every finite number of forward levels. -/
theorem eq_add_of_eq
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) {n : ℕ}
    (h : s.value n = t.value n) :
    ∀ k, s.value (n + k) = t.value (n + k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hn := eq_next_of_eq s t ih
      simpa [Nat.add_assoc] using hn

end LevelNaturality

namespace AdelicRecovery

end AdelicRecovery

namespace RauzyAffinePrefix
/-- Changing only the terminal tail changes the affine realization only
through the nth linear iterate. -/
theorem realizeWithTail_tail_change
    {E Edge : Type*} [AddCommGroup E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) (x y : E) :
    realizeWithTail h digit addr n x -
      realizeWithTail h digit addr n y =
      linearIterate h n x - linearIterate h n y := by
  rw [realizeWithTail_eq_prefix_add_tail,
      realizeWithTail_eq_prefix_add_tail]
  abel

end RauzyAffinePrefix

namespace NaturalExtension

/-- A conjugacy transports finite-coordinate witnesses separating two
inverse-limit points. -/
theorem mapEquiv_exists_coord_ne
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y) (he : ∀ x, e (f x) = g (e x))
    {x y : NaturalExtension f} (hxy : x ≠ y) :
    ∃ n,
      (NaturalExtension.mapEquiv e he x).coord n ≠
        (NaturalExtension.mapEquiv e he y).coord n := by
  obtain ⟨n, hn⟩ := NaturalExtension.exists_coord_ne_of_ne hxy
  refine ⟨n, ?_⟩
  simp only [NaturalExtension.mapEquiv_coord]
  exact e.injective.ne hn

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
omit [DecidableEq A] in
/-- A zero difference at one level remains zero at every later level. -/
theorem sub_zero_all_future
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) {n : ℕ}
    (h : (LevelNaturality.CompatibleSection.sub s t).value n = 0) :
    ∀ k, (LevelNaturality.CompatibleSection.sub s t).value (n + k) = 0 := by
  have heq : s.value n = t.value n := by
    rw [LevelNaturality.CompatibleSection.sub_value] at h
    exact sub_eq_zero.mp h
  intro k
  rw [LevelNaturality.CompatibleSection.sub_value]
  exact sub_eq_zero.mpr (LevelNaturality.eq_add_of_eq s t heq k)

end LevelNaturality

namespace AdelicRecovery

end AdelicRecovery

namespace RauzyAffinePrefix
/-- If the nth linear iterate separates two tails, then the corresponding
finite affine realizations are distinct. -/
theorem realizeWithTail_ne_of_iterate_ne
    {E Edge : Type*} [AddCommGroup E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ) {x y : E}
    (hne : linearIterate h n x ≠ linearIterate h n y) :
    realizeWithTail h digit addr n x ≠
      realizeWithTail h digit addr n y := by
  intro heq
  have hd :
      realizeWithTail h digit addr n x -
        realizeWithTail h digit addr n y = 0 := sub_eq_zero.mpr heq
  rw [realizeWithTail_tail_change] at hd
  exact hne (sub_eq_zero.mp hd)

end RauzyAffinePrefix

namespace NaturalExtension

/-- The lifted map induced by a conjugating equivalence is injective. -/
theorem mapEquiv_injective
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y) (he : ∀ x, e (f x) = g (e x)) :
    Function.Injective (NaturalExtension.mapEquiv e he) := by
  intro x y hxy
  apply NaturalExtension.eq_iff_coord_eq x y |>.2
  intro n
  have hc := congrArg (fun z => z.coord n) hxy
  simp only [NaturalExtension.mapEquiv_coord] at hc
  exact e.injective hc

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
omit [DecidableEq A] in
/-- If two compatible histories differ at a later level, they already differed
at every earlier level. -/
theorem ne_of_future_ne
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) {n k : ℕ}
    (h : s.value (n + k) ≠ t.value (n + k)) :
    s.value n ≠ t.value n := by
  intro heq
  exact h (LevelNaturality.eq_add_of_eq s t heq k)

end LevelNaturality

namespace AdelicRecovery

end AdelicRecovery

namespace RauzyAffinePrefix
/-- Injectivity of the nth linear iterate gives injectivity of the finite
affine realization as a function of its terminal tail. -/
theorem realizeWithTail_injective
    {E Edge : Type*} [AddCommGroup E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ)
    (hinj : Function.Injective (linearIterate h n)) :
    Function.Injective (fun tail => realizeWithTail h digit addr n tail) := by
  intro x y hxy
  by_contra hne
  have hi : linearIterate h n x ≠ linearIterate h n y :=
    fun he => hne (hinj he)
  exact (realizeWithTail_ne_of_iterate_ne h digit addr n hi) hxy

end RauzyAffinePrefix

namespace NaturalExtension
end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
omit [DecidableEq A] in
/-- Agreement at one level is equivalent to agreement at every level in its
forward tail. -/
theorem eq_iff_all_future_eq
    {M : Matrix A A ℤ} {T : ForwardLevelTower M}
    (s t : CompatibleSection M T) (n : ℕ) :
    s.value n = t.value n ↔ ∀ k, s.value (n + k) = t.value (n + k) := by
  constructor
  · exact LevelNaturality.eq_add_of_eq s t
  · intro h
    simpa using h 0

end LevelNaturality

namespace AdelicRecovery

end AdelicRecovery

namespace RauzyAffinePrefix
/-- With an injective nth linear iterate, equality of finite affine
realizations is exactly equality of terminal tails. -/
theorem realizeWithTail_eq_iff
    {E Edge : Type*} [AddCommGroup E]
    (h : E →+ E) (digit : Edge → E)
    (addr : ℕ → Edge) (n : ℕ)
    (hinj : Function.Injective (linearIterate h n))
    (x y : E) :
    realizeWithTail h digit addr n x =
        realizeWithTail h digit addr n y ↔ x = y := by
  constructor
  · intro hxy
    exact RauzyAffinePrefix.realizeWithTail_injective
      h digit addr n hinj hxy
  · intro hxy
    rw [hxy]

end RauzyAffinePrefix

namespace NaturalExtension

/-- A lifted conjugacy preserves and reflects whether two inverse-limit points
are separated at some finite coordinate. -/
theorem exists_coord_ne_mapEquiv_iff
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (e : X ≃ Y) (he : ∀ x, e (f x) = g (e x))
    (x y : NaturalExtension f) :
    (∃ n,
      (NaturalExtension.mapEquiv e he x).coord n ≠
        (NaturalExtension.mapEquiv e he y).coord n) ↔
      ∃ n, x.coord n ≠ y.coord n := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro hxy
    apply hn
    simp only [NaturalExtension.mapEquiv_coord]
    rw [hxy]
  · intro h
    have hne : x ≠ y := by
      intro hxy
      rcases h with ⟨n, hn⟩
      exact hn (congrArg (fun z => z.coord n) hxy)
    exact NaturalExtension.mapEquiv_exists_coord_ne e he hne

end NaturalExtension


namespace MinervinoThuswaldnerBridge

open Foundations.RauzySubstitutionCombinatorics
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph

/- The finite-depth Property-F characterization is canonicalized in
`Foundations.RauzySubstitutionCombinatorics`. -/

/-- The finite zero-expansion graph criterion implies that the origin has
no nontrivial self-replicating translate.  This is the constructive seam
used in the Property-F-to-tiling argument. -/
theorem exclusiveOrigin_of_zeroGraphOnlyOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : Foundations.RauzyCentralTile.CentralTileSetup B)
    (hzero : zeroGraphOnlyOrigin T) :
    exclusiveOrigin T :=
  Foundations.RauzyBoundaryGraph.exclusiveOrigin_of_zeroGraphOnlyOrigin T hzero

/-- Conversely, exclusivity of the origin rules out every nonzero node in
every bounded zero-expansion graph. -/
theorem zeroGraphOnlyOrigin_of_exclusiveOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : Foundations.RauzyCentralTile.CentralTileSetup B)
    (hex : exclusiveOrigin T) :
    zeroGraphOnlyOrigin T :=
  Foundations.RauzyBoundaryGraph.zeroGraphOnlyOrigin_of_exclusiveOrigin T hex

/-- Hence the graph check and exclusive-origin formulation are exactly
equivalent, with no compactness or measure theory hidden in the bridge. -/
theorem zeroGraphOnlyOrigin_iff_exclusiveOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : Foundations.RauzyCentralTile.CentralTileSetup B) :
    zeroGraphOnlyOrigin T ↔ exclusiveOrigin T :=
  Foundations.RauzyBoundaryGraph.zeroGraphOnlyOrigin_iff_exclusiveOrigin T

/-- In the abstract multiple-tiling package, a single once-covered point
forces the global multiplicity to be one.  This isolates the last numerical
step of Minervino–Thuswaldner Theorem 9.10. -/
theorem multiplicity_eq_one_of_once_covered
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (hx : tileCoverCount M.pieces M.translations x = 1) :
    M.multiplicity = 1 :=
  Foundations.RauzyTiling.multiplicity_eq_one_of_once_covered M x hxoff hx

/-- A once-covered point therefore activates the simple-tiling interior
disjointness conclusion already stored in `MultipleTilingBlock`. -/
theorem disjoint_interiors_of_once_covered
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (hx : tileCoverCount M.pieces M.translations x = 1) :
    ∀ q₁ ∈ M.translations, ∀ q₂ ∈ M.translations, q₁ ≠ q₂ →
      Disjoint (interior (translatedTile (M.pieces q₁.2) q₁.1))
        (interior (translatedTile (M.pieces q₂.2) q₂.1)) :=
  Foundations.RauzyTiling.disjoint_interiors_of_once_covered M x hxoff hx

/-- A declared anchored coverage gives a finite dual depth; the anchor's
geometric meaning is separate and cannot be inferred from this identity. -/
theorem anchoredDescent_finite_depth
    {E B : Type*}
    (dual : Set (E × B) → Set (E × B))
    (lowerFaces translationSet : Set (E × B))
    (hF : anchoredDescentCoverage dual lowerFaces translationSet)
    {q : E × B} (hq : q ∈ translationSet) :
    ∃ m : ℕ, q ∈ dual^[m] lowerFaces :=
  (anchoredDescentCoverage_mem_iff dual lowerFaces translationSet hF q).1 hq

end MinervinoThuswaldnerBridge


namespace NonUnimodularInverseLimitFlow

/-
Baker–Barge–Kwapisz replace the unimodular torus by the inverse limit of the
endomorphism induced by the incidence action.  The essential dynamical point
is that translation at inverse-limit level n is scaled by λ^{-n}.  This block
formalizes that mechanism directly, rather than treating the inverse-limit
target as a passive container.
-/

/-- Coordinatewise translation on the natural extension, with the translation
parameter scaled by `λ⁻ⁿ`.  The bond equation is exactly the algebra behind
BBK (2006), equations (3.8)–(3.12). -/
noncomputable def scaledAct
    {X : Type*} (S : InflationFlowSystem X) (hlambda : S.lambda ≠ 0)
    (t : ℝ) (x : NaturalExtension S.inflate) :
    NaturalExtension S.inflate where
  coord n := S.act (t / S.lambda ^ n) (x.coord n)
  bond n := by
    rw [S.inflate_flow, x.bond]
    congr 1
    rw [pow_succ]
    field_simp

/-- The scaled coordinatewise action is a genuine real flow on the inverse
limit even when inflation itself is not invertible on the base space. -/
noncomputable def scaledFlow
    {X : Type*} (S : InflationFlowSystem X) (hlambda : S.lambda ≠ 0) :
    RealFlow (NaturalExtension S.inflate) where
  act := scaledAct S hlambda
  zero_act := by
    intro x
    ext n
    simp [scaledAct, S.zero_act]
  add_act := by
    intro s t x
    ext n
    simp only [scaledAct]
    rw [show (s + t) / S.lambda ^ n =
        s / S.lambda ^ n + t / S.lambda ^ n by ring]
    exact S.add_act _ _ _

@[simp] theorem scaledAct_coord
    {X : Type*} (S : InflationFlowSystem X) (hlambda : S.lambda ≠ 0)
    (t : ℝ) (x : NaturalExtension S.inflate) (n : ℕ) :
    (scaledAct S hlambda t x).coord n =
      S.act (t / S.lambda ^ n) (x.coord n) := rfl

/-- At coordinate zero the inverse-limit flow is exactly the original
translation flow. -/
@[simp] theorem scaledAct_coord_zero
    {X : Type*} (S : InflationFlowSystem X) (hlambda : S.lambda ≠ 0)
    (t : ℝ) (x : NaturalExtension S.inflate) :
    (scaledAct S hlambda t x).coord 0 = S.act t (x.coord 0) := by
  simp [scaledAct]

/-- The inverse-limit shift intertwines translation with multiplication of
time by the inflation factor.  This is the hard algebraic commutative square
needed before the geometric realization can be used for homoclinic returns
and stabilizers. -/
theorem forward_scaledAct
    {X : Type*} (S : InflationFlowSystem X) (hlambda : S.lambda ≠ 0)
    (t : ℝ) (x : NaturalExtension S.inflate) :
    NaturalExtension.forward (scaledAct S hlambda t x) =
      scaledAct S hlambda (S.lambda * t) (NaturalExtension.forward x) := by
  ext n
  cases n with
  | zero =>
      simp only [NaturalExtension.forward, scaledAct_coord_zero]
      rw [S.inflate_flow]
  | succ n =>
      simp only [NaturalExtension.forward, scaledAct_coord]
      congr 1
      rw [pow_succ]
      field_simp

/-- Consequently the natural-extension shift, together with the scaled flow,
is itself an inflation-flow system.  This packages the non-unimodular
geometric target in precisely the form consumed by the §11–13
homoclinic/stabilizer machinery already developed in this file. -/
noncomputable def naturalExtensionInflationFlowSystem
    {X : Type*} (S : InflationFlowSystem X) (hlambda : S.lambda ≠ 0) :
    InflationFlowSystem (NaturalExtension S.inflate) where
  act := (scaledFlow S hlambda).act
  zero_act := (scaledFlow S hlambda).zero_act
  add_act := (scaledFlow S hlambda).add_act
  inflate := NaturalExtension.forward
  lambda := S.lambda
  inflate_flow := forward_scaledAct S hlambda

/-- Homoclinic returns on the non-unimodular inverse-limit target therefore
inflate by the same dominant-contracting factor, with no unimodularity assumption. -/
theorem homoclinicReturn_inflate_on_naturalExtension
    {X : Type*} (S : InflationFlowSystem X)
    [PseudoMetricSpace (NaturalExtension S.inflate)]
    (hlambda : S.lambda ≠ 0)
    (x : NaturalExtension S.inflate) {t : ℝ}
    (ht : t ∈ homoclinicReturnSet
      (naturalExtensionInflationFlowSystem S hlambda) x) :
    S.lambda * t ∈ homoclinicReturnSet
      (naturalExtensionInflationFlowSystem S hlambda)
      (NaturalExtension.forward x) := by
  exact homoclinicReturn_inflate
    (naturalExtensionInflationFlowSystem S hlambda) ht

end NonUnimodularInverseLimitFlow

namespace GeometricRealization

/-- A Barge-style geometric realization into the non-unimodular inverse-limit
target.  Both commuting squares are genuine data: translation equivariance
and inflation equivariance. -/
structure Realization
    {X Y : Type*}
    (source : InflationFlowSystem X)
    (target : InflationFlowSystem Y) where
  toFun : X → Y
  map_act : ∀ t x, toFun (source.act t x) = target.act t (toFun x)
  map_inflate : ∀ x, toFun (source.inflate x) = target.inflate (toFun x)

/-- The geometric image is translation invariant. -/
theorem range_act_invariant
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    {y : Y} (hy : y ∈ Set.range R.toFun) (t : ℝ) :
    target.act t y ∈ Set.range R.toFun := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨source.act t x, R.map_act t x⟩

/-- The geometric image is forward invariant under inflation. -/
theorem range_inflate_invariant
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    {y : Y} (hy : y ∈ Set.range R.toFun) :
    target.inflate y ∈ Set.range R.toFun := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨source.inflate x, R.map_inflate x⟩

/-- Translation stabilizers can only grow under geometric realization.  Thus
injectivity/fiber control of the realization is exactly the missing ingredient
for reflecting periodicity and coincidence. -/
theorem stabilizer_mono
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target) (x : X) :
    source.toRealFlow.periodSubgroup x ≤
      target.toRealFlow.periodSubgroup (R.toFun x) := by
  intro t ht
  have h := congrArg R.toFun ht
  simpa [RealFlow.periodSubgroup, R.map_act] using h

/-- If the realization is injective, it reflects stabilizers exactly.  This is
the algebraic core of the canonical-factor argument used later in the
discrete-spectrum theorem. -/
theorem stabilizer_eq_of_injective
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    (hinj : Function.Injective R.toFun) (x : X) :
    source.toRealFlow.periodSubgroup x =
      target.toRealFlow.periodSubgroup (R.toFun x) := by
  apply le_antisymm
  · exact stabilizer_mono R x
  · intro t ht
    apply hinj
    simpa [RealFlow.periodSubgroup, R.map_act] using ht

/-- Inflation transports geometric fibers forward. -/
theorem fiber_inflate
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    {x₁ x₂ : X} (h : R.toFun x₁ = R.toFun x₂) :
    R.toFun (source.inflate x₁) =
      R.toFun (source.inflate x₂) := by
  rw [R.map_inflate, R.map_inflate, h]

/-- Translation transports geometric fibers.  This is the elementary
fiber-invariance statement behind coincidence classes. -/
theorem fiber_act
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    {x₁ x₂ : X} (h : R.toFun x₁ = R.toFun x₂) (t : ℝ) :
    R.toFun (source.act t x₁) =
      R.toFun (source.act t x₂) := by
  rw [R.map_act, R.map_act, h]

end GeometricRealization

namespace NonUnimodularTarget

open NonUnimodularInverseLimitFlow
open GeometricRealization

/-- A realization into the BBK non-unimodular target is just a realization
into the scaled natural-extension inflation-flow system constructed above. -/
abbrev InverseLimitRealization
    {X Y : Type*}
    (source : InflationFlowSystem X)
    (base : InflationFlowSystem Y)
    (hlambda : base.lambda ≠ 0)
    [PseudoMetricSpace (NaturalExtension base.inflate)] :=
  Realization source
    (naturalExtensionInflationFlowSystem base hlambda)

/-- Any such realization is automatically equivariant with the explicit
scaled coordinate action: coordinate n translates by λ⁻ⁿ. -/
theorem map_act_coord
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {base : InflationFlowSystem Y}
    (hlambda : base.lambda ≠ 0)
    [PseudoMetricSpace (NaturalExtension base.inflate)]
    (R : InverseLimitRealization source base hlambda)
    (t : ℝ) (x : X) (n : ℕ) :
    (R.toFun (source.act t x)).coord n =
      base.act (t / base.lambda ^ n) ((R.toFun x).coord n) := by
  rw [R.map_act]
  rfl

/-- At coordinate zero the geometric realization intertwines the original
translation flow without scaling. -/
theorem map_act_coord_zero
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {base : InflationFlowSystem Y}
    (hlambda : base.lambda ≠ 0)
    [PseudoMetricSpace (NaturalExtension base.inflate)]
    (R : InverseLimitRealization source base hlambda)
    (t : ℝ) (x : X) :
    (R.toFun (source.act t x)).coord 0 =
      base.act t ((R.toFun x).coord 0) := by
  simpa using map_act_coord hlambda R t x 0

/-- Inflation of the source becomes the inverse-limit shift on the geometric
target.  This is the second BBK commutative square in consumable form. -/
theorem map_inflate_eq_forward
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {base : InflationFlowSystem Y}
    (hlambda : base.lambda ≠ 0)
    [PseudoMetricSpace (NaturalExtension base.inflate)]
    (R : InverseLimitRealization source base hlambda)
    (x : X) :
    R.toFun (source.inflate x) =
      NaturalExtension.forward (R.toFun x) :=
  R.map_inflate x

end NonUnimodularTarget

open scoped Matrix

namespace NaturalLatticeTarget

/-- The algebraic datum behind BBK's natural compact target: an intrinsic
recurrence lattice preserved by the ambient additive endomorphism. -/
structure Target (G : Type*) [AddCommGroup G] where
  lattice : AddSubgroup G
  endomorphism : G →+ G
  invariant : lattice ≤ AddSubgroup.comap endomorphism lattice

variable {G : Type*} [AddCommGroup G]

/-- The ambient endomorphism descends to the natural-lattice quotient. -/
def Target.quotientEndomorphism (T : Target G) :
    (G ⧸ T.lattice) →+ (G ⧸ T.lattice) :=
  QuotientAddGroup.map T.lattice T.lattice T.endomorphism T.invariant

@[simp] theorem Target.quotientEndomorphism_mk
    (T : Target G) (x : G) :
    T.quotientEndomorphism (x : G ⧸ T.lattice) =
      (T.endomorphism x : G ⧸ T.lattice) := by
  simp [Target.quotientEndomorphism]

/-- BBK's non-unimodular geometric target: the inverse limit of the
endomorphism induced on the quotient by the intrinsic recurrence lattice. -/
abbrev Target.Solenoid (T : Target G) :=
  NaturalExtension T.quotientEndomorphism

/-- A compatible sequence of ambient representatives determines a point of
the natural-lattice inverse limit whenever every bonding discrepancy lies in
the recurrence lattice. -/
def Target.ofRepresentatives
    (T : Target G) (x : ℕ → G)
    (hbond : ∀ n,
      T.endomorphism (x (n + 1)) - x n ∈ T.lattice) :
    T.Solenoid where
  coord n := (x n : G ⧸ T.lattice)
  bond n := by
    rw [T.quotientEndomorphism_mk]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (hbond n)

@[simp] theorem Target.ofRepresentatives_coord
    (T : Target G) (x : ℕ → G)
    (hbond : ∀ n,
      T.endomorphism (x (n + 1)) - x n ∈ T.lattice)
    (n : ℕ) :
    (T.ofRepresentatives x hbond).coord n =
      (x n : G ⧸ T.lattice) :=
  rfl

/-- The representative construction is independent of all choices modulo
`Σ`, the exact unambiguity mechanism in BBK's geometric realization. -/
theorem Target.ofRepresentatives_eq_of_pointwise_difference
    (T : Target G)
    (x y : ℕ → G)
    (hx : ∀ n, T.endomorphism (x (n + 1)) - x n ∈ T.lattice)
    (hy : ∀ n, T.endomorphism (y (n + 1)) - y n ∈ T.lattice)
    (hxy : ∀ n, x n - y n ∈ T.lattice) :
    T.ofRepresentatives x hx = T.ofRepresentatives y hy := by
  apply NaturalExtension.ext_coord
  intro n
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hxy n)

end NaturalLatticeTarget

namespace NaturalExtension

/-- The bond equation descends from any deeper coordinate, not merely from
coordinate `n+1`.  This is the basic algebra used to turn cofinal finite-level
collapse into equality in the full inverse limit. -/
theorem iterate_bond
    {X : Type*} {f : X → X}
    (x : NaturalExtension f) (n k : ℕ) :
    (f^[k]) (x.coord (n + k)) = x.coord n := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      calc
        (f^[k]) (f (x.coord (n + Nat.succ k))) =
            (f^[k]) (x.coord (n + k)) := by
          apply congrArg (f^[k])
          simpa [Nat.add_assoc] using x.bond (n + k)
        _ = x.coord n := ih

/-- Equality on arbitrarily deep cofinal coordinates forces equality of the
whole inverse-limit points. -/
theorem eq_of_cofinal_coord_eq
    {X : Type*} {f : X → X}
    {x y : NaturalExtension f}
    (h : ∀ n, ∃ k, x.coord (n + k) = y.coord (n + k)) :
    x = y := by
  apply NaturalExtension.ext_coord
  intro n
  rcases h n with ⟨k, hk⟩
  calc
    x.coord n = (f^[k]) (x.coord (n + k)) :=
      (iterate_bond x n k).symm
    _ = (f^[k]) (y.coord (n + k)) := congrArg (f^[k]) hk
    _ = y.coord n := iterate_bond y n k

end NaturalExtension

namespace NaturalLatticeTarget

/-- Intrinsic inverse-limit fibre collapse.

Two correction histories need not agree at one uniformly bounded level.  It suffices
that beyond every level there is a deeper level at which their difference lies in the
intrinsic recurrence lattice.  Equality in the quotient at those cofinal levels then
propagates down the bonding maps and collapses the two inverse-limit points. -/
theorem Target.inverseLimit_fiber_collapse_of_cofinal_return_absorption
    {G : Type*} [AddCommGroup G]
    (T : Target G)
    (x y : ℕ → G)
    (hx : ∀ n, T.endomorphism (x (n + 1)) - x n ∈ T.lattice)
    (hy : ∀ n, T.endomorphism (y (n + 1)) - y n ∈ T.lattice)
    (habsorb : ∀ n, ∃ k, x (n + k) - y (n + k) ∈ T.lattice) :
    T.ofRepresentatives x hx = T.ofRepresentatives y hy := by
  apply NaturalExtension.eq_of_cofinal_coord_eq
  intro n
  rcases habsorb n with ⟨k, hk⟩
  exact ⟨k, QuotientAddGroup.eq_iff_sub_mem.mpr hk⟩

end NaturalLatticeTarget

namespace ReturnTowerQuotient

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Integer incidence is an additive endomorphism of the strand lattice. -/
def incidenceHom (M : Matrix A A ℤ) : (A → ℤ) →+ (A → ℤ) where
  toFun := M.mulVec
  map_zero' := by
    ext a
    simp [Matrix.mulVec]
  map_add' := by
    intro x y
    exact Matrix.mulVec_add M x y

/-- A source-linked return tower whose first-level carrier descends back into
the level-zero carrier produces the BBK natural-lattice quotient target.

The remaining hard recurrence theorem is therefore sharply isolated: prove
this stationary inclusion from the actual strand-return construction, rather
than postulating a torus or solenoid by hand. -/
def targetOfStationaryBase
    (M : Matrix A A ℤ)
    (T : LevelNaturality.ForwardLevelTower M)
    (hstationary : T.carrier 1 ≤ T.carrier 0) :
    NaturalLatticeTarget.Target (A → ℤ) where
  lattice := T.carrier 0
  endomorphism := incidenceHom M
  invariant := by
    intro x hx
    change M.mulVec x ∈ T.carrier 0
    exact hstationary (T.step 0 x hx)

/-- Equality of the first two intrinsic carriers is sufficient to construct
the natural-lattice quotient endomorphism. -/
def targetOfEqualFirstCarriers
    (M : Matrix A A ℤ)
    (T : LevelNaturality.ForwardLevelTower M)
    (hstable : T.carrier 1 = T.carrier 0) :
    NaturalLatticeTarget.Target (A → ℤ) :=
  targetOfStationaryBase M T (by rw [hstable])

end ReturnTowerQuotient

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace SubstitutionRecurrence


abbrev Lattice := A → ℤ

end SubstitutionRecurrence


/-!
# Recurrence fibres and the natural quotient

This round stays on the hard recurrence/fibre seam.

The intrinsic legal return carrier `Σ` is the incidence-saturated subgroup
generated by actual repeated labeled occurrences.  Here we use the
*reflected* stationarity

    A x ∈ Σ  ↔  x ∈ Σ

to prove a genuinely inverse-limit statement: for compatible representative
histories, equality modulo `Σ` at coordinate zero propagates uniquely through
every deeper coordinate.  Thus the inverse-limit fibre collapses from one natural-lattice congruence,
rather than from a separately postulated all-level equality.

The same carrier is then attached directly to finite strands.  The resulting
natural phase is equivariant under substitution, detects translations exactly
modulo `Σ`, and identifies the two vertices of every proof-relevant legal
return witness.  This is the first source-level geometric factor map whose
kernel is the recurrence lattice constructed from substitution occurrences.
-/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped Matrix

namespace NaturalLatticeTarget

variable {G : Type*} [AddCommGroup G]

/-- Reflected lattice invariance promotes one quotient congruence through an
entire compatible inverse-limit history.

This is stronger than the earlier cofinal-collapse lemma: no cofinal family of
separate congruences is required.  A single level-zero congruence determines
all deeper quotient coordinates because every bonding discrepancy lies in the
lattice and the ambient endomorphism reflects lattice membership. -/
theorem Target.ofRepresentatives_eq_of_initial_difference
    (T : Target G)
    (x y : ℕ → G)
    (hx : ∀ n, T.endomorphism (x (n + 1)) - x n ∈ T.lattice)
    (hy : ∀ n, T.endomorphism (y (n + 1)) - y n ∈ T.lattice)
    (hreflect : ∀ z, T.endomorphism z ∈ T.lattice → z ∈ T.lattice)
    (hzero : x 0 - y 0 ∈ T.lattice) :
    T.ofRepresentatives x hx = T.ofRepresentatives y hy := by
  apply T.ofRepresentatives_eq_of_pointwise_difference x y hx hy
  intro n
  induction n with
  | zero =>
      exact hzero
  | succ n ih =>
      apply hreflect
      rw [T.endomorphism.map_sub]
      have hdiff :
          (T.endomorphism (x (n + 1)) - x n) -
              (T.endomorphism (y (n + 1)) - y n) ∈ T.lattice :=
        T.lattice.sub_mem (hx n) (hy n)
      have hsum :
          ((T.endomorphism (x (n + 1)) - x n) -
              (T.endomorphism (y (n + 1)) - y n)) +
              (x n - y n) ∈ T.lattice :=
        T.lattice.add_mem hdiff ih
      convert hsum using 1 <;> abel

end NaturalLatticeTarget

namespace SubstitutionRecurrence

open NaturalLatticeTarget

variable {A : Type*} [Fintype A] [DecidableEq A]

end SubstitutionRecurrence


/-!
# Canonical history factor for the recurrence quotient

The recurrence lattice and its quotient solenoid are now built from actual
substitution returns.  This block attacks the next hard seam: constructing a
canonical factor from a genuine inverse-limit history of finite strands into
that solenoid, and identifying its complete fibre.

The key point is reflected stationarity of the saturated return lattice.
For two compatible strand histories, congruence of their coordinate-zero
basepoints modulo `Σ` propagates backwards through every desubstitution level.
Consequently the entire inverse-limit geometric factor has exactly the kernel
predicted by the intrinsic recurrence lattice.
-/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped Matrix

namespace SubstitutionRecurrence

open NaturalLatticeTarget

variable {A : Type*} [Fintype A] [DecidableEq A]

end SubstitutionRecurrence


/-!
# Adelic realization of the natural quotient

The intrinsic recurrence lattice now determines the complete fibre of the
canonical inverse-limit history phase.  This block connects that abstract
natural-lattice quotient to the completed finite adelic semantic target built
from stable real and p-adic coordinates.

This comparison is deliberately quotient-theoretic and is **not** the
constructor representation.  The finite adelic
embedding is faithful when at least one finite place is present, so quotienting
the carrier by the image of the recurrence lattice realizes exactly the same
kernel as quotienting the strand lattice by the recurrence lattice itself.
This is the algebraic bridge needed before transporting the inverse-limit
dynamics into the recovered adelic semantic realization.
-/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped Matrix

namespace FiniteAdelicCarrier

variable {A : Type*} [Fintype A] [DecidableEq A]

end FiniteAdelicCarrier


/-!
# Consequences of the recurrence quotient and adelic realization

The following independent consequences are collected here.

* Unimodular specialization: determinant ±1 kills the recovered finite-place
  support exactly.
* Semantic adelic dynamics: incidence descends to the completed quotient by
  the intrinsic return lattice, and the full inverse-limit adelic history
  factor gets an exact fibre theorem.
* Coincidence/fibre criterion: injectivity of the canonical history factor is
  reduced exactly to separation of return-congruent strand histories.
* Property F / tiling: a proof-relevant unique cover produces cover count one,
  hence multiplicity one and disjoint tile interiors.
* Stabilizer / spectrum: geometric realizations pull target eigenfunctions back
  and target periods constrain every nonvanishing pulled-back eigenfunction.

No chronology namespace is introduced; each declaration extends the
mathematical component it belongs to.
-/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

end AdelicRecovery

namespace FiniteAdelicCarrier

end FiniteAdelicCarrier

namespace SubstitutionRecurrence

end SubstitutionRecurrence

namespace MinervinoThuswaldnerBridge

/-- Compatibility wrapper for the canonical Foundations unique-cover count theorem. -/
theorem tileCoverCount_eq_one_of_unique_cover
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations)
    (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations →
      x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    tileCoverCount M.pieces M.translations x = 1 :=
  Foundations.RauzyTiling.tileCoverCount_eq_one_of_unique_cover
    M x q0 hq0 hx0 huniq

/-- Compatibility wrapper for the canonical Foundations simple-tiling theorem. -/
theorem simpleTiling_of_unique_cover
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations)
    (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations →
      x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    M.multiplicity = 1 ∧
      ∀ q₁ ∈ M.translations, ∀ q₂ ∈ M.translations, q₁ ≠ q₂ →
        Disjoint (interior (translatedTile (M.pieces q₁.2) q₁.1))
          (interior (translatedTile (M.pieces q₂.2) q₂.1)) :=
  Foundations.RauzyTiling.simpleTiling_of_unique_cover
    M x hxoff q0 hq0 hx0 huniq

/-- Exclusive origin plus uniqueness among zero-translation labels gives the
exact unique-cover witness required by `simpleTiling_of_unique_cover`.  The
finite zero-expansion graph theorem supplies `exclusiveOrigin`. -/
theorem origin_cover_unique_of_exclusiveOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : Foundations.RauzyCentralTile.CentralTileSetup B)
    (hex : exclusiveOrigin T)
    (q0 : ↥T.split.Hc × B)
    (hzeroUnique :
      ∀ q : ↥T.split.Hc × B, q ∈ T.srs → q.1 = 0 → q = q0) :
    ∀ q : ↥T.split.Hc × B, q ∈ T.srs →
      (0 : B → ℝ) ∈ translatedTile (T.subtile q.2) q.1.1 →
      q = q0 :=
  Foundations.RauzyBoundaryGraph.origin_cover_unique_of_exclusiveOrigin
    T hex q0 hzeroUnique

end MinervinoThuswaldnerBridge

namespace GeometricRealization

/-- Every target eigenfunction pulls back through a Barge geometric
realization with the same frequency.  Once the adelic quotient is equipped
with its compact-group characters, this is the direct spectral transport
used in §§9 and 13. -/
theorem Realization.pullback_eigenfunction
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    {α : ℝ} {f : Y → ℂ}
    (hf : IsFlowEigenfunction target.toRealFlow α f) :
    IsFlowEigenfunction source.toRealFlow α (f ∘ R.toFun) :=
  IsFlowEigenfunction.comp_equivariant
    source.toRealFlow target.toRealFlow R.toFun R.map_act hf


/-- An injective geometric realization transports not just individual
eigenfunctions but a whole point-separating eigenfamily.  This is the
algebraic/topological core of the discrete-spectrum direction once the compact
adelic quotient characters are supplied as the target family. -/
theorem Realization.pullback_eigenfamily_separates
    {X Y I : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : Realization source target)
    (hinj : Function.Injective R.toFun)
    (α : I → ℝ) (f : I → Y → ℂ)
    (hf : ∀ i, IsFlowEigenfunction target.toRealFlow (α i) (f i))
    (hsep : ∀ y₁ y₂, (∀ i, f i y₁ = f i y₂) → y₁ = y₂) :
    (∀ i,
      IsFlowEigenfunction source.toRealFlow (α i)
        ((f i) ∘ R.toFun)) ∧
      ∀ x₁ x₂, (∀ i, f i (R.toFun x₁) = f i (R.toFun x₂)) → x₁ = x₂ := by
  constructor
  · intro i
    exact R.pullback_eigenfunction (hf i)
  · intro x₁ x₂ h
    apply hinj
    exact hsep (R.toFun x₁) (R.toFun x₂) h

end GeometricRealization

namespace FlowSpectrum

/-- A nonvanishing eigenfunction evaluates every period through the trivial
circle character.  This is the exact algebraic period/frequency obstruction
behind the Fourier-annihilator description of §13. -/
theorem character_eq_one_of_period
    {X : Type*} (T : RealFlow X)
    {α t : ℝ} {f : X → ℂ} {x : X}
    (hf : IsFlowEigenfunction T α f)
    (hfx : f x ≠ 0)
    (ht : t ∈ T.periodSubgroup x) :
    circleCharacter α t = 1 := by
  have h := hf t x
  change T.act t x = x at ht
  rw [ht] at h
  apply mul_right_cancel₀ hfx
  simpa using h.symm

/-- Under an injective geometric realization, target periods are source
periods, so a nonvanishing pulled-back eigenfunction satisfies the same
period-character obstruction on either side. -/
theorem realization_character_eq_one_of_target_period
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : GeometricRealization.Realization source target)
    (hinj : Function.Injective R.toFun)
    {α t : ℝ} {f : Y → ℂ} {x : X}
    (hf : IsFlowEigenfunction target.toRealFlow α f)
    (hfx : f (R.toFun x) ≠ 0)
    (ht : t ∈ target.toRealFlow.periodSubgroup (R.toFun x)) :
    circleCharacter α t = 1 := by
  have hperiod :
      t ∈ source.toRealFlow.periodSubgroup x := by
    rw [GeometricRealization.stabilizer_eq_of_injective R hinj x]
    exact ht
  exact character_eq_one_of_period source.toRealFlow
    (R.pullback_eigenfunction hf) hfx hperiod

end FlowSpectrum

/-! =========================================================================
Round 69 checker-certified synthesis, promoted in round 70

These declarations compiled through the checker before the first reported
error in the previous kitchen-sink frontier.  They are now part of the proper
BBK development: unimodular adelic specialization, intrinsic-to-concrete
quotient comparison on phases, coincidence/return-lattice bridges, tiling
criteria, eigencharacter stabilizer algebra, conjugacy transport, and the
finite prefix/suffix boundary recognizability package.
========================================================================= -/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

end AdelicRecovery

namespace FiniteAdelicCarrier

end FiniteAdelicCarrier

namespace LevelNaturality

omit [DecidableEq A] in
/-- `advance` is an additive lattice endomorphism at every level, hence it
commutes with subtraction.  This is the exact algebra needed to compare
inflated basepoint differences. -/
theorem advance_sub
    (M : Matrix A A ℤ) (n : ℕ)
    (x y : Lattice (A := A)) :
    advance M n (x - y) = advance M n x - advance M n y := by
  rw [sub_eq_add_neg, advance_additive, advance_neg, sub_eq_add_neg]

end LevelNaturality

namespace CoincidenceWitness

end CoincidenceWitness

namespace SubstitutionRecurrence

end SubstitutionRecurrence

namespace MinervinoThuswaldnerBridge

/-- A `MultipleTilingBlock` of multiplicity one is an actual tiling, exact off the tile
boundaries, not merely a family with disjoint interiors. -/
theorem isTiling_of_multiplicity_one
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E)
    (hm : M.multiplicity = 1) :
    isTilingOn (offBoundary M.pieces M.translations) M.pieces M.translations := by
  unfold isTilingOn isMultipleTilingOn
  refine ⟨?_, by norm_num, ?_⟩
  · simpa [tileCover, translatedTile] using M.covering
  · intro x hx
    simpa [tileCoverCount, hm] using M.exactMultiplicity x hx

/-- A single proof-relevant uniquely covered point therefore upgrades the
multiple tiling all the way to an actual tiling. -/
theorem isTiling_of_unique_cover
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations)
    (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations →
      x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    isTilingOn (offBoundary M.pieces M.translations) M.pieces M.translations := by
  have hcount :=
    tileCoverCount_eq_one_of_unique_cover M x q0 hq0 hx0 huniq
  exact isTiling_of_multiplicity_one M
    (multiplicity_eq_one_of_once_covered M x hxoff hcount)

/-- The same unique-cover witness simultaneously gives the Foundations tiling
property and the disjoint-interior conclusion used by the Rauzy-fractal
formulation of §18. -/
theorem tiling_and_disjointInteriors_of_unique_cover
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations)
    (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations →
      x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    isTilingOn (offBoundary M.pieces M.translations) M.pieces M.translations ∧
      ∀ q₁ ∈ M.translations, ∀ q₂ ∈ M.translations, q₁ ≠ q₂ →
        Disjoint (interior (translatedTile (M.pieces q₁.2) q₁.1))
          (interior (translatedTile (M.pieces q₂.2) q₂.1)) := by
  have hs := simpleTiling_of_unique_cover M x hxoff q0 hq0 hx0 huniq
  exact ⟨isTiling_of_multiplicity_one M hs.1, hs.2⟩

/-- The finite zero-expansion graph criterion already gives the uniqueness
part of the origin-cover argument used in the Property-F-to-tiling theorem. -/
theorem origin_cover_unique_of_zeroGraphOnlyOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : Foundations.RauzyCentralTile.CentralTileSetup B)
    (hzero : zeroGraphOnlyOrigin T)
    (q0 : ↥T.split.Hc × B)
    (hzeroUnique :
      ∀ q : ↥T.split.Hc × B, q ∈ T.srs → q.1 = 0 → q = q0) :
    ∀ q : ↥T.split.Hc × B, q ∈ T.srs →
      (0 : B → ℝ) ∈ translatedTile (T.subtile q.2) q.1.1 →
      q = q0 := by
  exact origin_cover_unique_of_exclusiveOrigin T
    (exclusiveOrigin_of_zeroGraphOnlyOrigin T hzero) q0 hzeroUnique


/- Generic anchored finite depth is
`Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage_iff_finite_depth`;
the genuine MT criterion additionally fixes arithmetic-zero seeds. -/


end MinervinoThuswaldnerBridge

namespace FlowSpectrum

/-- The circle character is multiplicative in time. -/
theorem circleCharacter_add_time (α s t : ℝ) :
    circleCharacter α (s + t) =
      circleCharacter α s * circleCharacter α t := by
  unfold circleCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The kernel of a flow character is an additive subgroup of time. -/
noncomputable def characterKernel (α : ℝ) : AddSubgroup ℝ where
  carrier := {t | circleCharacter α t = 1}
  zero_mem' := by
    simp [circleCharacter]
  add_mem' := by
    intro s t hs ht
    change circleCharacter α s = 1 at hs
    change circleCharacter α t = 1 at ht
    change circleCharacter α (s + t) = 1
    rw [circleCharacter_add_time, hs, ht, mul_one]
  neg_mem' := by
    intro t ht
    change circleCharacter α t = 1 at ht
    change circleCharacter α (-t) = 1
    have hmul := circleCharacter_add_time α t (-t)
    have hzero : circleCharacter α (t + -t) = 1 := by
      simp [circleCharacter]
    rw [ht, one_mul] at hmul
    exact hmul.symm.trans hzero

/-- Every period at a point where an eigenfunction is nonzero lies in the
kernel of its frequency character. -/
theorem periodSubgroup_le_characterKernel
    {X : Type*} (T : RealFlow X)
    {α : ℝ} {f : X → ℂ} {x : X}
    (hf : IsFlowEigenfunction T α f)
    (hfx : f x ≠ 0) :
    T.periodSubgroup x ≤ characterKernel α := by
  intro t ht
  exact character_eq_one_of_period T hf hfx ht

/-- An injective geometric realization therefore identifies the source
stabilizer with a subgroup of every nonvanishing target eigencharacter
kernel. -/
theorem source_periodSubgroup_le_characterKernel_of_realization
    {X Y : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : GeometricRealization.Realization source target)
    (hinj : Function.Injective R.toFun)
    {α : ℝ} {f : Y → ℂ} {x : X}
    (hf : IsFlowEigenfunction target.toRealFlow α f)
    (hfx : f (R.toFun x) ≠ 0) :
    source.toRealFlow.periodSubgroup x ≤ characterKernel α := by
  intro t ht
  have ht' :
      t ∈ target.toRealFlow.periodSubgroup (R.toFun x) := by
    rw [← GeometricRealization.stabilizer_eq_of_injective R hinj x]
    exact ht
  exact realization_character_eq_one_of_target_period
    R hinj hf hfx ht'

/-- A family of nonvanishing eigenfunctions annihilates every source period
simultaneously after pullback through an injective geometric realization. -/
theorem realization_period_annihilated_by_eigenfamily
    {X Y I : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : GeometricRealization.Realization source target)
    (α : I → ℝ) (f : I → Y → ℂ)
    (hf : ∀ i, IsFlowEigenfunction target.toRealFlow (α i) (f i))
    {x : X}
    (hnz : ∀ i, f i (R.toFun x) ≠ 0)
    {t : ℝ} (ht : t ∈ source.toRealFlow.periodSubgroup x) :
    ∀ i, circleCharacter (α i) t = 1 := by
  intro i
  exact character_eq_one_of_period source.toRealFlow
    (R.pullback_eigenfunction (hf i)) (hnz i) ht


/-- The simultaneous kernel of a family of circle characters. -/
noncomputable def jointCharacterKernel
    {I : Type*} (α : I → ℝ) : AddSubgroup ℝ where
  carrier := {t | ∀ i, circleCharacter (α i) t = 1}
  zero_mem' := by
    intro i
    simp [circleCharacter]
  add_mem' := by
    intro s t hs ht i
    rw [circleCharacter_add_time, hs i, ht i, mul_one]
  neg_mem' := by
    intro t ht i
    have hmul := circleCharacter_add_time (α i) t (-t)
    have hzero : circleCharacter (α i) (t + -t) = 1 := by
      simp [circleCharacter]
    rw [ht i, one_mul] at hmul
    exact hmul.symm.trans hzero

/-- A nonvanishing eigenfamily forces the whole period subgroup into its joint
character kernel.  This is the subgroup-level form of the §13 spectral
annihilator mechanism. -/
theorem periodSubgroup_le_jointCharacterKernel
    {X I : Type*} (T : RealFlow X)
    (α : I → ℝ) (f : I → X → ℂ)
    (hf : ∀ i, IsFlowEigenfunction T (α i) (f i))
    {x : X} (hnz : ∀ i, f i x ≠ 0) :
    T.periodSubgroup x ≤ jointCharacterKernel α := by
  intro t ht i
  exact character_eq_one_of_period T (hf i) (hnz i) ht

/-- After pulling a target eigenfamily through a geometric realization, every
source period lies in the same simultaneous character kernel. -/
theorem source_periodSubgroup_le_jointCharacterKernel_of_realization
    {X Y I : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : GeometricRealization.Realization source target)
    (α : I → ℝ) (f : I → Y → ℂ)
    (hf : ∀ i, IsFlowEigenfunction target.toRealFlow (α i) (f i))
    {x : X} (hnz : ∀ i, f i (R.toFun x) ≠ 0) :
    source.toRealFlow.periodSubgroup x ≤ jointCharacterKernel α := by
  apply periodSubgroup_le_jointCharacterKernel
    source.toRealFlow α (fun i => (f i) ∘ R.toFun)
  · intro i
    exact R.pullback_eigenfunction (hf i)
  · exact hnz


/-- If a nonvanishing eigenfamily has trivial joint character kernel, then
the flow has no nonzero period at that point.  This is the exact subgroup
step used when a separating compact-group character family is available on
the geometric target. -/
theorem periodSubgroup_eq_bot_of_jointCharacterKernel_eq_bot
    {X I : Type*} (T : RealFlow X)
    (α : I → ℝ) (f : I → X → ℂ)
    (hf : ∀ i, IsFlowEigenfunction T (α i) (f i))
    {x : X} (hnz : ∀ i, f i x ≠ 0)
    (hker : jointCharacterKernel α = ⊥) :
    T.periodSubgroup x = ⊥ := by
  apply le_antisymm
  · have hle :=
      periodSubgroup_le_jointCharacterKernel T α f hf hnz
    simpa [hker] using hle
  · exact bot_le

/-- Equivalently, trivial joint character kernel rules out every nonzero
translation period at the chosen point. -/
theorem no_nonzero_period_of_jointCharacterKernel_eq_bot
    {X I : Type*} (T : RealFlow X)
    (α : I → ℝ) (f : I → X → ℂ)
    (hf : ∀ i, IsFlowEigenfunction T (α i) (f i))
    {x : X} (hnz : ∀ i, f i x ≠ 0)
    (hker : jointCharacterKernel α = ⊥) :
    ¬ ∃ t : ℝ, t ≠ 0 ∧ T.act t x = x := by
  rw [T.period_iff_not_free_at x]
  exact not_ne_iff.mpr
    (periodSubgroup_eq_bot_of_jointCharacterKernel_eq_bot
      T α f hf hnz hker)

/-- The same criterion applies after pulling a target eigenfamily through a
geometric realization. -/
theorem source_periodSubgroup_eq_bot_of_realization_eigenfamily
    {X Y I : Type*}
    {source : InflationFlowSystem X}
    {target : InflationFlowSystem Y}
    (R : GeometricRealization.Realization source target)
    (α : I → ℝ) (f : I → Y → ℂ)
    (hf : ∀ i, IsFlowEigenfunction target.toRealFlow (α i) (f i))
    {x : X} (hnz : ∀ i, f i (R.toFun x) ≠ 0)
    (hker : jointCharacterKernel α = ⊥) :
    source.toRealFlow.periodSubgroup x = ⊥ := by
  apply le_antisymm
  · have hle :=
      source_periodSubgroup_le_jointCharacterKernel_of_realization
        R α f hf hnz
    simpa [hker] using hle
  · exact bot_le


/-- Translation by an additive one-parameter subgroup is a real flow. -/
def additiveTranslationFlow
    {G : Type*} [AddCommGroup G]
    (orbit : ℝ →+ G) : RealFlow G where
  act t x := orbit t + x
  zero_act := by
    intro x
    simp
  add_act := by
    intro s t x
    rw [map_add]
    abel

/-- An additive character whose restriction to the one-parameter orbit is the
frequency character is a genuine flow eigenfunction.  This is the Fourier
bridge used by the Kronecker compact-group side of §13. -/
theorem addChar_isFlowEigenfunction
    {G : Type*} [AddCommGroup G]
    (orbit : ℝ →+ G) (χ : AddChar G ℂ) (α : ℝ)
    (hfreq : ∀ t, χ (orbit t) = circleCharacter α t) :
    IsFlowEigenfunction (additiveTranslationFlow orbit) α χ := by
  intro t x
  change χ (orbit t + x) = circleCharacter α t * χ x
  rw [χ.map_add_eq_mul, hfreq t]

/-- A point-separating family of such additive characters is therefore a
point-separating family of genuine eigenfunctions for the translation flow. -/
theorem addChar_eigenfamily_separates
    {G I : Type*} [AddCommGroup G]
    (orbit : ℝ →+ G)
    (χ : I → AddChar G ℂ) (α : I → ℝ)
    (hfreq : ∀ i t, χ i (orbit t) = circleCharacter (α i) t)
    (hsep : ∀ x y : G, (∀ i, χ i x = χ i y) → x = y) :
    (∀ i,
      IsFlowEigenfunction (additiveTranslationFlow orbit)
        (α i) (χ i)) ∧
      ∀ x y : G, (∀ i, χ i x = χ i y) → x = y := by
  refine ⟨?_, hsep⟩
  intro i
  exact addChar_isFlowEigenfunction orbit (χ i) (α i) (hfreq i)

/-- For a translation flow, the stabilizer of every point is exactly the
kernel of the one-parameter subgroup.  This is the basepoint-independent
Kronecker stabilizer calculation used on the compact-group side of §13. -/
theorem additiveTranslationFlow_periodSubgroup_eq_ker
    {G : Type*} [AddCommGroup G]
    (orbit : ℝ →+ G) (x : G) :
    (additiveTranslationFlow orbit).periodSubgroup x = orbit.ker := by
  ext t
  change orbit t + x = x ↔ orbit t = 0
  constructor
  · intro h
    have h' : orbit t + x = 0 + x := by
      simpa using h
    exact add_right_cancel h'
  · intro h
    rw [h, zero_add]

/-- Translation-flow stabilizers do not depend on the chosen basepoint. -/
theorem additiveTranslationFlow_periodSubgroup_eq
    {G : Type*} [AddCommGroup G]
    (orbit : ℝ →+ G) (x y : G) :
    (additiveTranslationFlow orbit).periodSubgroup x =
      (additiveTranslationFlow orbit).periodSubgroup y := by
  rw [additiveTranslationFlow_periodSubgroup_eq_ker,
    additiveTranslationFlow_periodSubgroup_eq_ker]


end FlowSpectrum

/-- Transporting a real flow through an equivalence preserves the complete
period subgroup at corresponding points. -/
theorem RealFlow.periodSubgroup_transport
    {X Y : Type*} (e : X ≃ Y) (T : RealFlow X) (x : X) :
    (T.transport e).periodSubgroup (e x) = T.periodSubgroup x := by
  ext t
  simp [RealFlow.periodSubgroup, RealFlow.transport]

/-- Commutation of two real actions is invariant under transport through an
equivalence in both directions. -/
theorem actionsCommute_transport_iff
    {X Y : Type*} (e : X ≃ Y) (T S : RealFlow X) :
    ActionsCommute (T.transport e) (S.transport e) ↔
      ActionsCommute T S := by
  constructor
  · intro h t s x
    apply e.injective
    simpa [RealFlow.transport] using h t s (e x)
  · exact actionsCommute_transport e T S

/-! -------------------------------------------------------------------------
§20.  Boundary recognizability for complete substituted words
------------------------------------------------------------------------- -/


/-! -------------------------------------------------------------------------
§19.  Barge–Diamond lattice-line obstruction
------------------------------------------------------------------------- -/

/-- The core algebraic contradiction in the two-letter Barge–Diamond route:
an irrational real eigenvalue cannot have a nonzero integral coordinate in an
integer eigenvector. -/
theorem irrational_eigenvalue_has_no_integer_eigenvector_coordinate
    {I : Type*} [Fintype I]
    (M : Matrix I I ℤ) (w : I → ℤ) (β : ℝ)
    (hβ : Irrational β) (i : I) (hwi : w i ≠ 0)
    (heig : β * (w i : ℝ) = ((M.mulVec w) i : ℝ)) :
    False := by
  have hwi' : (w i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hwi
  have hrat : β = ((M.mulVec w) i : ℝ) / (w i : ℝ) := by
    field_simp
    linarith [heig]
  exact hβ.ne_rational ((M.mulVec w) i) (w i) hrat

/-- Coordinate-free form: an integer matrix has no nonzero integral
eigenvector for an irrational real eigenvalue. -/
theorem irrational_eigenvalue_has_no_nonzero_integer_eigenvector
    {I : Type*} [Fintype I]
    (M : Matrix I I ℤ) (w : I → ℤ) (β : ℝ)
    (hβ : Irrational β) (hw : w ≠ 0)
    (heig : ∀ i, β * (w i : ℝ) = ((M.mulVec w) i : ℝ)) :
    False := by
  have hex : ∃ i, w i ≠ 0 := by
    by_contra hnone
    apply hw
    funext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  exact irrational_eigenvalue_has_no_integer_eigenvector_coordinate
    M w β hβ i hi (heig i)

/-! =========================================================================
§§15, 17, 21. Certified conjugacy and graph-closure calculus (hard round 70)
========================================================================= -/

/-- Dynamical conjugacies are symmetric. -/
def FiniteAdelicCarrier.Executable.DynamicalConjugacy.symm
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g) :
    DynamicalConjugacy g f where
  equiv := C.equiv.symm
  intertwine := by
    intro y
    apply C.equiv.injective
    simpa using (C.intertwine (C.equiv.symm y)).symm

/-- Dynamical conjugacies compose. -/
def FiniteAdelicCarrier.Executable.DynamicalConjugacy.trans
    {X Y Z : Type*} {f : X → X} {g : Y → Y} {h : Z → Z}
    (C : DynamicalConjugacy f g)
    (D : DynamicalConjugacy g h) :
    DynamicalConjugacy f h where
  equiv := C.equiv.trans D.equiv
  intertwine := by
    intro x
    simp only [Equiv.trans_apply]
    rw [C.intertwine, D.intertwine]

/-- A conjugacy of bonding maps lifts canonically to an equivalence of their
natural extensions. -/
def FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionEquiv
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g) :
    NaturalExtension f ≃ NaturalExtension g :=
  NaturalExtension.mapEquiv C.equiv C.intertwine

/-- The lifted §21 equivalence conjugates the invertible forward shifts. -/
theorem FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionEquiv_forward
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g)
    (x : NaturalExtension f) :
    C.naturalExtensionEquiv x.forward =
      (C.naturalExtensionEquiv x).forward :=
  NaturalExtension.mapEquiv_forward C.equiv C.intertwine x

/-- It also conjugates the inverse shift. -/
theorem FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionEquiv_backward
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g)
    (x : NaturalExtension f) :
    C.naturalExtensionEquiv x.backward =
      (C.naturalExtensionEquiv x).backward :=
  NaturalExtension.mapEquiv_backward C.equiv C.intertwine x

/-- The lifted conjugacy intertwines every positive forward-shift iterate. -/
theorem FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionEquiv_forward_iterate
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g)
    (x : NaturalExtension f) :
    ∀ n,
      C.naturalExtensionEquiv ((NaturalExtension.forward^[n]) x) =
        (NaturalExtension.forward^[n]) (C.naturalExtensionEquiv x)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        C.naturalExtensionEquiv_forward,
        C.naturalExtensionEquiv_forward_iterate x n]

/-- Likewise for every backward-shift iterate. -/
theorem FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionEquiv_backward_iterate
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g)
    (x : NaturalExtension f) :
    ∀ n,
      C.naturalExtensionEquiv ((NaturalExtension.backward^[n]) x) =
        (NaturalExtension.backward^[n]) (C.naturalExtensionEquiv x)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        C.naturalExtensionEquiv_backward,
        C.naturalExtensionEquiv_backward_iterate x n]

/-- Appendix §21, packaged at the dynamical level: a conjugacy of the bonding
maps induces a conjugacy of the forward natural-extension shifts. -/
def FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionForwardConjugacy
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g) :
    DynamicalConjugacy
      (NaturalExtension.forward (f := f))
      (NaturalExtension.forward (f := g)) where
  equiv := C.naturalExtensionEquiv
  intertwine := C.naturalExtensionEquiv_forward

/-- The same lifted equivalence is also a conjugacy of the inverse shifts. -/
def FiniteAdelicCarrier.Executable.DynamicalConjugacy.naturalExtensionBackwardConjugacy
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g) :
    DynamicalConjugacy
      (NaturalExtension.backward (f := f))
      (NaturalExtension.backward (f := g)) where
  equiv := C.naturalExtensionEquiv
  intertwine := C.naturalExtensionEquiv_backward

namespace BalancedGraph

end BalancedGraph


/-! =========================================================================
Hard round 73: certified adelic target and Appendix §20 finite core
========================================================================= -/

open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace FiniteAdelicCarrier

end FiniteAdelicCarrier

/-! The remainder develops the extended natural-extension factorization. -/

/-! -------------------------------------------------------------------------
Adelic residual extension: invariant intrinsic image and explicit residual
------------------------------------------------------------------------- -/

namespace FiniteAdelicCarrier

end FiniteAdelicCarrier

/-! -------------------------------------------------------------------------
§20. Barge--Kwapisz Appendix recognizability: primary-source skeleton
------------------------------------------------------------------------- -/


end Foundations
