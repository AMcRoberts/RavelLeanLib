import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyAdelic
import Foundations.AdelicPowerBasis
import Foundations.PrimeIdealLattices
import Foundations.RauzyBoundaryGraph
import Foundations.RauzyCentralTile
import Foundations.RauzyTiling
import Foundations.FiniteDescent

/-!
# Central-tile geometric bridge layer

This file isolates substitution-independent lemmas used in the geometric theory of
dominant-contracting substitutions.  Following Barge--Kwapisz, it treats the lattice automorphism,
real-flow, homoclinic-return, return-module duality, commuting stable/unstable actions,
and finite descending arguments that underlie the passage from substitution strands to
a geometric factor.  The central-tile background is the Rauzy/Arnoux--Ito geometric
realization.

The declarations are deliberately abstract: they prove algebraic or dynamical facts for
an arbitrary central-tile setup (and, where possible, for arbitrary groups or flows),
rather than for the particular Dumont--Thomas family used later.  Natural-extension,
recognizability, and substitution-specific balanced-pair arguments are developed in the
modules that import this one.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped Matrix
open Foundations.RauzyBoundaryGraph
open Foundations.RauzyTiling
open Foundations.ConditionFDescent

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A concrete certificate that an integer matrix is unimodular.  This is a
more useful library object than merely storing `det = ±1`: it supplies the
integral inverse used throughout the strand and torus constructions. -/
structure IntegralMatrixInverse (M : Matrix A A ℤ) where
  inv : Matrix A A ℤ
  mul_inv : M * inv = 1
  inv_mul : inv * M = 1

theorem IntegralMatrixInverse.mulVec_inv
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) (x : A → ℤ) :
    M.mulVec (U.inv.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, U.mul_inv]
  simp

theorem IntegralMatrixInverse.inv_mulVec
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) (x : A → ℤ) :
    U.inv.mulVec (M.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, U.inv_mul]
  simp

/-- A unimodular incidence action is injective on lattice vectors. -/
theorem IntegralMatrixInverse.mulVec_injective
    {M : Matrix A A ℤ} (U : IntegralMatrixInverse M) :
    Function.Injective M.mulVec := by
  intro x y h
  have := congrArg U.inv.mulVec h
  simpa [U.inv_mulVec] using this

/-! =========================================================================
§4. Translation periodicity and aperiodicity
========================================================================= -/

/-- A real flow, kept independent of topology so the algebraic part of §§3–4
and §§11–16 can proceed in parallel with the topological construction. -/
structure RealFlow (X : Type*) where
  act : ℝ → X → X
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ s t x, act (s + t) x = act s (act t x)

/-- Translation periods of one point form an additive subgroup of `ℝ`. -/
def RealFlow.periodSubgroup {X : Type*} (T : RealFlow X) (x : X) :
    AddSubgroup ℝ where
  carrier := {t | T.act t x = x}
  zero_mem' := T.zero_act x
  add_mem' := by
    intro s t hs ht
    simp only [Set.mem_ofPred_eq] at hs ht ⊢
    rw [T.add_act, ht, hs]
  neg_mem' := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have h := T.add_act (-t) t x
    rw [show (-t + t : ℝ) = 0 by ring, T.zero_act, ht] at h
    exact h.symm

theorem RealFlow.period_iff_not_free_at
    {X : Type*} (T : RealFlow X) (x : X) :
    (∃ t : ℝ, t ≠ 0 ∧ T.act t x = x) ↔
      T.periodSubgroup x ≠ ⊥ := by
  constructor
  · rintro ⟨t, ht, htx⟩ hbot
    have : t ∈ (⊥ : AddSubgroup ℝ) := by
      rw [← hbot]
      exact htx
    exact ht (by simpa using this)
  · intro hne
    have : ∃ t, t ∈ T.periodSubgroup x ∧ t ∉ (⊥ : AddSubgroup ℝ) := by
      simpa [SetLike.ext'_iff] using
        SetLike.exists_of_lt (show (⊥ : AddSubgroup ℝ) < T.periodSubgroup x from
          lt_of_le_of_ne bot_le (Ne.symm hne))
    rcases this with ⟨t, ht, ht0⟩
    exact ⟨t, by simpa using ht0, ht⟩


/-! =========================================================================
§9. Flow eigenfunctions: the algebra needed before measure theory
========================================================================= -/

noncomputable def circleCharacter (α t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α * t))

def IsFlowEigenfunction {X : Type*} (T : RealFlow X)
    (α : ℝ) (f : X → ℂ) : Prop :=
  ∀ t x, f (T.act t x) = circleCharacter α t * f x

theorem circleCharacter_add_frequency (α β t : ℝ) :
    circleCharacter (α + β) t =
      circleCharacter α t * circleCharacter β t := by
  unfold circleCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Pointwise products add flow eigenfrequencies. -/
theorem IsFlowEigenfunction.mul
    {X : Type*} {T : RealFlow X} {α β : ℝ} {f g : X → ℂ}
    (hf : IsFlowEigenfunction T α f)
    (hg : IsFlowEigenfunction T β g) :
    IsFlowEigenfunction T (α + β) (fun x => f x * g x) := by
  intro t x
  show f (T.act t x) * g (T.act t x) = circleCharacter (α + β) t * (f x * g x)
  rw [hf, hg, circleCharacter_add_frequency]
  ring

theorem constant_one_is_eigenfunction {X : Type*} (T : RealFlow X) :
    IsFlowEigenfunction T 0 (fun _ => (1 : ℂ)) := by
  intro t x
  simp [circleCharacter]


/-! =========================================================================
§11. Homoclinic returns and stabilizers
========================================================================= -/

/-- The exact algebraic relation (1.2), detached from topology:
`Φ(Tᵗx) = T^(λt)(Φx)`. -/
structure InflationFlowSystem (X : Type*) extends RealFlow X where
  inflate : X → X
  lambda : ℝ
  inflate_flow : ∀ t x,
    inflate (act t x) = act (lambda * t) (inflate x)

theorem InflationFlowSystem.iterate_inflate_flow
    {X : Type*} (S : InflationFlowSystem X)
    (n : ℕ) (t : ℝ) (x : X) :
    (S.inflate^[n]) (S.act t x) =
      S.act ((S.lambda ^ n) * t) ((S.inflate^[n]) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        S.inflate_flow]
      congr 1
      rw [pow_succ]
      ring

section StableMetric

variable {X : Type*} [PseudoMetricSpace X]

def StableRelated (S : InflationFlowSystem X) (x y : X) : Prop :=
  Filter.Tendsto
    (fun n : ℕ => dist ((S.inflate^[n]) x) ((S.inflate^[n]) y)
    ) Filter.atTop (nhds 0)

@[refl] theorem StableRelated.refl (S : InflationFlowSystem X) (x : X) :
    StableRelated S x x := by
  have : (fun n : ℕ => dist ((S.inflate^[n]) x) ((S.inflate^[n]) x)) = fun _ => (0 : ℝ) := by
    funext n; simp
  unfold StableRelated
  rw [this]
  exact tendsto_const_nhds

@[symm] theorem StableRelated.symm
    (S : InflationFlowSystem X) {x y : X}
    (h : StableRelated S x y) :
    StableRelated S y x := by
  simpa [StableRelated, dist_comm] using h

def homoclinicReturnSet (S : InflationFlowSystem X) (x : X) : Set ℝ :=
  {t | StableRelated S x (S.act t x)}

@[simp] theorem zero_mem_homoclinicReturnSet
    (S : InflationFlowSystem X) (x : X) :
    0 ∈ homoclinicReturnSet S x := by
  show StableRelated S x (S.act 0 x)
  rw [S.zero_act]

end StableMetric


/-! =========================================================================
§12. Asubharmonicity: generation of the full integer lattice
========================================================================= -/

def intBasis (a : A) : A → ℤ :=
  fun b => if b = a then 1 else 0

omit [Fintype A] in
@[simp] theorem intBasis_apply_same (a : A) : intBasis a a = 1 := by
  simp [intBasis]

/-- Every integer lattice vector is the sum of its coordinates times the
standard basis.  This is the exact final algebraic step in Theorem 12.1 once
the geometric argument has placed all `e_i` in the return subgroup. -/
theorem intVector_eq_sum_basis (x : A → ℤ) :
    x = ∑ a, x a • intBasis a := by
  funext b
  simp [intBasis]

/-- Any additive subgroup containing all standard basis vectors is all of
`ℤ^A`. -/
theorem addSubgroup_eq_top_of_basis_mem
    (H : AddSubgroup (A → ℤ))
    (hbasis : ∀ a, intBasis a ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro x hx
  rw [intVector_eq_sum_basis x]
  exact AddSubgroup.sum_mem H (fun a ha => H.zsmul_mem (hbasis a) (x a))


/-! =========================================================================
§13. Fourier dual of the return module
========================================================================= -/

def IsIntegralReal (x : ℝ) : Prop :=
  ∃ z : ℤ, x = z

/-- Frequencies integral on a return subgroup form the Fourier annihilator.
This is the algebraic object behind the "frequencies vs periods" duality in
§13. -/
def FourierAnnihilator (H : AddSubgroup ℝ) : AddSubgroup ℝ where
  carrier := {α | ∀ t ∈ H, IsIntegralReal (α * t)}
  zero_mem' := by
    intro t ht
    exact ⟨0, by simp [IsIntegralReal]⟩
  add_mem' := by
    intro α β hα hβ t ht
    rcases hα t ht with ⟨m, hm⟩
    rcases hβ t ht with ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [add_mul, hm, hn]
    norm_num
  neg_mem' := by
    intro α hα t ht
    rcases hα t ht with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [neg_mul, hm]
    norm_num

/-- Larger return modules have smaller Fourier annihilators. -/
theorem FourierAnnihilator_antitone
    {H K : AddSubgroup ℝ} (hHK : H ≤ K) :
    FourierAnnihilator K ≤ FourierAnnihilator H := by
  intro α hα t ht
  exact hα t (hHK ht)


/-! =========================================================================
§15. Duality isomorphism: conjugacy as a first-class object
========================================================================= -/

/-- Conjugacy between the source action and its geometric realization. -/
structure DynamicalConjugacy {X Y : Type*}
    (f : X → X) (g : Y → Y) where
  equiv : X ≃ Y
  intertwine : ∀ x, equiv (f x) = g (equiv x)

theorem DynamicalConjugacy.intertwine_iterate
    {X Y : Type*} {f : X → X} {g : Y → Y}
    (C : DynamicalConjugacy f g) (n : ℕ) (x : X) :
    C.equiv ((f^[n]) x) = (g^[n]) (C.equiv x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        C.intertwine, ih]

/-- Transport a real flow across an equivalence.  This is the mechanism used
in §15 to put the unstable and stable actions on one common space. -/
def RealFlow.transport {X Y : Type*} (e : X ≃ Y) (T : RealFlow X) :
    RealFlow Y where
  act t y := e (T.act t (e.symm y))
  zero_act y := by simp [T.zero_act]
  add_act s t y := by simp [T.add_act]


/-! =========================================================================
§16. Commutation of unstable and stable actions
========================================================================= -/

def ActionsCommute {X : Type*} (T S : RealFlow X) : Prop :=
  ∀ t s x, T.act t (S.act s x) = S.act s (T.act t x)

/-- If two actions commute, the stabilizer for one action is constant along
every orbit of the other.  This is the exact algebraic heart of the forward
implication in Proposition 16.1. -/
theorem periodSubgroup_eq_along_commuting_orbit
    {X : Type*} (T S : RealFlow X)
    (hcomm : ActionsCommute T S) (s : ℝ) (x : X) :
    T.periodSubgroup (S.act s x) = T.periodSubgroup x := by
  ext t
  constructor
  · intro ht
    have ht' : T.act t (S.act s x) = S.act s x := ht
    have h1 := congrArg (S.act (-s)) ht'
    rw [← hcomm t (-s) (S.act s x)] at h1
    rw [← S.add_act, neg_add_cancel, S.zero_act] at h1
    exact h1
  · intro ht
    have ht' : T.act t x = x := ht
    show T.act t (S.act s x) = S.act s x
    rw [show T.act t (S.act s x) = S.act s (T.act t x) from hcomm t s x, ht']


/-! =========================================================================
§17. Algorithms: finite descending certificates
========================================================================= -/

/-- A finite-state coincidence argument by well-founded descent.  From every
noncoincidence state one chooses a child of strictly smaller natural-number rank; hence
iteration must reach a coincidence state.  This is the abstract termination principle
used by finite balanced-pair proofs. -/
structure DescendingCoincidenceCertificate (State : Type*) where
  child : State → State → Prop
  coincidence : State → Prop
  rank : State → ℕ
  progress : ∀ s, ¬ coincidence s →
    ∃ t, child s t ∧ rank t < rank s

def DescendingCoincidenceCertificate.Reaches
    {State : Type*} (C : DescendingCoincidenceCertificate State)
    (s t : State) : Prop :=
  Relation.ReflTransGen C.child s t

theorem DescendingCoincidenceCertificate.reaches_coincidence
    {State : Type*} (C : DescendingCoincidenceCertificate State) :
    ∀ s, ∃ t, C.Reaches s t ∧ C.coincidence t := by
  intro s
  induction h : C.rank s using Nat.strong_induction_on generalizing s with
  | h n ih =>
      by_cases hs : C.coincidence s
      · exact ⟨s, Relation.ReflTransGen.refl, hs⟩
      · rcases C.progress s hs with ⟨u, hsu, hrank⟩
        have hu := ih (C.rank u) (by simpa [h] using hrank) u rfl
        rcases hu with ⟨t, hut, ht⟩
        exact ⟨t, Relation.ReflTransGen.head hsu hut, ht⟩



end FiniteAdelicCarrier.Executable
end Foundations
