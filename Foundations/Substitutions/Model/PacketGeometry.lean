import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration
import Foundations.Substitutions.Model.NeutralAlgebra

/-!
# Complete indexed overlap packets

Outgoing children are DEFINED by the original words and exact interval
geometry. A finite packet supplies their normalized target lookup and
checks it for EVERY actual child. Coincidence exits are never pruned here.
The weighted row identity is a consequence, not a replacement certificate.
-/
namespace Foundations.Substitutions.Model

open PairedOccurrenceEnumeration

variable {Label Node K : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem stateMass_translate (sys : SubstitutionData Label K) (s : PairState Label K) (c : K) :
    stateMass sys (PairedOccurrenceEnumeration.translate c s)=stateMass sys s := by
  unfold stateMass intervalOverlap PairedOccurrenceEnumeration.translate
  dsimp only
  rw [add_right_comm s.plusLeft c,add_right_comm s.minusLeft c,
    min_add_add_right,max_add_add_right,add_sub_add_right_eq_sub]

theorem stateMass_normalise (sys : SubstitutionData Label K) (s : PairState Label K) :
    stateMass sys (normalise s)=stateMass sys s := by
  rw [normalise_eq_translate,stateMass_translate]

structure CompletePacket (Label Node K : Type*) [DecidableEq Label] [Fintype Node] [DecidableEq Node]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  system : SubstitutionData Label K
  one_le_beta : 1 ≤ system.beta
  length_positive : ∀ a, 0<system.length a
  substitution_length : ∀ a, wordLength system.length (system.word a)=system.beta*system.length a
  state : Node → PairState Label K
  state_injective : Function.Injective state
  normalised : ∀ i, normalise (state i)=state i
  overlap : ∀ i, InteriorOverlap system (state i)
  target : Node → (ℕ × ℕ) → Node
  child_normalises : ∀ i e, e∈overlappingChildren system (state i) →
    normalise e.2=state (target i e.1)

namespace CompletePacket

variable (C : CompletePacket Label Node K)

def children (i : Node) : List ((ℕ × ℕ) × PairState Label K) :=
  overlappingChildren C.system (C.state i)

def targets (i : Node) : List Node := (C.children i).map (fun e => C.target i e.1)

def mass (i : Node) : K := stateMass C.system (C.state i)

def coincidence (i : Node) : Bool :=
  decide ((C.state i).plusLabel=(C.state i).minusLabel ∧ separation (C.state i)=0)

abbrev NC := {i : Node // C.coincidence i=false}
abbrev Coin := {i : Node // C.coincidence i≠false}

def countMatrix : Matrix Node Node ℕ := fun i j => (C.targets i).count j

def ncCountMatrix : Matrix C.NC C.NC K := fun i j => (C.countMatrix i.val j.val : K)

def neutralSurvival : Matrix C.NC C.NC K := survivalMatrix C.system.beta (fun i => C.mass i.val) C.ncCountMatrix

def neutralH : Matrix C.NC C.NC K := neutralHamiltonian C.system.beta (fun i => C.mass i.val) C.ncCountMatrix

theorem mass_positive (i : Node) : 0<C.mass i :=
  overlap_mass_positive C.system C.length_positive (C.state i) (C.overlap i)

theorem indexed_target_mass (i : Node) (e : (ℕ × ℕ) × PairState Label K) (member : e∈C.children i) :
    C.mass (C.target i e.1)=stateMass C.system e.2 := by
  rw [mass,← C.child_normalises i e member,stateMass_normalise]

/-- Uses the complete original indexed enumeration and its interval
partition theorem. An accidentally balanced fabricated graph does not
satisfy the packet's geometric certificate. -/
theorem overlap_partition (i : Node) :
    ((C.targets i).map C.mass).sum=C.system.beta*C.mass i := by
  have equation := enumerated_child_mass C.system (fun a => (C.length_positive a).le)
    (zero_lt_one.trans_le C.one_le_beta).le C.substitution_length (C.state i)
  rw [targets,List.map_map]
  calc
    _=((C.children i).map (fun e => stateMass C.system e.2)).sum := by
      congr 1
      exact List.map_congr_left fun e he => C.indexed_target_mass i e he
    _=C.system.beta*C.mass i := equation

theorem weighted_list_count (xs : List Node) (f : Node → K) :
    (∑ j, (xs.count j:K)*f j)=(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have counts (j : Node) : ((a::xs).count j:K)=(xs.count j:K)+(if a=j then 1 else 0) := by
      by_cases same : a=j <;> simp [same]
    simp_rw [counts,add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp [add_comm]

theorem complete_mass_row (i : Node) :
    (∑ j, (C.countMatrix i j:K)*C.mass j)=C.system.beta*C.mass i := by
  change (∑ j, ((C.targets i).count j:K)*C.mass j)=_
  rw [weighted_list_count,C.overlap_partition]

theorem full_normalized_row (i : Node) :
    (∑ j, survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y:K)) i j)=1 := by
  simp only [survivalMatrix,← Finset.sum_div]
  rw [C.complete_mass_row]
  exact div_self (mul_pos (zero_lt_one.trans_le C.one_le_beta) (C.mass_positive i)).ne'

theorem ncCount_nonnegative (i j : C.NC) : 0≤C.ncCountMatrix i j := Nat.cast_nonneg _

theorem survival_nonnegative (i j : C.NC) : 0≤C.neutralSurvival i j := by
  exact div_nonneg (mul_nonneg (C.ncCount_nonnegative i j) (C.mass_positive j.val).le)
    (mul_pos (zero_lt_one.trans_le C.one_le_beta) (C.mass_positive i.val)).le

def absorptionFraction (i : C.NC) : K :=
  ∑ j : C.Coin, survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y:K)) i.val j.val

theorem full_entry_nonnegative (i j : Node) :
    0 ≤ survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y:K)) i j :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (C.mass_positive j).le)
    (mul_pos (zero_lt_one.trans_le C.one_le_beta) (C.mass_positive i)).le

theorem absorptionFraction_nonnegative (i : C.NC) : 0≤C.absorptionFraction i :=
  Finset.sum_nonneg fun j _ => C.full_entry_nonnegative i.val j.val

theorem survival_absorption_row (i : C.NC) :
    (∑ j : C.NC, C.neutralSurvival i j)+C.absorptionFraction i=1 := by
  have split := Fintype.sum_subtype_add_sum_subtype (fun j => C.coincidence j=false)
    (fun j => survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y:K)) i.val j)
  exact split.trans (C.full_normalized_row i.val)

theorem survival_substochastic (i : C.NC) : (∑ j : C.NC, C.neutralSurvival i j)≤1 := by
  have loss := C.absorptionFraction_nonnegative i
  have row := C.survival_absorption_row i
  linarith

theorem absorptionFraction_exact_length (i : C.NC) :
    C.absorptionFraction i=(∑ j : C.Coin, (C.countMatrix i.val j.val:K)*C.mass j.val)/
      (C.system.beta*C.mass i.val) := by
  simp only [absorptionFraction,survivalMatrix,Finset.sum_div]

end CompletePacket

section RealPacket

variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
    (C : CompletePacket Label Node ℝ)

/-- For the actual indexed packet, the characteristic polynomial of the
NC child-count matrix is an exact positive-definiteness certificate. -/
theorem CompletePacket.neutral_posDef_iff_charpoly_nonzero :
    C.neutralH.PosDef ↔ C.ncCountMatrix.charpoly.eval C.system.beta ≠ 0 := by
  classical
  have beta : C.system.beta ≠ 0 := (zero_lt_one.trans_le C.one_le_beta).ne'
  have lengths : ∀ i : C.NC, C.mass i.val ≠ 0 := fun i => (C.mass_positive i.val).ne'
  exact neutral_gap_certificate C.system.beta (fun i : C.NC => C.mass i.val)
    C.ncCountMatrix beta lengths

end RealPacket
end Foundations.Substitutions.Model
