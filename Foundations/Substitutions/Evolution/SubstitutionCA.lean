import Foundations.Substitutions.Dynamics.CoreTheorems
import Foundations.Substitutions.Evolution.OracleCA

/-! The general substitution theorem applied to a chronological directive
block. Occurrence paths are retained in the face field. Forgetting only the
paths gives the ordered substitution word used by the slot theorem. -/
namespace Ravel

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource
open Foundations.Substitutions.Evolution
namespace CA
open FaceOracle

variable {n : ℕ}

/-- One block is a substitution, even if it erases every letter. -/
def rule (u : List (Rule n)) : Subst n :=
  ⟨fun b => (unfolded n u b).map Prod.snd⟩

def blocks (u : List (Rule n)) (k : ℕ) := (List.replicate k u).flatten

theorem letters (W : Words n) (j : ℕ) (w : List (Fin n)) :
    (expand W j w).map Prod.snd = w.flatMap (fun i => (W i).map Prod.snd) := by
  induction w generalizing j with
  | nil => rfl
  | cons i w ih =>
    rw [expand,List.map_append,List.map_map,ih,List.flatMap_cons]
    rfl

theorem append_one (u : List (Rule n)) (s : Rule n) (b : Fin n) :
    (rule (u ++ [s])).img b = (s b).flatMap (rule u).img := by
  unfold rule unfolded
  rw [List.foldl_append]
  exact letters _ 0 (s b)

theorem singleton (σ : Subst n) : rule [σ.img] = σ := by
  have eq : (rule [σ.img]).img = σ.img := by
    funext b
    rw [show [σ.img] = [] ++ [σ.img] from rfl,append_one]
    change (σ.img b).flatMap (fun i => [i]) = _
    simp
  exact congrArg Subst.mk eq

theorem compose (u v : List (Rule n)) (b : Fin n) :
    (rule (u ++ v)).img b = ((rule v).img b).flatMap (rule u).img := by
  induction v using List.reverseRecOn generalizing b with
  | nil => simp [show (rule ([] : List (Rule n))).img b = [b] from rfl]
  | append_singleton v s ih =>
    rw [← List.append_assoc,append_one,append_one,List.flatMap_assoc]
    exact congrArg (fun f => (s b).flatMap f) (funext ih)

theorem iterates (u : List (Rule n)) (k : ℕ) :
    rule (blocks u k) = ⟨(rule u).iter k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : blocks u (k+1) = u ++ blocks u k := by
      rw [blocks,List.replicate_succ,List.flatten_cons,blocks]
    rw [e]
    apply congrArg Subst.mk
    funext b
    change (rule (u ++ blocks u k)).img b = _
    rw [compose,ih]
    rfl

theorem columns (u : List (Rule n)) (p : Vec n → Bool) (b a : Fin n) :
    (history p u).1 b a = (((rule u).img b).count a : ℤ) := by
  rw [history_eq]
  induction u using List.reverseRecOn generalizing b with
  | nil =>
    change unit b a = (([b] : List (Fin n)).count a : ℤ)
    by_cases e : a = b
    · subst a; simp [unit]
    · simp [unit,e,Ne.symm e]
  | append_singleton u s ih =>
    rw [append_one, List.count_flatMap, Nat.cast_list_sum, List.map_map, compile,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [extend,cache_eq,FaceOracle.width]
    congr 1
    exact List.map_congr_left fun c _ => ih c

/-- The test uses only the CA columns. It is independent of the initial
boundary, including on a block with no surviving letters. -/
def unbounded (u : List (Rule n)) (p : Vec n → Bool) : Prop :=
  ∀ N : ℕ, ∃ k b, (N : ℤ) ≤ ∑ a, (history p (blocks u k)).1 b a

theorem total (u : List (Rule n)) (p : Vec n → Bool) (k : ℕ) (b : Fin n) :
    (∑ a, (history p (blocks u k)).1 b a) =
      (IntrinsicTiling.width (rule u) k b : ℤ) := by
  simp only [columns,iterates,IntrinsicTiling.width]
  generalize (rule u).iter k b = w
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
    simp

theorem long_iff (u : List (Rule n)) (p : Vec n → Bool) :
    Long (rule u) ↔ unbounded u p := by
  simp only [Long,unbounded,total,Int.ofNat_le]

end CA

variable {n : ℕ}

/-- The complete CA field and both directions of the tiling criterion.
The indexed rank comes from the general substitution theorem at the same
depth. No length, scale, irreducibility or determinant input is required. -/
theorem ca_equivalence (u : List (FaceOracle.Rule n)) (p : FaceOracle.Vec n → Bool) :
    (∀ k : ℕ, let v := CA.blocks u k
      FaceOracle.history p v =
        ((FaceOracle.compile n v).col,(FaceOracle.compile n v).read p) ∧
      (∀ b, (FaceOracle.unfolded n v b).map Prod.snd = (CA.rule u).iter k b) ∧
      (∀ b a, (FaceOracle.history p v).1 b a = ((CA.rule u).mat ^ k) a b) ∧
      ∀ w : List (Fin n), Function.Bijective (place (CA.rule v) w) ∧
        ((slotMatrix (CA.rule v) w).map (Int.castRingHom ℚ)).rank =
          (w.map (width (CA.rule u) k)).sum) ∧
    (hasTiling (CA.rule u) = true ↔ CA.unbounded u p) ∧
    (∀ ℓ : Fin n → ℝ, (∀ a, 0 < ℓ a) →
      (Nonempty (PhysicalTiling (CA.rule u).img ℓ) ↔ CA.unbounded u p) ∧
      (InvariantFlow (CA.rule u) ℓ ↔ CA.unbounded u p)) := by
  have test := CA.long_iff u p
  refine ⟨fun k => ⟨FaceOracle.history_eq _ _,?_,?_,?_⟩,
    (hasTiling_iff_long _).trans test,fun ℓ pos => ?_⟩
  · intro b
    exact congrArg (fun σ : Subst n => σ.img b) (CA.iterates u k)
  · intro b a
    rw [CA.columns,CA.iterates,mat_pow_apply]
  · intro w
    rw [CA.iterates]
    exact (substitution_theorem (CA.rule u)).1 k w
  · have h := all_positive_placements (CA.rule u) ℓ pos
    exact ⟨h.1.trans test,h.2.trans test⟩

/-- Every finite substitution occurs as a one-directive block. Both
readings use the original rule, including its erasures and word order. -/
theorem substitution_ca (σ : Subst n) (p : FaceOracle.Vec n → Bool) :
    (∀ k : ℕ, let v := List.replicate k σ.img
      FaceOracle.history p v =
        ((FaceOracle.compile n v).col,(FaceOracle.compile n v).read p) ∧
      (∀ b, (FaceOracle.unfolded n v b).map Prod.snd = σ.iter k b) ∧
      (∀ b a, (FaceOracle.history p v).1 b a = (σ.mat ^ k) a b) ∧
      ∀ w : List (Fin n), Function.Bijective (place (CA.rule v) w) ∧
        ((slotMatrix (CA.rule v) w).map (Int.castRingHom ℚ)).rank =
          (w.map (width σ k)).sum) ∧
    (hasTiling σ = true ↔ CA.unbounded [σ.img] p) ∧
    (∀ ℓ : Fin n → ℝ, (∀ a, 0 < ℓ a) →
      (Nonempty (PhysicalTiling σ.img ℓ) ↔ CA.unbounded [σ.img] p) ∧
      (InvariantFlow σ ℓ ↔ CA.unbounded [σ.img] p)) := by
  have e (k : ℕ) : CA.blocks [σ.img] k = List.replicate k σ.img := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold CA.blocks at *
      rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ]
      rfl
  have h := ca_equivalence [σ.img] p
  rw [CA.singleton] at h
  refine ⟨fun k => ?_,h.2⟩
  rw [← e k]
  exact h.1 k

end Ravel
