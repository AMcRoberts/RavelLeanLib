import Foundations.Substitutions.ParryFirstCoincidenceIndex
import Foundations.Substitutions.ReturnLatticeLanguage

/-!
# Canonical greedy presentations and the full return lattice

The connectivity argument uses nonsingularity, not unimodularity: a
disconnected right-neighbour hypergraph gives an integer coboundary; block
starts make that coboundary annihilate all columns of a nonsingular iterate.
Only after connectivity is established is the integral coboundary theorem
applied. In particular, full rational rank is not confused with index one.
-/

namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.Substitutions.ParryEndpoint
open Foundations.Substitutions.ReturnLatticeLanguage
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.Dynamics.CoincidenceWitness

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem parry_nonErasing (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N-1) 0) :
    NonErasing (parrySubstitution digits N wrap hn) := by
  constructor
  intro a
  have hh := zeroRun_resetWord (⟨0,hn⟩ : Fin N) (fun a => digits.getD a.val 0)
    (parrySuccessor N wrap) (parry_nonempty_constraint digits N wrap hwrap hfinite) a
  exact hh.nonempty

theorem iterate_nonempty (σ : Substitution A) (hne : NonErasing σ) (n : ℕ) (a : A) :
    substituteIterate σ n a ≠ [] := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [substituteIterate_succ]
      cases hw : substituteIterate σ n a with
      | nil => exact False.elim (ih hw)
      | cons b u =>
          simp only [substituteWord, List.flatMap_cons]
          intro h
          have hl := congrArg List.length h
          simp only [List.length_append, List.length_nil] at hl
          apply hne.image_ne_nil b
          have hzero : (σ b).length = 0 := by omega
          simpa using hzero

theorem parry_letter_mem (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (k : ℕ) (hk : k < N) :
    (⟨k,hk⟩ : Fin N) ∈ substituteIterate (parrySubstitution digits N wrap hn) k ⟨0,hn⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [substituteIterate_succ]
      apply List.mem_flatMap.mpr
      refine ⟨⟨k,by omega⟩, ih (by omega), ?_⟩
      rw [parrySubstitution_formula]
      simp [hk]

theorem parry_zero_one_factor (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hN : 2 ≤ N) (hfirst : 0 < digits.getD 0 0) :
    Factor [(⟨0,hn⟩ : Fin N), ⟨1,by omega⟩]
      (parrySubstitution digits N wrap hn ⟨0,hn⟩) := by
  rw [parrySubstitution_formula]
  simp only [Fin.val_mk, dif_pos (show 0+1<N by omega)]
  have hd : digits.getD 0 0 = (digits.getD 0 0 - 1) + 1 := by omega
  rw [hd, List.replicate_add]
  exact ⟨List.replicate (digits.getD 0 0 - 1) ⟨0,hn⟩, [], by simp [List.append_assoc]⟩

theorem parry_right_neighbours (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hN : 2 ≤ N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N-1) 0) :
    ∀ a, ∃ b, Adjacent
      (substituteIterate (parrySubstitution digits N wrap hn) N ⟨0,hn⟩) a b := by
  let σ := parrySubstitution digits N wrap hn
  let z : Fin N := ⟨0,hn⟩
  let one : Fin N := ⟨1,by omega⟩
  have hf : Factor [z,one] (σ z) := parry_zero_one_factor digits N wrap hn hN hfirst
  have hpro : Factor [z] (σ z) :=
    factor_trans (show Factor [z] [z,one] from ⟨[],[one],rfl⟩) hf
  have hne : NonErasing σ := parry_nonErasing digits N wrap hn hwrap hfinite
  intro a
  have hm := parry_letter_mem digits N wrap hn a.val a.isLt
  have hnemp := iterate_nonempty σ hne a.val one
  obtain ⟨b, hab⟩ := right_factor_of_mem_append hm hnemp
  have hexp := factor_substitute (substituteIterate σ a.val) hf
  simp only [substituteWord, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hexp
  have he := iterate_add σ 1 a.val z
  simp only [substituteIterate_succ, substituteIterate_zero, substituteWord_singleton] at he
  change Factor (substituteIterate σ a.val z ++ substituteIterate σ a.val one)
    (substituteWord (substituteIterate σ a.val) (σ z)) at hexp
  rw [← he] at hexp
  have hmono := factor_iterate_mono σ z hpro (show 1+a.val ≤ N by omega)
  exact ⟨b, adjacent_of_factor (factor_trans (factor_trans hab hexp) hmono)⟩

theorem parry_leftNonsingular (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N ∧
      digits.getD (m - 1) 0 ≠ digits.getD (N - 1) 0) :
    LeftNonsingular (parrySubstitution digits N wrap hn) := by
  intro f hf
  let z : Fin N := ⟨0, hn⟩
  have hsum : ∀ a : Fin N,
      letterSum f (parrySubstitution digits N wrap hn a) =
      (digits.getD a.val 0 : ℤ) * f z +
        letterSum f ((parrySuccessor N wrap a).toList) := by
    intro a
    simp [parrySubstitution, zeroRunSubstitution, letterSum, z,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  have hlinear : ∀ k (hk : k + 1 < N),
      f ⟨k+1,hk⟩ = -(digits.getD k 0 : ℤ) * f z := by
    intro k hk
    have he := hf (⟨k, by omega⟩ : Fin N)
    rw [hsum] at he
    simp only [parrySuccessor, Fin.val_mk, dif_pos hk, Option.toList_some,
      letterSum_cons, letterSum_nil, add_zero] at he
    linarith
  have hz : f z = 0 := by
    have he := hf (⟨N-1, by omega⟩ : Fin N)
    rw [hsum] at he
    cases hw : wrap with
    | none =>
        simp only [parrySuccessor, Fin.val_mk, dif_neg (show ¬ N-1+1 < N by omega),
          hw, Option.toList_none, letterSum_nil, add_zero] at he
        have hd : (digits.getD (N-1) 0 : ℤ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (hfinite hw))
        exact (mul_eq_zero.mp he).resolve_left hd
    | some m =>
        obtain ⟨hm0, hm, hne⟩ := hwrap m hw
        simp only [parrySuccessor, Fin.val_mk, dif_neg (show ¬ N-1+1 < N by omega),
          hw, dif_pos hm, Option.toList_some, letterSum_cons, letterSum_nil, add_zero] at he
        have hl := hlinear (m-1) (by omega)
        have hmval : (⟨m-1+1, by omega⟩ : Fin N) = ⟨m,hm⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
        rw [hmval] at hl
        rw [hl] at he
        have hd : (digits.getD (N-1) 0 : ℤ) - (digits.getD (m-1) 0 : ℤ) ≠ 0 := by
          intro h
          have heq : digits.getD (N-1) 0 = digits.getD (m-1) 0 := by exact_mod_cast (sub_eq_zero.mp h)
          exact hne heq.symm
        have he' : ((digits.getD (N-1) 0 : ℤ) - digits.getD (m-1) 0) * f z = 0 := by
          nlinarith [he]
        exact (mul_eq_zero.mp he').resolve_left hd
  intro a
  by_cases ha : a.val = 0
  · have he : a = z := Fin.ext ha
    simpa [he] using hz
  · have hl := hlinear (a.val-1) (by omega)
    have he : (⟨a.val-1+1, by omega⟩ : Fin N) = a := Fin.ext (by simp only [Fin.val_mk]; omega)
    simpa [he, hz] using hl

/-- Raw real orbit data, cut at its first zero or first repeat. Positivity
before the cut says that a zero state is not retained as a letter. No
lexicographic admissibility or dominant-contracting assumption is included. -/
structure CanonicalGreedyOrbit (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) where
  beta : ℝ
  beta_gt_one : 1 < beta
  state : ℕ → ℝ
  initial : state 0 = 1
  positive : ∀ k, k < N → 0 < state k
  proper : ∀ k, 0 < k → k < N → state k < 1
  step : ∀ k, k < N → state (k+1) = beta * state k - (digits.getD k 0 : ℝ)
  greedyDigit : ∀ k, k < N → digits.getD k 0 = ⌊beta * state k⌋₊
  distinct : ∀ i j, i < N → j < N → state i = state j → i = j
  finite : wrap = none → state N = 0
  periodic : ∀ m, wrap = some m → m < N ∧ state N = state m

namespace CanonicalGreedyOrbit

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}

theorem first_positive (O : CanonicalGreedyOrbit digits N wrap) (hN : 2 ≤ N) :
    0 < digits.getD 0 0 := by
  have hs := O.step 0 (by omega)
  have hp := O.proper 1 (by omega) (by omega)
  rw [O.initial] at hs
  have hb := O.beta_gt_one
  by_contra h
  have hz : digits.getD 0 0 = 0 := by omega
  rw [hz] at hs
  norm_num at hs
  linarith

theorem terminal_positive (O : CanonicalGreedyOrbit digits N wrap) (hn : 0 < N)
    (hw : wrap = none) : 0 < digits.getD (N-1) 0 := by
  have hs := O.step (N-1) (by omega)
  have hp := O.positive (N-1) (by omega)
  have he : N-1+1 = N := by omega
  rw [he, O.finite hw] at hs
  have hb := O.beta_gt_one
  by_contra h
  have hz : digits.getD (N-1) 0 = 0 := by omega
  rw [hz] at hs
  have hmul : 0 < O.beta * O.state (N-1) := mul_pos (by linarith) hp
  simp only [Nat.cast_zero, sub_zero] at hs
  linarith

theorem wrap_constraints (O : CanonicalGreedyOrbit digits N wrap) (hn : 0 < N)
    (m : ℕ) (hw : wrap = some m) :
    0 < m ∧ m < N ∧ digits.getD (m-1) 0 ≠ digits.getD (N-1) 0 := by
  obtain ⟨hm, he⟩ := O.periodic m hw
  have hm0 : 0 < m := by
    by_contra h
    have hmz : m = 0 := by omega
    -- The final greedy residual is also below one.
    have hs := O.step (N-1) (by omega)
    have hd := O.greedyDigit (N-1) (by omega)
    have hb : 0 ≤ O.beta * O.state (N-1) := by
      have := O.positive (N-1) (by omega)
      have := O.beta_gt_one
      positivity
    have hf := Nat.lt_floor_add_one (O.beta * O.state (N-1))
    rw [← hd] at hf
    have hN : N-1+1 = N := by omega
    rw [hN, he, hmz, O.initial] at hs
    linarith
  refine ⟨hm0, hm, ?_⟩
  intro hd
  have hs := O.step (m-1) (by omega)
  have ht := O.step (N-1) (by omega)
  have hm' : m-1+1 = m := by omega
  have hN' : N-1+1 = N := by omega
  rw [hm'] at hs
  rw [hN', he, ← hd] at ht
  have hb : O.beta ≠ 0 := by have := O.beta_gt_one; linarith
  have hstates : O.state (m-1) = O.state (N-1) := by
    apply (mul_left_cancel₀ hb)
    linarith
  have hi := O.distinct (m-1) (N-1) (by omega) (by omega) hstates
  omega

theorem cycle_positive (O : CanonicalGreedyOrbit digits N wrap)
    (m : ℕ) (hw : wrap = some m) :
    ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0 := by
  obtain ⟨hm, he⟩ := O.periodic m hw
  by_contra h
  have hz : ∀ j, m ≤ j → j < N → digits.getD j 0 = 0 := by
    intro j hj hjN
    by_contra hn
    exact h ⟨j, hj, hjN, by omega⟩
  have hinc : ∀ j, m ≤ j → j < N → O.state j < O.state (j+1) := by
    intro j hj hjN
    have hs := O.step j hjN
    rw [hz j hj hjN] at hs
    norm_num at hs
    have hp := O.positive j hjN
    have hb := O.beta_gt_one
    nlinarith
  have hmono : ∀ k, m+k ≤ N → O.state m ≤ O.state (m+k) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
        intro hk
        have hs := hinc (m+k) (by omega) (by omega)
        have ht := ih (by omega)
        have heq : m+(k+1) = m+k+1 := by omega
        rw [heq]
        linarith
  have hs := hinc (N-1) (by omega) (by omega)
  have ht := hmono (N-1-m) (by omega)
  have heq : m+(N-1-m) = N-1 := by omega
  rw [heq] at ht
  have heq' : N-1+1 = N := by omega
  rw [heq', he] at hs
  linarith

end CanonicalGreedyOrbit

theorem parry_heads_at_N (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N-1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    ∀ a, (substituteIterate (parrySubstitution digits N wrap hn) N a).head? =
      some (⟨0,hn⟩ : Fin N) := by
  let z : Fin N := ⟨0,hn⟩
  let h : Fin N → Fin N := resetHead z (fun a => digits.getD a.val 0) (parryLastMap N wrap hn)
  have hh : ∀ a, (parrySubstitution digits N wrap hn a).head? = some (h a) := by
    intro a
    have he := zeroRun_head z (fun a : Fin N => digits.getD a.val 0)
      (parrySuccessor N wrap) (parry_nonempty_constraint digits N wrap hwrap hfinite) a
    simpa [parrySubstitution, h, zeroRunHead, resetHead, parryLastMap, zeroRunLast, z] using he
  intro a
  rw [iterate_head _ h hh]
  congr 1
  have hs := parryZeroRun_spec digits N wrap hn hfinite hcycle a
  exact resetHead_after_positive z (fun a : Fin N => digits.getD a.val 0)
    (parryLastMap N wrap hn) hfirst a (parryZeroRun digits N wrap hn a)
    hs.2.2 hs.2.1 N (by omega)

/-- The uniform finite-word input to the coboundary theorem. A single word
at depth `2*N` has all right neighbours and connected hyperedges. -/
theorem parry_connected_at_twice_degree (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hN : 2 ≤ N) (hfirst : 0 < digits.getD 0 0)
    (hfinite : wrap = none → 0 < digits.getD (N-1) 0)
    (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N ∧
      digits.getD (m-1) 0 ≠ digits.getD (N-1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    (∀ a, ∃ b, Adjacent
      (substituteIterate (parrySubstitution digits N wrap hn) (N+N) ⟨0,hn⟩) a b) ∧
    (∀ a b, Relation.EqvGen (SharedLeftNeighbour
      (substituteIterate (parrySubstitution digits N wrap hn) (N+N) ⟨0,hn⟩)) a b) := by
  have hw : ∀ m, wrap = some m → m < N := fun m hm => (hwrap m hm).2.1
  have hf := parry_zero_one_factor digits N wrap hn hN hfirst
  have hpro : Factor [(⟨0,hn⟩ : Fin N)] (parrySubstitution digits N wrap hn ⟨0,hn⟩) :=
    factor_trans (show Factor [(⟨0,hn⟩ : Fin N)] [⟨0,hn⟩,⟨1,by omega⟩] from
      ⟨[],[⟨1,by omega⟩],rfl⟩) hf
  exact connected_iterate_of_nonsingular_heads _ ⟨0,hn⟩
    (parry_leftNonsingular digits N wrap hn hfinite hwrap) hpro N N
    (parry_right_neighbours digits N wrap hn hN hfirst hw hfinite)
    (parry_heads_at_N digits N wrap hn hfirst hw hfinite hcycle)

/-- First-repeat distinctness is used to derive nonsingularity, not supplied
as a separate combinatorial or admissibility assumption. -/
theorem canonicalGreedy_connected (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hN : 2 ≤ N) (O : CanonicalGreedyOrbit digits N wrap) :
    (∀ a, ∃ b, Adjacent
      (substituteIterate (parrySubstitution digits N wrap hn) (N+N) ⟨0,hn⟩) a b) ∧
    (∀ a b, Relation.EqvGen (SharedLeftNeighbour
      (substituteIterate (parrySubstitution digits N wrap hn) (N+N) ⟨0,hn⟩)) a b) := by
  exact parry_connected_at_twice_degree digits N wrap hn hN
    (O.first_positive hN) (O.terminal_positive hn)
    (O.wrap_constraints hn) O.cycle_positive

/-- The canonical greedy Parry substitution has the full integral return
lattice. Connectivity is proved first; full rank alone is never used as a
claim of index one. No dominant-contracting, irreducibility, unit, or admissibility premise. -/
theorem parry_returnLattice_eq_top (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hN : 2 ≤ N) (O : CanonicalGreedyOrbit digits N wrap) :
    returnLattice (parrySubstitution digits N wrap hn) = ⊤ := by
  obtain ⟨hr, hc⟩ := canonicalGreedy_connected digits N wrap hn hN O
  exact returnLattice_eq_top_of_connected _ ⟨0,hn⟩ (N+N) hr hc

end Foundations.Substitutions.ParryReturn
