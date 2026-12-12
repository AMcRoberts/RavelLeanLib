import Foundations.Substitutions.ParryEndpointCoincidence
import Foundations.RauzySubstitutionCombinatorics

namespace Foundations.Substitutions.ParryEndpoint

open Foundations.WordSubstitution

variable {A : Type*} [DecidableEq A]

/-- Exact zero-run length in a finite successor graph, capped at the given
alphabet size. Under positive reachability the cap is never reached. -/
def zeroRunLength (digits : A → ℕ) (successor : A → A) (size : ℕ) (a : A) : ℕ :=
  (List.range size).findIdx (fun k => decide (0 < digits (successor^[k] a)))

theorem zeroRunLength_spec (digits : A → ℕ) (successor : A → A) (size : ℕ) (a : A)
    (hreach : ∃ k, k < size ∧ 0 < digits (successor^[k] a)) :
    zeroRunLength digits successor size a < size ∧
      0 < digits (successor^[zeroRunLength digits successor size a] a) ∧
      ∀ k, k < zeroRunLength digits successor size a → digits (successor^[k] a) = 0 := by
  have hex : ∃ k ∈ List.range size, decide (0 < digits (successor^[k] a)) = true := by
    obtain ⟨k, hk, hd⟩ := hreach
    exact ⟨k, List.mem_range.mpr hk, by simp [hd]⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hs := (List.findIdx_eq hlt).mp rfl
  simp only [List.length_range] at hlt
  refine ⟨hlt, ?_, ?_⟩
  · simpa only [zeroRunLength, List.getElem_range, decide_eq_true_eq] using hs.1
  · intro k hk
    have hz := hs.2 k hk
    simp only [List.getElem_range] at hz
    have hnot := of_decide_eq_false hz
    omega

def resetHead (c : A) (digits : A → ℕ) (successor : A → A) (a : A) : A :=
  if digits a = 0 then successor a else c

theorem resetHead_fixed (c : A) (digits : A → ℕ) (successor : A → A)
    (hc : 0 < digits c) (k : ℕ) : (resetHead c digits successor)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, resetHead, Nat.ne_of_gt hc]

theorem resetHead_until_positive (c : A) (digits : A → ℕ) (successor : A → A)
    (a : A) (k : ℕ) (hzero : ∀ t, t < k → digits (successor^[t] a) = 0) :
    (resetHead c digits successor)^[k] a = successor^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (fun t ht => hzero t (by omega))]
      simp only [resetHead, hzero k (by omega), if_true, Function.iterate_succ_apply']

theorem resetHead_after_positive (c : A) (digits : A → ℕ) (successor : A → A)
    (hc : 0 < digits c) (a : A) (r : ℕ)
    (hzero : ∀ t, t < r → digits (successor^[t] a) = 0)
    (hpositive : 0 < digits (successor^[r] a)) (k : ℕ) (hk : r + 1 ≤ k) :
    (resetHead c digits successor)^[k] a = c := by
  have hfirst : (resetHead c digits successor)^[r + 1] a = c := by
    rw [Function.iterate_succ_apply', resetHead_until_positive c digits successor a r hzero]
    simp [resetHead, Nat.ne_of_gt hpositive]
  have heq : k = (k - (r + 1)) + (r + 1) := by omega
  rw [heq, Function.iterate_add_apply, hfirst]
  exact resetHead_fixed c digits successor hc _

/-- The predecessor of a maximal zero run yields a pair separated in both
endpoint graphs at the rank immediately preceding the proposed bound. -/
theorem maximal_zero_run_separates
    (c : A) (digits : A → ℕ) (successor : A → A) (r : A → ℕ)
    (hc : 0 < digits c)
    (hzero : ∀ a t, t < r a → digits (successor^[t] a) = 0)
    (hpositive : ∀ a, 0 < digits (successor^[r a] a))
    (hnozero : ∀ a, digits a = 0 → successor a ≠ c)
    (hpred : ∀ a, a ≠ c → ∃ p, successor p = a)
    (a : A) (R : ℕ) (hmax : ∀ b, r b ≤ R) (ha : r a = R) (hR : 0 < R) :
    ∃ p, (resetHead c digits successor)^[R] a ≠
        (resetHead c digits successor)^[R] p ∧ successor^[R] a ≠ successor^[R] p := by
  have ha0 : digits a = 0 := by simpa only [Function.iterate_zero_apply] using hzero a 0 (by omega)
  have hac : a ≠ c := by intro he; subst a; omega
  obtain ⟨p, hp⟩ := hpred a hac
  have hdp : 0 < digits p := by
    by_contra h
    have hz : digits p = 0 := by omega
    have hrp := hpositive p
    cases hr : r p with
    | zero => simp [hr, hz] at hrp
    | succ t =>
        rw [hr, Function.iterate_succ_apply, hp] at hrp
        have ht : t < r a := by have := hmax p; omega
        rw [hzero a t ht] at hrp
        omega
  have hheadp : (resetHead c digits successor)^[R] p = c := by
    exact resetHead_after_positive c digits successor hc p 0 (by intro t ht; omega)
      (by simpa using hdp) R (by omega)
  have hheada : (resetHead c digits successor)^[R] a = successor^[R] a :=
    resetHead_until_positive c digits successor a R (by intro t ht; exact hzero a t (by omega))
  have hlastp : successor^[R] p = successor^[R - 1] a := by
    conv_lhs => rw [show R = (R - 1) + 1 by omega]
    rw [Function.iterate_succ_apply, hp]
  have hzlast : digits (successor^[R - 1] a) = 0 := hzero a (R - 1) (by omega)
  have hanonzero : successor^[R] a ≠ c := by
    rw [show R = (R - 1) + 1 by omega, Function.iterate_succ_apply']
    exact hnozero _ hzlast
  refine ⟨p, ?_, ?_⟩
  · rw [hheadp, hheada]
    exact hanonzero
  · rw [hlastp]
    intro heq
    have hd := hpositive a
    rw [ha, heq, hzlast] at hd
    omega

theorem successor_until_positive_nonzero
    (c : A) (digits : A → ℕ) (successor : A → A)
    (hnozero : ∀ a, digits a = 0 → successor a ≠ c)
    (a : A) (r n : ℕ) (hzero : ∀ t, t < r → digits (successor^[t] a) = 0)
    (hn : 0 < n) (hnr : n ≤ r) : successor^[n] a ≠ c := by
  rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply']
  exact hnozero _ (hzero (n - 1) (by omega))

/-- Early head merging while the words are still singleton is already
last-map merging. Otherwise both zero runs must have ended. -/
theorem resetHead_pair_criterion
    (c : A) (digits : A → ℕ) (successor : A → A) (r : A → ℕ)
    (hc : 0 < digits c)
    (hzero : ∀ a t, t < r a → digits (successor^[t] a) = 0)
    (hpositive : ∀ a, 0 < digits (successor^[r a] a))
    (hnozero : ∀ a, digits a = 0 → successor a ≠ c)
    (a b : A) (n : ℕ) (hn : 0 < n) :
    ((resetHead c digits successor)^[n] a = (resetHead c digits successor)^[n] b ∨
      successor^[n] a = successor^[n] b) ↔
      max (r a) (r b) < n ∨ successor^[n] a = successor^[n] b := by
  have hbefore : ∀ a, n ≤ r a →
      (resetHead c digits successor)^[n] a = successor^[n] a := by
    intro a ha
    exact resetHead_until_positive c digits successor a n (fun t ht => hzero a t (by omega))
  have hafter : ∀ a, r a < n → (resetHead c digits successor)^[n] a = c := by
    intro a ha
    exact resetHead_after_positive c digits successor hc a (r a)
      (hzero a) (hpositive a) n (by omega)
  constructor
  · rintro (hh | hl)
    · by_cases ha : n ≤ r a
      · by_cases hb : n ≤ r b
        · exact Or.inr ((hbefore a ha).symm.trans (hh.trans (hbefore b hb)))
        · have heq : successor^[n] a = c :=
            (hbefore a ha).symm.trans (hh.trans (hafter b (by omega)))
          exact (successor_until_positive_nonzero c digits successor hnozero a (r a) n
            (hzero a) hn ha heq).elim
      · by_cases hb : n ≤ r b
        · have heq : successor^[n] b = c :=
            (hbefore b hb).symm.trans (hh.symm.trans (hafter a (by omega)))
          exact (successor_until_positive_nonzero c digits successor hnozero b (r b) n
            (hzero b) hn hb heq).elim
        · left
          omega
    · exact Or.inr hl
  · rintro (hr | hl)
    · left
      exact (hafter a (by omega)).trans (hafter b (by omega)).symm
    · exact Or.inr hl

def parryLastMap (N : ℕ) (wrap : Option ℕ) (hn : 0 < N) : Fin N → Fin N :=
  zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap)

theorem parryLastMap_step (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (a : Fin N) (ha : a.val + 1 < N) :
    (parryLastMap N wrap hn a).val = a.val + 1 := by
  change ((parrySuccessor N wrap a).getD ⟨0, hn⟩).val = _
  simp [parrySuccessor, ha]

theorem parryLastMap_linear (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (a : Fin N) (k : ℕ) (hk : a.val + k < N) :
    ((parryLastMap N wrap hn)^[k] a).val = a.val + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hbelow : ((parryLastMap N wrap hn)^[k] a).val + 1 < N := by omega
      rw [parryLastMap_step N wrap hn _ hbelow, hprev]
      omega

theorem parryLastMap_wrap (N m : ℕ) (hn : 0 < N) (hm : m < N) (a : Fin N) :
    (parryLastMap N (some m) hn)^[N - a.val] a = ⟨m, hm⟩ := by
  have hterminal : (parryLastMap N (some m) hn)^[N - 1 - a.val] a =
      (⟨N - 1, by omega⟩ : Fin N) := by
    apply Fin.ext
    have hl := parryLastMap_linear N (some m) hn a (N - 1 - a.val) (by omega)
    simpa only using hl.trans (by omega)
  rw [show N - a.val = (N - 1 - a.val) + 1 by omega,
    Function.iterate_succ_apply', hterminal]
  simp [parryLastMap, zeroRunLast, parrySuccessor, hm,
    show ¬ N - 1 + 1 < N by omega]

/-- Every successor orbit meets a positive digit within one alphabet
traversal. The periodic premise states exactly that its wrap cycle has a
positive digit; no primitivity or Parry admissibility is required. -/
theorem parry_positive_reachable (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0)
    (a : Fin N) :
    ∃ k, k < N ∧ 0 < digits.getD (((parryLastMap N wrap hn)^[k] a).val) 0 := by
  cases hw : wrap with
  | none =>
      refine ⟨N - 1 - a.val, by omega, ?_⟩
      have hl := parryLastMap_linear N none hn a (N - 1 - a.val) (by omega)
      have he : ((parryLastMap N none hn)^[N - 1 - a.val] a).val = N - 1 := by omega
      rw [he]
      exact hfinite hw
  | some m =>
      obtain ⟨j, hmj, hj, hpos⟩ := hcycle m hw
      have hm : m < N := by omega
      by_cases haj : a.val ≤ j
      · refine ⟨j - a.val, by omega, ?_⟩
        have hl := parryLastMap_linear N (some m) hn a (j - a.val) (by omega)
        have he : ((parryLastMap N (some m) hn)^[j - a.val] a).val = j := by omega
        rw [he]
        exact hpos
      · refine ⟨(j - m) + (N - a.val), by omega, ?_⟩
        rw [Function.iterate_add_apply, parryLastMap_wrap N m hn hm]
        have hl := parryLastMap_linear N (some m) hn (⟨m, hm⟩ : Fin N) (j - m)
          (by simp only [Fin.val_mk]; omega)
        simp only [Fin.val_mk] at hl
        have he : ((parryLastMap N (some m) hn)^[j - m] ⟨m, hm⟩).val = j := by omega
        rw [he]
        exact hpos

def parryZeroRun (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (a : Fin N) : ℕ :=
  zeroRunLength (fun a => digits.getD a.val 0) (parryLastMap N wrap hn) N a

def parryLongestZeroRun (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N) : ℕ :=
  (Finset.univ : Finset (Fin N)).sup (parryZeroRun digits N wrap hn)

def parryFirstCoincidenceIndex (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) : ℕ :=
  if hn : 2 ≤ N then 1 + parryLongestZeroRun digits N wrap (by omega) else 0

@[simp] theorem parryFirstCoincidenceIndex_one (digits : List ℕ) (wrap : Option ℕ) :
    parryFirstCoincidenceIndex digits 1 wrap = 0 := by simp [parryFirstCoincidenceIndex]

theorem parryFirstCoincidenceIndex_nontrivial (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hN : 2 ≤ N) :
    parryFirstCoincidenceIndex digits N wrap =
      1 + parryLongestZeroRun digits N wrap (by omega) := by
  simp [parryFirstCoincidenceIndex, hN]

theorem parryLastMap_predecessor (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (a : Fin N) (ha : a ≠ ⟨0, hn⟩) :
    ∃ p, parryLastMap N wrap hn p = a := by
  have hav : a.val ≠ 0 := fun h => ha (Fin.ext h)
  let p : Fin N := ⟨a.val - 1, by omega⟩
  refine ⟨p, ?_⟩
  apply Fin.ext
  rw [parryLastMap_step N wrap hn p (by dsimp [p]; omega)]
  dsimp [p]
  omega

theorem parryLastMap_zero_nonzero (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (a : Fin N) (hz : digits.getD a.val 0 = 0) :
    parryLastMap N wrap hn a ≠ ⟨0, hn⟩ := by
  by_cases ha : a.val + 1 < N
  · intro heq
    have he := congrArg Fin.val heq
    rw [parryLastMap_step N wrap hn a ha] at he
    simp only [Fin.val_mk] at he
    omega
  · have hav : a.val = N - 1 := by omega
    cases hw : wrap with
    | none => have hp := hfinite hw; rw [← hav, hz] at hp; omega
    | some m =>
        have hm := hwrap m hw
        intro heq
        have he := congrArg Fin.val heq
        simp [parryLastMap, zeroRunLast, parrySuccessor, ha, hw, hm.2] at he
        omega

theorem parryZeroRun_spec (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0)
    (a : Fin N) :
    parryZeroRun digits N wrap hn a < N ∧
      0 < digits.getD (((parryLastMap N wrap hn)^[parryZeroRun digits N wrap hn a] a).val) 0 ∧
      ∀ k, k < parryZeroRun digits N wrap hn a →
        digits.getD (((parryLastMap N wrap hn)^[k] a).val) 0 = 0 :=
  zeroRunLength_spec (fun (a : Fin N) => digits.getD a.val 0)
    (parryLastMap N wrap hn) N a (parry_positive_reachable digits N wrap hn hfinite hcycle a)

/-- All pairs coincide at the computable zero-run bound. The wrap cycle
only needs a positive digit for this upper bound; wrapping to zero is allowed. -/
theorem parryFirstCoincidenceIndex_all (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    ∀ a b, Coincides
      (substituteIterate (parrySubstitution digits N wrap hn) (parryFirstCoincidenceIndex digits N wrap) a)
      (substituteIterate (parrySubstitution digits N wrap hn) (parryFirstCoincidenceIndex digits N wrap) b) := by
  intro a b
  by_cases hN : 2 ≤ N
  · have hbound : parryFirstCoincidenceIndex digits N wrap =
        parryLongestZeroRun digits N wrap hn + 1 := by
      simp [parryFirstCoincidenceIndex, hN, Nat.add_comm]
    rw [hbound]
    apply (parry_coincidence_iff digits N wrap hn hfirst hwrap hfinite a b _).mpr
    left
    have hhead : ∀ a : Fin N,
        (resetHead (⟨0, hn⟩ : Fin N) (fun a => digits.getD a.val 0) (parryLastMap N wrap hn))^[
          parryLongestZeroRun digits N wrap hn + 1] a = ⟨0, hn⟩ := by
      intro a
      have hs := parryZeroRun_spec digits N wrap hn hfinite hcycle a
      apply resetHead_after_positive (⟨0, hn⟩ : Fin N)
        (fun (a : Fin N) => digits.getD a.val 0) (parryLastMap N wrap hn)
        hfirst a (parryZeroRun digits N wrap hn a)
        hs.2.2 hs.2.1
      have hle : parryZeroRun digits N wrap hn a ≤ parryLongestZeroRun digits N wrap hn :=
        Finset.le_sup (Finset.mem_univ a)
      omega
    exact (hhead a).trans (hhead b).symm
  · have hN1 : N = 1 := by omega
    have hab : a = b := Fin.ext (by omega)
    subst b
    have hbound : parryFirstCoincidenceIndex digits N wrap = 0 := by simp [parryFirstCoincidenceIndex, hN]
    rw [hbound]
    exact ⟨a, [], [], [], [], rfl, rfl, Or.inl rfl⟩

/-- Exactness of the global bound for a nontrivial alphabet. A periodic
wrap must be nonzero: this follows from an ordinary greedy orbit starting
at 1, whose subsequent residuals are strictly below 1. -/
theorem parryFirstCoincidenceIndex_not_before (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hN : 2 ≤ N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    ∃ a b : Fin N, ¬ Coincides
      (substituteIterate (parrySubstitution digits N wrap (by omega))
        (parryFirstCoincidenceIndex digits N wrap - 1) a)
      (substituteIterate (parrySubstitution digits N wrap (by omega))
        (parryFirstCoincidenceIndex digits N wrap - 1) b) := by
  let hn : 0 < N := by omega
  let r := parryZeroRun digits N wrap hn
  let R := parryLongestZeroRun digits N wrap hn
  have hbound : parryFirstCoincidenceIndex digits N wrap - 1 = R := by
    simp [parryFirstCoincidenceIndex, hN, R]
  rw [hbound]
  by_cases hR : R = 0
  · refine ⟨⟨0, hn⟩, ⟨1, by omega⟩, ?_⟩
    rw [hR]
    intro hco
    have he : (⟨1, by omega⟩ : Fin N) = ⟨0, hn⟩ := by
      simpa only [substituteIterate_zero, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq, or_self] using
          (singleton_coincides_iff (⟨0, hn⟩ : Fin N) [⟨1, by omega⟩]).mp hco
    have hv := congrArg Fin.val he
    simp at hv
  · have hRpos : 0 < R := Nat.pos_of_ne_zero hR
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
    have hmax : ∀ b : Fin N, r b ≤ R := fun b => Finset.le_sup (Finset.mem_univ b)
    have hz : ∀ a t, t < r a →
        (fun a : Fin N => digits.getD a.val 0) ((parryLastMap N wrap hn)^[t] a) = 0 :=
      fun a => (parryZeroRun_spec digits N wrap hn hfinite hcycle a).2.2
    have hp : ∀ a, 0 < (fun a : Fin N => digits.getD a.val 0)
        ((parryLastMap N wrap hn)^[r a] a) :=
      fun a => (parryZeroRun_spec digits N wrap hn hfinite hcycle a).2.1
    obtain ⟨b, hhead, hlast⟩ := maximal_zero_run_separates
      (⟨0, hn⟩ : Fin N) (fun (a : Fin N) => digits.getD a.val 0)
      (parryLastMap N wrap hn) r hfirst hz hp
      (parryLastMap_zero_nonzero digits N wrap hn hwrap hfinite)
      (parryLastMap_predecessor N wrap hn) a R hmax ha.symm hRpos
    refine ⟨a, b, ?_⟩
    intro hco
    rcases (parry_coincidence_iff digits N wrap hn hfirst
      (fun m hm => (hwrap m hm).2) hfinite a b R).mp hco with hh | hl
    · exact hhead hh
    · exact hlast hl

/-- The exact bound directly supplies the library's strong-coincidence
certificate. No searched-for witness or separate coincidence hypothesis is
required by this bridge. -/
theorem parry_strongCoincidence (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
      (parrySubstitution digits N wrap hn) := by
  intro a b
  obtain ⟨c, p, q, s, t, hu, hv, hbal⟩ :=
    parryFirstCoincidenceIndex_all digits N wrap hn hfirst hwrap hfinite hcycle a b
  exact ⟨parryFirstCoincidenceIndex digits N wrap, c, p, q, s, t, hu, hv, hbal⟩

theorem parryFirstCoincidenceIndex_test (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0)
    (a b : Fin N) :
    coincidenceTest
      (substituteIterate (parrySubstitution digits N wrap hn) (parryFirstCoincidenceIndex digits N wrap) a)
      (substituteIterate (parrySubstitution digits N wrap hn) (parryFirstCoincidenceIndex digits N wrap) b) = true :=
  (coincidenceTest_iff _ _).mpr
    (parryFirstCoincidenceIndex_all digits N wrap hn hfirst hwrap hfinite hcycle a b)

/-- Exact pair criterion at every positive rank. This gives the census's
minimum formula, interpreting a nonexistent last merge as infinity. -/
theorem parry_pair_coincidence_iff (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0)
    (a b : Fin N) (n : ℕ) (hnpos : 0 < n) :
    Coincides (substituteIterate (parrySubstitution digits N wrap hn) n a)
      (substituteIterate (parrySubstitution digits N wrap hn) n b) ↔
      1 + max (parryZeroRun digits N wrap hn a) (parryZeroRun digits N wrap hn b) ≤ n ∨
        (parryLastMap N wrap hn)^[n] a = (parryLastMap N wrap hn)^[n] b := by
  rw [parry_coincidence_iff digits N wrap hn hfirst (fun m hm => (hwrap m hm).2) hfinite]
  have he := resetHead_pair_criterion (⟨0, hn⟩ : Fin N)
    (fun (a : Fin N) => digits.getD a.val 0) (parryLastMap N wrap hn)
    (parryZeroRun digits N wrap hn) hfirst
    (fun a => (parryZeroRun_spec digits N wrap hn hfinite hcycle a).2.2)
    (fun a => (parryZeroRun_spec digits N wrap hn hfinite hcycle a).2.1)
    (parryLastMap_zero_nonzero digits N wrap hn hwrap hfinite) a b n hnpos
  have hineq : max (parryZeroRun digits N wrap hn a) (parryZeroRun digits N wrap hn b) < n ↔
      1 + max (parryZeroRun digits N wrap hn a) (parryZeroRun digits N wrap hn b) ≤ n := by omega
  have hhead : resetHead (⟨0, hn⟩ : Fin N) (fun (a : Fin N) => digits.getD a.val 0)
      (parryLastMap N wrap hn) =
      zeroRunHead (⟨0, hn⟩ : Fin N) (fun (a : Fin N) => digits.getD a.val 0)
        (parrySuccessor N wrap) := rfl
  rw [hhead] at he
  simpa only [hineq, parryLastMap] using he

/-- The explicit first-pair formula whenever the last-map merge rank exists. -/
theorem parry_pair_first_rank (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0)
    (a b : Fin N) (hab : a ≠ b) (t : ℕ) (ht : FirstMerge (parryLastMap N wrap hn) a b t) :
    FirstCoincidence (parrySubstitution digits N wrap hn) a b
      (min (1 + max (parryZeroRun digits N wrap hn a) (parryZeroRun digits N wrap hn b)) t) := by
  let D := 1 + max (parryZeroRun digits N wrap hn a) (parryZeroRun digits N wrap hn b)
  have htpos : 0 < t := by
    by_contra h
    have he : t = 0 := by omega
    have heq := ht.1
    simp only [he, Function.iterate_zero_apply] at heq
    exact hab heq
  have hD : 0 < D := by dsimp [D]; omega
  have hmin : 0 < min D t := by omega
  have he := parry_pair_coincidence_iff digits N wrap hn hfirst hwrap hfinite hcycle a b
  refine ⟨(he (min D t) hmin).mpr ?_, ?_⟩
  · by_cases hDt : D ≤ t
    · left
      change D ≤ min D t
      omega
    · right
      simpa only [Nat.min_eq_right (by omega : t ≤ D)] using ht.1
  · intro k hk hco
    by_cases hk0 : k = 0
    · subst k
      have heq : b = a := by simpa using (singleton_coincides_iff a [b]).mp hco
      exact hab heq.symm
    · rcases (he k (Nat.pos_of_ne_zero hk0)).mp hco with hthreshold | hlast
      · change D ≤ k at hthreshold
        omega
      · exact ht.2 k (lt_of_lt_of_le hk (Nat.min_le_right _ _)) hlast

theorem parry_coincidence_mono (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (a b : Fin N) (i j : ℕ) (hij : i ≤ j)
    (hco : Coincides (substituteIterate (parrySubstitution digits N wrap hn) i a)
      (substituteIterate (parrySubstitution digits N wrap hn) i b)) :
    Coincides (substituteIterate (parrySubstitution digits N wrap hn) j a)
      (substituteIterate (parrySubstitution digits N wrap hn) j b) := by
  have he := parry_coincidence_iff digits N wrap hn hfirst hwrap hfinite a b
  apply (he j).mpr
  have hsplit : j = (j - i) + i := by omega
  rcases (he i).mp hco with hh | hl
  · left
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hh]
  · right
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hl]

/-- The proposed rank is the first rank where all pairs coincide, not just
an upper bound. Every earlier rank is excluded. -/
theorem parryFirstCoincidenceIndex_exact (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hN : 2 ≤ N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → 0 < m ∧ m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    let hn : 0 < N := by omega
    let σ := parrySubstitution digits N wrap hn
    let K := parryFirstCoincidenceIndex digits N wrap
    (∀ a b, Coincides (substituteIterate σ K a) (substituteIterate σ K b)) ∧
      ∀ k, k < K → ¬ (∀ a b, Coincides (substituteIterate σ k a) (substituteIterate σ k b)) := by
  dsimp only
  refine ⟨parryFirstCoincidenceIndex_all digits N wrap (by omega) hfirst
    (fun m hm => (hwrap m hm).2) hfinite hcycle, ?_⟩
  intro k hk hall
  obtain ⟨a, b, hbad⟩ :=
    parryFirstCoincidenceIndex_not_before digits N wrap hN hfirst hwrap hfinite hcycle
  apply hbad
  exact parry_coincidence_mono digits N wrap (by omega) hfirst
    (fun m hm => (hwrap m hm).2) hfinite a b k
    (parryFirstCoincidenceIndex digits N wrap - 1) (by omega) (hall a b)

/-- The finite scan shape consumed by constructor coincidence certificates. -/
def parryBoundedCoincidence (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (bound : ℕ) : Bool :=
  (List.finRange N).all fun a => (List.finRange N).all fun b =>
    (List.range (bound + 1)).any fun k => coincidenceTest
      (substituteIterate (parrySubstitution digits N wrap hn) k a)
      (substituteIterate (parrySubstitution digits N wrap hn) k b)

theorem parryFirstCoincidenceIndex_certified (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (hcycle : ∀ m, wrap = some m → ∃ j, m ≤ j ∧ j < N ∧ 0 < digits.getD j 0) :
    parryBoundedCoincidence digits N wrap hn (parryFirstCoincidenceIndex digits N wrap) = true := by
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  apply List.any_eq_true.mpr
  exact ⟨parryFirstCoincidenceIndex digits N wrap, List.mem_range.mpr (by omega),
    parryFirstCoincidenceIndex_test digits N wrap hn hfirst hwrap hfinite hcycle a b⟩

/-- Nonzero wrap is necessary for the exact zero-run formula: a zero wrap
can make the head reset one step earlier. This presentation is quasi-greedy,
not an ordinary greedy orbit of 1. -/
theorem parry_wrap_zero_counterexample :
    parryFirstCoincidenceIndex [1, 0] 2 (some 0) = 2 ∧
      ∀ a b : Fin 2, Coincides
        (substituteIterate (parrySubstitution [1, 0] 2 (some 0) (by decide)) 1 a)
        (substituteIterate (parrySubstitution [1, 0] 2 (some 0) (by decide)) 1 b) := by
  refine ⟨by decide, ?_⟩
  have hh : ∀ a : Fin 2, (parrySubstitution [1, 0] 2 (some 0) (by decide) a).head? =
      some (⟨0, by decide⟩ : Fin 2) := by
    intro a
    fin_cases a <;> rfl
  intro a b
  apply coincides_of_common_head (c := (⟨0, by decide⟩ : Fin 2))
  · simpa [substituteIterate, substituteWord] using hh a
  · simpa [substituteIterate, substituteWord] using hh b

-- #eval (parryFirstCoincidenceIndex [2] 1 none,
--   parryFirstCoincidenceIndex [1, 1] 2 none,
--   parryFirstCoincidenceIndex [1, 0, 0, 0, 1] 5 none,
--   parryFirstCoincidenceIndex [7, 6] 2 (some 1))
-- 
end Foundations.Substitutions.ParryEndpoint
