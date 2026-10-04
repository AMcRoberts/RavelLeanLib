import Foundations.WordSubstitution

namespace Foundations.Substitutions.ParryEndpoint

open Foundations.WordSubstitution

variable {A : Type*} [DecidableEq A]

/-- The word-level coincidence predicate used by the substitution library. -/
def Coincides (u v : List A) : Prop :=
  ∃ c p q s t, u = p ++ [c] ++ s ∧ v = q ++ [c] ++ t ∧
    (parikh p = parikh q ∨ parikh s = parikh t)

/-- The exact finite test used by the Parry census. -/
def coincidenceTest [Fintype A] (u v : List A) : Bool :=
  (List.range u.length).any fun i =>
    (List.range v.length).any fun j =>
      match u[i]?, v[j]? with
      | some x, some y => x == y &&
          (decide (parikh (u.take i) = parikh (v.take j)) ||
            decide (parikh (u.drop (i + 1)) = parikh (v.drop (j + 1))))
      | _, _ => false

private theorem occurrence_decomposition (w : List A) (i : ℕ) (hi : i < w.length) :
    w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by
  calc
    w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop _ _).symm
    _ = (w.take i ++ [w[i]]) ++ w.drop (i + 1) := by
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem hi]
    _ = _ := by simp only [List.append_assoc]

theorem coincidenceTest_iff [Fintype A] (u v : List A) :
    coincidenceTest u v = true ↔ Coincides u v := by
  constructor
  · intro h
    unfold coincidenceTest at h
    rw [List.any_eq_true] at h
    obtain ⟨i, hi, h⟩ := h
    rw [List.any_eq_true] at h
    obtain ⟨j, hj, h⟩ := h
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at h
    obtain ⟨heq, hbal⟩ := h
    refine ⟨u[i], u.take i, v.take j, u.drop (i + 1), v.drop (j + 1),
      occurrence_decomposition u i hi', ?_, hbal⟩
    rw [heq]
    exact occurrence_decomposition v j hj'
  · rintro ⟨c, p, q, s, t, rfl, rfl, hbal⟩
    unfold coincidenceTest
    rw [List.any_eq_true]
    refine ⟨p.length, List.mem_range.mpr (by simp), ?_⟩
    rw [List.any_eq_true]
    refine ⟨q.length, List.mem_range.mpr (by simp), ?_⟩
    have hdp : p.drop (p.length + 1) = [] := by
      apply List.drop_eq_nil_of_le
      omega
    have hdq : q.drop (q.length + 1) = [] := by
      apply List.drop_eq_nil_of_le
      omega
    simpa [List.getElem?_append, List.take_append, List.drop_append,
      List.append_assoc, hdp, hdq] using hbal

theorem Coincides.symm {u v : List A} (h : Coincides u v) : Coincides v u := by
  obtain ⟨c, p, q, s, t, hu, hv, hbal⟩ := h
  exact ⟨c, q, p, t, s, hv, hu, hbal.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

theorem parikh_eq_nil_iff (w : List A) : parikh w = parikh [] ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a tail =>
        have ha := congrFun h a
        simp [parikh] at ha
  · rintro rfl
    rfl

/-- Coincidence against a singleton forces a literal endpoint occurrence. -/
theorem singleton_coincides_iff (a : A) (v : List A) :
    Coincides [a] v ↔ v.head? = some a ∨ v.getLast? = some a := by
  constructor
  · rintro ⟨c, p, q, s, t, hu, hv, hbal⟩
    have hlen := congrArg List.length hu
    simp only [List.length_singleton, List.length_append] at hlen
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    subst s
    simp only [List.nil_append, List.append_nil, List.singleton_inj] at hu
    subst c
    rcases hbal with h | h
    · have hq : q = [] := (parikh_eq_nil_iff q).mp h.symm
      subst q
      left
      simp [hv]
    · have ht : t = [] := (parikh_eq_nil_iff t).mp h.symm
      subst t
      right
      simp [hv]
  · intro h
    rcases h with h | h
    · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
      exact ⟨a, [], [], [], t, by simp, by simp, Or.inl rfl⟩
    · obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp h
      exact ⟨a, [], q, [], [], by simp, by simp, Or.inr rfl⟩

/-- Every word is either a singleton or begins at the common reset letter. -/
def ResetWord (c : A) (w : List A) : Prop :=
  (∃ a, w = [a]) ∨ w.head? = some c

theorem ResetWord.nonempty {c : A} {w : List A} (h : ResetWord c w) : w ≠ [] := by
  rcases h with ⟨a, rfl⟩ | h
  · simp
  · intro hw
    simp [hw] at h

theorem resetWord_substitute (σ : Substitution A) (c : A)
    (hreset : (σ c).head? = some c) (himages : ∀ a, ResetWord c (σ a))
    {w : List A} (hw : ResetWord c w) : ResetWord c (substituteWord σ w) := by
  rcases hw with ⟨a, rfl⟩ | hw
  · simpa [substituteWord] using himages a
  · obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hw
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hreset
    right
    simp [substituteWord, hrest]

theorem resetWord_iterate (σ : Substitution A) (c : A)
    (hreset : (σ c).head? = some c) (himages : ∀ a, ResetWord c (σ a))
    (n : ℕ) (a : A) : ResetWord c (substituteIterate σ n a) := by
  induction n with
  | zero => exact Or.inl ⟨a, rfl⟩
  | succ n ih => exact resetWord_substitute σ c hreset himages ih

theorem coincides_of_common_head {u v : List A} {c : A}
    (hu : u.head? = some c) (hv : v.head? = some c) : Coincides u v := by
  obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.mp hu
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hv
  exact ⟨c, [], [], s, t, by simp, by simp, Or.inl rfl⟩

theorem coincides_of_common_last {u v : List A} {c : A}
    (hu : u.getLast? = some c) (hv : v.getLast? = some c) : Coincides u v := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hu
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hv
  exact ⟨c, p, q, [], [], by simp, by simp, Or.inr rfl⟩

/-- Under the reset-word invariant, every coincidence has an endpoint
witness at the same rank. Interior witnesses cannot occur earlier. -/
theorem resetWord_coincides_iff {c : A} {u v : List A}
    (hu : ResetWord c u) (hv : ResetWord c v) :
    Coincides u v ↔ u.head? = v.head? ∨ u.getLast? = v.getLast? := by
  constructor
  · intro h
    rcases hu with ⟨a, rfl⟩ | hu
    · simpa [eq_comm] using (singleton_coincides_iff a v).mp h
    · rcases hv with ⟨a, rfl⟩ | hv
      · have hs := (singleton_coincides_iff a u).mp h.symm
        simpa [eq_comm] using hs
      · exact Or.inl (hu.trans hv.symm)
  · intro h
    have hne := hu.nonempty
    rcases h with h | h
    · cases ha : u.head? with
      | none => exact (hne (List.head?_eq_none_iff.mp ha)).elim
      | some a => exact coincides_of_common_head ha (h.symm.trans ha)
    · cases ha : u.getLast? with
      | none => exact (hne (List.getLast?_eq_none_iff.mp ha)).elim
      | some a => exact coincides_of_common_last ha (h.symm.trans ha)

/-- Pointwise endpoint law for every rank, stronger than equality of the
first ranks: only reset-head and singleton-image constraints are needed. -/
theorem iterate_coincides_iff_endpoints (σ : Substitution A) (c : A)
    (hreset : (σ c).head? = some c) (himages : ∀ a, ResetWord c (σ a))
    (a b : A) (n : ℕ) :
    Coincides (substituteIterate σ n a) (substituteIterate σ n b) ↔
      (substituteIterate σ n a).head? = (substituteIterate σ n b).head? ∨
      (substituteIterate σ n a).getLast? = (substituteIterate σ n b).getLast? :=
  resetWord_coincides_iff (resetWord_iterate σ c hreset himages n a)
    (resetWord_iterate σ c hreset himages n b)

theorem substituteWord_head (σ : Substitution A) (h : A → A)
    (hhead : ∀ a, (σ a).head? = some (h a))
    {w : List A} {a : A} (hw : w.head? = some a) :
    (substituteWord σ w).head? = some (h a) := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hw
  obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp (hhead a)
  simp [substituteWord, hr]

theorem substituteWord_last (σ : Substitution A) (l : A → A)
    (hlast : ∀ a, (σ a).getLast? = some (l a))
    {w : List A} {a : A} (hw : w.getLast? = some a) :
    (substituteWord σ w).getLast? = some (l a) := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hw
  simp [substituteWord, List.flatMap_append, hlast a]

theorem iterate_head (σ : Substitution A) (h : A → A)
    (hhead : ∀ a, (σ a).head? = some (h a)) (n : ℕ) (a : A) :
    (substituteIterate σ n a).head? = some (h^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [substituteIterate_succ, Function.iterate_succ_apply'] using
        substituteWord_head σ h hhead ih

theorem iterate_last (σ : Substitution A) (l : A → A)
    (hlast : ∀ a, (σ a).getLast? = some (l a)) (n : ℕ) (a : A) :
    (substituteIterate σ n a).getLast? = some (l^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [substituteIterate_succ, Function.iterate_succ_apply'] using
        substituteWord_last σ l hlast ih

/-- The endpoint orbit law holds at every rank, including rank zero. -/
theorem coincidence_iff_endpoint_orbits (σ : Substitution A) (c : A)
    (hreset : (σ c).head? = some c) (himages : ∀ a, ResetWord c (σ a))
    (h l : A → A) (hhead : ∀ a, (σ a).head? = some (h a))
    (hlast : ∀ a, (σ a).getLast? = some (l a)) (a b : A) (n : ℕ) :
    Coincides (substituteIterate σ n a) (substituteIterate σ n b) ↔
      h^[n] a = h^[n] b ∨ l^[n] a = l^[n] b := by
  rw [iterate_coincides_iff_endpoints σ c hreset himages,
    iterate_head σ h hhead, iterate_head σ h hhead,
    iterate_last σ l hlast, iterate_last σ l hlast]
  simp only [Option.some.injEq]

def FirstCoincidence (σ : Substitution A) (a b : A) (n : ℕ) : Prop :=
  Coincides (substituteIterate σ n a) (substituteIterate σ n b) ∧
    ∀ k, k < n → ¬ Coincides (substituteIterate σ k a) (substituteIterate σ k b)

def FirstMerge (f : A → A) (a b : A) (n : ℕ) : Prop :=
  f^[n] a = f^[n] b ∧ ∀ k, k < n → f^[k] a ≠ f^[k] b

/-- Search-free characterization of the exact first rank, including the
case where one of the endpoint maps never merges. -/
theorem firstCoincidence_iff (σ : Substitution A) (c : A)
    (hreset : (σ c).head? = some c) (himages : ∀ a, ResetWord c (σ a))
    (h l : A → A) (hhead : ∀ a, (σ a).head? = some (h a))
    (hlast : ∀ a, (σ a).getLast? = some (l a)) (a b : A) (n : ℕ) :
    FirstCoincidence σ a b n ↔
      (h^[n] a = h^[n] b ∨ l^[n] a = l^[n] b) ∧
        ∀ k, k < n → h^[k] a ≠ h^[k] b ∧ l^[k] a ≠ l^[k] b := by
  simp only [FirstCoincidence,
    coincidence_iff_endpoint_orbits σ c hreset himages h l hhead hlast, not_or]

/-- When both endpoint merge ranks exist, their minimum is exactly the
first coincidence rank. The pointwise orbit law also covers the case where
one endpoint map never merges. -/
theorem firstCoincidence_min (σ : Substitution A) (c : A)
    (hreset : (σ c).head? = some c) (himages : ∀ a, ResetWord c (σ a))
    (h l : A → A) (hhead : ∀ a, (σ a).head? = some (h a))
    (hlast : ∀ a, (σ a).getLast? = some (l a))
    (a b : A) (m n : ℕ) (hm : FirstMerge h a b m) (hn : FirstMerge l a b n) :
    FirstCoincidence σ a b (min m n) := by
  have he := coincidence_iff_endpoint_orbits σ c hreset himages h l hhead hlast a b
  constructor
  · apply (he _).mpr
    rcases le_total m n with hmn | hnm
    · rw [Nat.min_eq_left hmn]
      exact Or.inl hm.1
    · rw [Nat.min_eq_right hnm]
      exact Or.inr hn.1
  · intro k hk hco
    rcases (he k).mp hco with hh | hl
    · exact hm.2 k (lt_of_lt_of_le hk (Nat.min_le_left _ _)) hh
    · exact hn.2 k (lt_of_lt_of_le hk (Nat.min_le_right _ _)) hl

theorem firstCoincidence_rank_zero_singleton (σ : Substitution (Fin 1))
    (a b : Fin 1) : FirstCoincidence σ a b 0 := by
  have hab : a = b := Fin.ext (by omega)
  subst b
  refine ⟨?_, ?_⟩
  · exact ⟨a, [], [], [], [], rfl, rfl, Or.inl rfl⟩
  · intro k hk
    omega

/-- Parry's image shape, with an optional successor to encompass both finite
and eventually periodic digit expansions. -/
def zeroRunSubstitution (c : A) (digits : A → ℕ) (successor : A → Option A) :
    Substitution A := fun a => List.replicate (digits a) c ++ (successor a).toList

def zeroRunHead (c : A) (digits : A → ℕ) (successor : A → Option A) (a : A) : A :=
  if digits a = 0 then (successor a).getD c else c

def zeroRunLast (c : A) (successor : A → Option A) (a : A) : A :=
  (successor a).getD c

theorem zeroRun_resetWord (c : A) (digits : A → ℕ) (successor : A → Option A)
    (hnonempty : ∀ a, digits a = 0 → successor a ≠ none) (a : A) :
    ResetWord c (zeroRunSubstitution c digits successor a) := by
  by_cases hz : digits a = 0
  · cases hs : successor a with
    | none => exact (hnonempty a hz hs).elim
    | some b => exact Or.inl ⟨b, by simp [zeroRunSubstitution, hz, hs]⟩
  · right
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    simp [zeroRunSubstitution, hk, List.replicate_succ]

theorem zeroRun_head (c : A) (digits : A → ℕ) (successor : A → Option A)
    (hnonempty : ∀ a, digits a = 0 → successor a ≠ none) (a : A) :
    (zeroRunSubstitution c digits successor a).head? =
      some (zeroRunHead c digits successor a) := by
  by_cases hz : digits a = 0
  · cases hs : successor a with
    | none => exact (hnonempty a hz hs).elim
    | some b => simp [zeroRunSubstitution, zeroRunHead, hz, hs]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    simp [zeroRunSubstitution, zeroRunHead, hz, hk, List.replicate_succ]

theorem zeroRun_last (c : A) (digits : A → ℕ) (successor : A → Option A)
    (hnonempty : ∀ a, digits a = 0 → successor a ≠ none) (a : A) :
    (zeroRunSubstitution c digits successor a).getLast? =
      some (zeroRunLast c successor a) := by
  cases hs : successor a with
  | some b => simp [zeroRunSubstitution, zeroRunLast, hs]
  | none =>
      have hz : digits a ≠ 0 := fun h => hnonempty a h hs
      simp [zeroRunSubstitution, zeroRunLast, hs, List.getLast?_replicate, hz]

/-- The Parry endpoint-orbit law uses only a positive first digit and
non-erasing images. It does not require primitivity or Parry admissibility. -/
theorem zeroRun_coincidence_iff (c : A) (digits : A → ℕ) (successor : A → Option A)
    (hfirst : 0 < digits c) (hnonempty : ∀ a, digits a = 0 → successor a ≠ none)
    (a b : A) (n : ℕ) :
    Coincides (substituteIterate (zeroRunSubstitution c digits successor) n a)
      (substituteIterate (zeroRunSubstitution c digits successor) n b) ↔
      (zeroRunHead c digits successor)^[n] a = (zeroRunHead c digits successor)^[n] b ∨
      (zeroRunLast c successor)^[n] a = (zeroRunLast c successor)^[n] b := by
  apply coincidence_iff_endpoint_orbits
    (zeroRunSubstitution c digits successor) c
  · simpa [zeroRunHead, Nat.ne_of_gt hfirst] using zeroRun_head c digits successor hnonempty c
  · exact zeroRun_resetWord c digits successor hnonempty
  · exact zeroRun_head c digits successor hnonempty
  · exact zeroRun_last c digits successor hnonempty

def parrySuccessor (N : ℕ) (wrap : Option ℕ) (a : Fin N) : Option (Fin N) :=
  if hs : a.val + 1 < N then some ⟨a.val + 1, hs⟩
  else match wrap with
    | some m => if hm : m < N then some ⟨m, hm⟩ else none
    | none => none

/-- Permanent Parry substitution, with exactly the census's word formula. -/
def parrySubstitution (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N) :
    Substitution (Fin N) :=
  zeroRunSubstitution ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap)

/-- Exact agreement with `dtParrySubstitution`'s displayed census recipe. -/
theorem parrySubstitution_formula (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (a : Fin N) :
    parrySubstitution digits N wrap hn a =
      List.replicate (digits.getD a.val 0) (⟨0, hn⟩ : Fin N) ++
        (if hs : a.val + 1 < N then [(⟨a.val + 1, hs⟩ : Fin N)]
         else match wrap with
           | some m => if hm : m < N then [(⟨m, hm⟩ : Fin N)] else []
           | none => []) := by
  unfold parrySubstitution zeroRunSubstitution parrySuccessor
  by_cases hs : a.val + 1 < N
  · simp [hs]
  · cases wrap with
    | none => simp [hs]
    | some m => by_cases hm : m < N <;> simp [hs, hm]

theorem parry_nonempty_constraint (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (a : Fin N) (hz : digits.getD a.val 0 = 0) :
    parrySuccessor N wrap a ≠ none := by
  unfold parrySuccessor
  split
  · simp
  · rename_i hs
    have ha : a.val = N - 1 := by omega
    cases hw : wrap with
    | none => have hp := hfinite hw; rw [← ha, hz] at hp; omega
    | some m => simp [hwrap m hw]

/-- Exact endpoint-orbit criterion for the census's finite or periodic Parry
substitution. The only digit constraint is the positive first digit; the
other premises express a valid wrap and non-erasing finite terminal image. -/
theorem parry_coincidence_iff (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (a b : Fin N) (n : ℕ) :
    Coincides (substituteIterate (parrySubstitution digits N wrap hn) n a)
      (substituteIterate (parrySubstitution digits N wrap hn) n b) ↔
      (zeroRunHead ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap))^[n] a =
        (zeroRunHead ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap))^[n] b ∨
      (zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap))^[n] a =
        (zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap))^[n] b :=
  zeroRun_coincidence_iff (⟨0, hn⟩ : Fin N) (fun (a : Fin N) => digits.getD a.val 0)
    (parrySuccessor N wrap) hfirst (parry_nonempty_constraint digits N wrap hwrap hfinite) a b n

/-- Boolean-test version of the pointwise theorem. -/
theorem parry_test_iff (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (a b : Fin N) (n : ℕ) :
    coincidenceTest (substituteIterate (parrySubstitution digits N wrap hn) n a)
        (substituteIterate (parrySubstitution digits N wrap hn) n b) = true ↔
      (zeroRunHead ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap))^[n] a =
        (zeroRunHead ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap))^[n] b ∨
      (zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap))^[n] a =
        (zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap))^[n] b :=
  (coincidenceTest_iff _ _).trans
    (parry_coincidence_iff digits N wrap hn hfirst hwrap hfinite a b n)

/-- Full first-rank law, without requiring both endpoint merge times to
exist. The first coincidence is precisely the first rank where either
endpoint orbit merges. -/
theorem parry_first_rank_iff (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0)
    (a b : Fin N) (n : ℕ) :
    let h := zeroRunHead ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap)
    let l := zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap)
    FirstCoincidence (parrySubstitution digits N wrap hn) a b n ↔
      (h^[n] a = h^[n] b ∨ l^[n] a = l^[n] b) ∧
        ∀ k, k < n → h^[k] a ≠ h^[k] b ∧ l^[k] a ≠ l^[k] b := by
  dsimp only
  simp only [FirstCoincidence,
    parry_coincidence_iff digits N wrap hn hfirst hwrap hfinite, not_or]

/-- The global index problem reduces exactly to the two finite endpoint
maps. Computing its zero-run formula is a separate functional-graph fact. -/
theorem parry_uniform_coincidence_iff (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hfirst : 0 < digits.getD 0 0)
    (hwrap : ∀ m, wrap = some m → m < N)
    (hfinite : wrap = none → 0 < digits.getD (N - 1) 0) (n : ℕ) :
    let h := zeroRunHead ⟨0, hn⟩ (fun a => digits.getD a.val 0) (parrySuccessor N wrap)
    let l := zeroRunLast ⟨0, hn⟩ (parrySuccessor N wrap)
    (∀ a b, Coincides (substituteIterate (parrySubstitution digits N wrap hn) n a)
      (substituteIterate (parrySubstitution digits N wrap hn) n b)) ↔
      ∀ a b, h^[n] a = h^[n] b ∨ l^[n] a = l^[n] b := by
  dsimp only
  simp only [parry_coincidence_iff digits N wrap hn hfirst hwrap hfinite]

end Foundations.Substitutions.ParryEndpoint
