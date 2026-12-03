import Foundations.Substitutions.Dynamics.CyclicWindowCoincidence

/-!
The induction after production: a produced meeting inflates to another
meeting, and grouping inflation into any positive number of steps preserves
the swap-seed verdict. Non-erasure is derived from primitivity in the final
theorem; no spectral or inverse-matrix assumption occurs.
-/

namespace Foundations.Substitutions.Dynamics.CoincidenceInflation

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.CoincidenceObstruction
  Foundations.Substitutions.Dynamics.ContactTheory
  Foundations.Substitutions.Dynamics.ContactUniversal
  Foundations.Substitutions.Dynamics.CyclicWindowCoincidence
  Foundations.Substitutions.Dynamics.ContactCone

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Empty images are incompatible with the given primitive substitution:
their incidence column stays zero at every later level. -/
theorem primitive_image_nonempty {σ : Substitution A} (hP : Primitive σ) (c : A) :
    σ c ≠ [] := by
  intro hc
  have hpos := (Pos_Mv_iff σ (e c)).mpr (hP.pos_e c)
  have hzero : Mv σ (e c) = 0 := by
    simpa [e, hc] using Mv_single σ c
  rw [hzero] at hpos
  obtain ⟨N, hN⟩ := hpos
  have hz : ∀ n, Mn σ n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Mn_succ, ih, Mv_zero]
  have hbad := hN N (le_refl N) c
  rw [hz] at hbad
  exact (lt_irrefl (0 : ℤ)) hbad

/-- Choose an actual occurrence in the common tile image and inflate it.
The needed nonempty image is word data, and is established above for every
letter of a primitive substitution. -/
theorem inflate_meeting (σ : Substitution A) {u v : List A} {c : A}
    (hc : σ c ≠ []) (h : ContactT u v (0, c, c)) :
    ∃ d, ContactT (substituteWord σ u) (substituteWord σ v) (0, d, d) := by
  cases himage : σ c with
  | nil => exact False.elim (hc himage)
  | cons d ds =>
    have hs : 0 < (σ c).length := by rw [himage]; simp
    have hnew := contact_subst_conv_T h 0 0 hs hs
    refine ⟨d, ?_⟩
    simpa [liftV, liftE, Mv_zero, himage] using hnew

/-- A finite meeting witness persists to every later level. The later
letter is obtained by repeatedly taking a real image occurrence. -/
theorem meeting_at_later_level (σ : Substitution A) (hne : ∀ c, σ c ≠ [])
    (u v : List A) (n : ℕ)
    (h : ∃ c, ContactT ((substituteWord σ)^[n] u) ((substituteWord σ)^[n] v) (0, c, c)) :
    ∀ m, n ≤ m → ∃ c,
      ContactT ((substituteWord σ)^[m] u) ((substituteWord σ)^[m] v) (0, c, c) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := inflate_meeting σ (hne c) hc
    refine ⟨d, ?_⟩
    simpa only [Function.iterate_succ_apply'] using hd

/-- The substitution whose letter images are the `r`-th images of `σ`. -/
def power (σ : Substitution A) (r : ℕ) : Substitution A := substituteIterate σ r

omit [Fintype A] [DecidableEq A] in
theorem iterate_nil (σ : Substitution A) : ∀ r, (substituteWord σ)^[r] [] = [] := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem power_word (σ : Substitution A) (r : ℕ) :
    ∀ w, substituteWord (power σ r) w = (substituteWord σ)^[r] w := by
  intro w
  induction w with
  | nil => exact (iterate_nil σ r).symm
  | cons a w ih =>
    rw [show substituteWord (power σ r) (a :: w) =
      power σ r a ++ substituteWord (power σ r) w by rfl, ih]
    rw [power, substituteIterate_eq_iterate]
    exact (iterate_append σ r [a] w).symm

theorem power_word_iterate (σ : Substitution A) (r k : ℕ) (w : List A) :
    (substituteWord (power σ r))^[k] w = (substituteWord σ)^[r * k] w := by
  have hf : substituteWord (power σ r) = (substituteWord σ)^[r] := by
    funext w
    exact power_word σ r w
  rw [hf, ← Function.iterate_mul]

/-- Grouping steps cannot invent a coincidence: this implication needs no
primitivity or non-erasure, and even allows `r = 0`. -/
theorem reaches_of_power (σ : Substitution A) (r : ℕ) {a b : A} (hab : a ≠ b)
    (h : ReachesCoincidence (power σ r) ([a, b], [b, a])) :
    ReachesCoincidence σ ([a, b], [b, a]) := by
  obtain ⟨k, c, hc⟩ :=
    (reaches_iff_iterated_contact (power σ r) (swap_irreducible hab)).mp h
  apply (reaches_iff_iterated_contact σ (swap_irreducible hab)).mpr
  exact ⟨r * k, c, by simpa only [power_word_iterate] using hc⟩

/-- With nonempty images, a meeting at level `n` persists to level `r*n`.
It therefore also gives a meeting under the grouped substitution at level
`n`, an explicit bound rather than a choice of an unspecified later level. -/
theorem reaches_power_of_nonempty (σ : Substitution A) (hne : ∀ c, σ c ≠ [])
    (r : ℕ) (hr : 0 < r) {a b : A} (hab : a ≠ b)
    (h : ReachesCoincidence σ ([a, b], [b, a])) :
    ReachesCoincidence (power σ r) ([a, b], [b, a]) := by
  obtain ⟨n, c, hc⟩ := (reaches_iff_iterated_contact σ (swap_irreducible hab)).mp h
  have hbound : n ≤ r * n := by
    have hmul := Nat.mul_le_mul_right n (show 1 ≤ r by omega)
    simpa using hmul
  obtain ⟨d, hd⟩ := meeting_at_later_level σ hne [a, b] [b, a] n ⟨c, hc⟩ (r * n) hbound
  apply (reaches_iff_iterated_contact (power σ r) (swap_irreducible hab)).mpr
  exact ⟨n, d, by simpa only [power_word_iterate] using hd⟩

/-- For the actual primitive substitution, all positive grouping lengths
have exactly the same swap-seed verdict. All persistence conditions are
derived from `σ`; unit/non-unit and factorization cases share this proof. -/
theorem primitive_power_reaches_iff {σ : Substitution A} (hP : Primitive σ)
    (r : ℕ) (hr : 0 < r) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence (power σ r) ([a, b], [b, a]) ↔
      ReachesCoincidence σ ([a, b], [b, a]) := by
  constructor
  · exact reaches_of_power σ r hab
  · exact reaches_power_of_nonempty σ (primitive_image_nonempty hP) r hr hab

/-- Run the induction backwards from the produced meeting. Every actual
ancestor overlaps; overlap is a consequence of termination, not an input
assumption on the path or its seed. -/
theorem overlap_of_terminating_path {σ : Substitution A} (hP : Primitive σ) :
    ∀ (ds : List (ℕ × ℕ)) (κ : Vtx A) (c : A),
      liftSeq σ κ ds = some (0, c, c) → ContactCone.ov σ κ := by
  intro ds
  induction ds with
  | nil =>
    intro κ c h
    simp only [liftSeq, Option.some.injEq] at h
    subst κ
    constructor <;> simpa using hP.pos_e c
  | cons d ds ih =>
    intro κ c h
    obtain ⟨s, t⟩ := d
    simp only [liftSeq] at h
    by_cases hst : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · rw [dif_pos hst] at h
      exact ov_of_liftE σ κ.1 κ.2.1 κ.2.2 s t hst.1 hst.2 (ih _ c h)
    · rw [dif_neg hst] at h
      contradiction

/-- Every prefix of a terminating digit path has a computed endpoint and
the substitution-derived overlap guard. Thus adding the guard loses no
path to an exact coincidence, even for singular incidence matrices. -/
theorem terminating_path_prefixes_overlap {σ : Substitution A} (hP : Primitive σ)
    (κ : Vtx A) (ds : List (ℕ × ℕ)) (c : A)
    (h : liftSeq σ κ ds = some (0, c, c)) :
    ∀ i, ∃ κi, liftSeq σ κ (ds.take i) = some κi ∧ ContactCone.ov σ κi := by
  intro i
  have hfull : liftSeq σ κ (ds.take i ++ ds.drop i) = some (0, c, c) := by
    simpa only [List.take_append_drop] using h
  rw [liftSeq_append_list] at hfull
  cases hprefix : liftSeq σ κ (ds.take i) with
  | none => simp [hprefix] at hfull
  | some κi =>
    simp only [hprefix, Option.bind_some] at hfull
    exact ⟨κi, rfl, overlap_of_terminating_path hP (ds.drop i) κi c hfull⟩

/-- Extract an address of exactly the given inflation depth by repeatedly
desubstituting the actual contact positions. No bounded search or existence
principle supplies the address. -/
theorem sequence_of_iterated_contact (σ : Substitution A) (u v : List A) :
    ∀ (k : ℕ) (κ : Vtx A),
      ContactT ((substituteWord σ)^[k] u) ((substituteWord σ)^[k] v) κ →
      ∃ κ0, ContactT u v κ0 ∧ ∃ ds : List (ℕ × ℕ),
        ds.length = k ∧ liftSeq σ κ0 ds = some κ := by
  intro k
  induction k with
  | zero => intro κ h; exact ⟨κ, h, [], rfl, rfl⟩
  | succ k ih =>
    intro κ h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    obtain ⟨κ1, hκ1, s, t, hs, ht, heq⟩ := contact_subst_T h
    obtain ⟨κ0, hκ0, ds, hlen, hds⟩ := ih κ1 hκ1
    refine ⟨κ0, hκ0, ds ++ [(s, t)], by simp [hlen], ?_⟩
    rw [liftSeq_append, hds, heq]
    simp [liftSeq, hs, ht]

/-- A meeting between prefixes of two letter images can be transported
through ANY reachable balanced cut carrying those two letters. This is the
compositional production rule: reach the cut, then use its actual prefix
producer. It makes no primitivity or spectral assumption. -/
theorem prefix_meeting_transports (σ : Substitution A) {u v : List A}
    (hirr : reducePair u v = [(u, v)]) {a b c : A} (k : ℕ)
    (hcut : CReachT σ u v (0, a, b))
    (hproducer : ContactT ((substituteWord σ)^[k] [a])
      ((substituteWord σ)^[k] [b]) (0, c, c)) :
    ReachesCoincidence σ (u, v) := by
  obtain ⟨κ0, hκ0, ds, _, hds⟩ := sequence_of_iterated_contact σ [a] [b] k (0, c, c) hproducer
  have hroot : κ0 = (0, a, b) := by
    obtain ⟨i, j, hi, hj, hκ⟩ := hκ0
    have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
    have hj0 : j = 0 := by simp only [List.length_singleton] at hj; omega
    simpa [hi0, hj0, diffE] using hκ
  rw [hroot] at hds
  have hend := creachT_of_seq ds (0, a, b) (0, c, c) hcut hds
  obtain ⟨n, hn⟩ := creachT_contact hend
  exact (reaches_iff_iterated_contact σ hirr).mpr ⟨n, c, hn⟩

#print axioms primitive_power_reaches_iff
#print axioms terminating_path_prefixes_overlap
#print axioms prefix_meeting_transports

end Foundations.Substitutions.Dynamics.CoincidenceInflation
