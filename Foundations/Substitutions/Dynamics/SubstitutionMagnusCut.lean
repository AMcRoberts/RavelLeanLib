import Foundations.Substitutions.Dynamics.SubstitutionMagnus

/-! The first two ordered coefficients and their behavior under cutting.
Coincidence tests degree one; higher coefficients retain history and must
not silently be required to vanish at a coincidence.
-/

namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ContactTheory
open Foundations.Substitutions.Dynamics.ContactUniversal
open Foundations.Substitutions.Dynamics.CyclicWindowCoincidence

variable {A : Type*} [DecidableEq A]

theorem terms_count_nil (w : List A) : (terms w).count [] = 0 :=
  List.count_eq_zero.mpr (fun h => mem_terms_nonempty h rfl)

theorem terms_count_singleton (w : List A) (b : A) : (terms w).count [b] = w.count b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [terms, List.count_append, count_map_cons, terms_count_nil, ih]
    by_cases h : a = b
    · simp [h, Nat.add_comm]
    · simp [h, Ne.symm h, Nat.add_comm]

/-- Count ordered occurrences of a two-letter pattern, with arbitrary gaps. -/
def orderedPair : List A → A → A → ℤ
  | [], _, _ => 0
  | a :: w, b, c => orderedPair w b c + if a = b then (w.count c : ℤ) else 0

theorem terms_count_pair (w : List A) (b c : A) :
    ((terms w).count [b, c] : ℤ) = orderedPair w b c := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [terms, List.count_append, count_map_cons, terms_count_singleton,
      Nat.cast_add, ih, orderedPair]
    have hz : ([[a]] : List (List A)).count [b, c] = 0 := by simp
    rw [hz]
    by_cases h : a = b <;> simp [h]

/-- Cutting creates an exact cross term between the two sides. -/
theorem orderedPair_append (u v : List A) (b c : A) :
    orderedPair (u ++ v) b c = orderedPair u b c + orderedPair v b c +
      (u.count b : ℤ) * (v.count c : ℤ) := by
  induction u with
  | nil => simp [orderedPair]
  | cons a u ih =>
    simp only [List.cons_append, orderedPair, ih, List.count_append, Nat.cast_add,
      List.count_cons]
    by_cases h : a = b <;> simp [h, Nat.cast_add] <;> ring

/-- The cross terms cancel at balanced cuts. This is the exact connection
between the second coefficient and balanced-pair reduction. -/
theorem orderedPair_balanced_concat (u₁ v₁ u₂ v₂ : List A)
    (h₁ : pv u₁ = pv v₁) (h₂ : pv u₂ = pv v₂) (b c : A) :
    orderedPair (u₁ ++ u₂) b c - orderedPair (v₁ ++ v₂) b c =
      (orderedPair u₁ b c - orderedPair v₁ b c) +
        (orderedPair u₂ b c - orderedPair v₂ b c) := by
  have hb := congrFun h₁ b
  have hc := congrFun h₂ c
  simp only [pv] at hb hc
  rw [orderedPair_append, orderedPair_append, hb, hc]
  ring

/-- The degree-one coefficients recover the complete integer displacement,
without dropping any letter coordinate. -/
theorem degree_one_cut_iff (u v : List A) (i j : ℕ) :
    (∀ a, ((terms (u.take i)).count [a] : ℤ) = ((terms (v.take j)).count [a] : ℤ)) ↔
      diffE u v i j = 0 := by
  simp only [terms_count_singleton]
  constructor
  · intro h
    funext a
    exact sub_eq_zero.mpr (h a)
  · intro h a
    have ha := congrFun h a
    exact sub_eq_zero.mp ha

variable [Fintype A]

/-- The ordered hierarchy at a child cut is obtained from an ACTUAL
parent position and an ACTUAL occurrence in that letter's image. This
connects the polynomial action to the occurrence-address system. -/
theorem signature_prefix_refinement (σ : Substitution A) (w : List A)
    (i s : ℕ) (hi : i < w.length) (hs : s < (σ (w[i]'hi)).length) :
    ∃ k : ℕ, ∃ hk : k < (substituteWord σ w).length,
      (substituteWord σ w)[k]'hk = (σ (w[i]'hi))[s]'hs ∧
      signature ((substituteWord σ w).take k) =
        action σ (signature (w.take i)) * signature ((σ (w[i]'hi)).take s) := by
  obtain ⟨k, hk, hp, hl⟩ := subst_take_conv σ w i s hi hs
  refine ⟨k, hk, hl, ?_⟩
  rw [hp, signature_append, action_signature]

/-- The first coupling is the image's ordered pair count. The quadratic
part transports old ordered pairs by two incidence columns. -/
theorem orderedPair_substitute (σ : Substitution A) (w : List A) (b c : A) :
    orderedPair (substituteWord σ w) b c =
      (∑ a, (w.count a : ℤ) * orderedPair (σ a) b c) +
      ∑ a, ∑ d, orderedPair w a d * ((σ a).count b : ℤ) * ((σ d).count c : ℤ) := by
  induction w with
  | nil => simp [orderedPair]
  | cons a w ih =>
    rw [show substituteWord σ (a :: w) = σ a ++ substituteWord σ w from rfl,
      orderedPair_append, ih]
    have hc : ((substituteWord σ w).count c : ℤ) =
        ∑ d, ((σ d).count c : ℤ) * (w.count d : ℤ) := by
      exact_mod_cast parikh_substituteWord_fintypeSum σ w c
    rw [hc]
    have hl : (∑ r, ((a :: w).count r : ℤ) * orderedPair (σ r) b c) =
        (∑ r, (w.count r : ℤ) * orderedPair (σ r) b c) + orderedPair (σ a) b c := by
      simp [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, add_comm]
    have hq : (∑ r, ∑ d, orderedPair (a :: w) r d *
          ((σ r).count b : ℤ) * ((σ d).count c : ℤ)) =
        (∑ r, ∑ d, orderedPair w r d * ((σ r).count b : ℤ) * ((σ d).count c : ℤ)) +
        ∑ d, (w.count d : ℤ) * ((σ a).count b : ℤ) * ((σ d).count c : ℤ) := by
      simp only [orderedPair, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      simp
    rw [hl, hq]
    rw [Finset.mul_sum]
    have he : (∑ d, ((σ a).count b : ℤ) * (((σ d).count c : ℤ) * (w.count d : ℤ))) =
        ∑ d, (w.count d : ℤ) * ((σ a).count b : ℤ) * ((σ d).count c : ℤ) := by
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [he]
    ring

/-- The hierarchy's exact production target is two adjacent degree-one
balanced cuts. No condition on the higher history coefficients is added. -/
theorem meeting_iff_adjacent_degree_one (u v : List A) (m : ℕ)
    (hu : m < u.length) (hv : m < v.length) :
    (diffE u v m m = 0 ∧ u[m]'hu = v[m]'hv) ↔
      (∀ a, ((terms (u.take m)).count [a] : ℤ) = ((terms (v.take m)).count [a] : ℤ)) ∧
      (∀ a, ((terms (u.take (m + 1))).count [a] : ℤ) =
        ((terms (v.take (m + 1))).count [a] : ℤ)) := by
  rw [degree_one_cut_iff, degree_one_cut_iff]
  exact (adjacent_zero_iff u v m hu hv).symm

/-- Higher history can be nonzero at an actual meeting: this is a general
word identity, not a proposed stronger coincidence condition. -/
theorem higher_defect_at_meeting (a b c : A) (hab : a ≠ b) :
    ContactT [a, b, c] [b, a, c] (0, c, c) ∧
      orderedPair [a, b] a b - orderedPair [b, a] a b = 1 := by
  constructor
  · have hp : pv [a, b] = pv [b, a] := by
      funext x
      simp only [pv, List.count_cons, List.count_nil]
      omega
    refine ⟨2, 2, by simp, by simp, ?_⟩
    change (0, c, c) = (pv [a, b] - pv [b, a], c, c)
    rw [hp, sub_self]
  · simp [orderedPair, List.count_cons, hab, Ne.symm hab]

#print axioms orderedPair_balanced_concat
#print axioms orderedPair_substitute
#print axioms meeting_iff_adjacent_degree_one
#print axioms higher_defect_at_meeting

end Foundations.Substitutions.Dynamics.SubstitutionMagnus
