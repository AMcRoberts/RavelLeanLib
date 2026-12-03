import Foundations.Substitutions.Dynamics.ContactExpandingBound

/-! Bounds for a length-two generalized coordinate chain. Both coordinate
equations are finite identities in the substitution's actual word counts.
No diagonalizability or nonsingularity is required. -/

namespace Foundations.Substitutions.Dynamics.ContactJordanBound

open Foundations Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ContactTheory
open Foundations.Substitutions.Dynamics.ContactUniversal
open Foundations.Substitutions.Dynamics.ContactExpandingBound
open Foundations.Substitutions.Dynamics.ContactFinite (Lmax)

variable {A : Type*} [Fintype A] [DecidableEq A]

local notation "R(" σ "," f ")" => ((Lmax σ : ℝ) * ∑ a, ‖f a‖)

def LeftJordan (σ : Substitution A) (f g : A → ℂ) (γ : ℂ) : Prop :=
  ∀ b, ∑ a, f a * ((σ b).count a : ℂ) = γ * f b + g b

theorem coord_Mv_jordan (σ : Substitution A) (f g : A → ℂ) (γ : ℂ)
    (hf : LeftJordan σ f g γ) (E : A → ℤ) :
    coord f (Mv σ E) = γ * coord f E + coord g E := by
  unfold LeftJordan at hf
  unfold coord Mv
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ b, ∑ a, f a * (((σ b).count a : ℂ) * (E b : ℂ)) =
        ∑ b, (∑ a, f a * ((σ b).count a : ℂ)) * (E b : ℂ) := by
          simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ b, (γ * f b + g b) * (E b : ℂ) := by simp_rw [hf]
    _ = _ := by simp only [add_mul, Finset.sum_add_distrib, mul_assoc]

theorem coord_lift_jordan (σ : Substitution A) (f g : A → ℂ) (γ : ℂ)
    (hf : LeftJordan σ f g γ) (κ : Vtx A) (s t : ℕ)
    (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length) :
    coord f (liftV σ κ s t hs ht).1 =
      γ * coord f κ.1 + coord g κ.1 + coord f (edgeVec σ κ s t) := by
  rw [liftV_fst, coord_add, coord_Mv_jordan σ f g γ hf]

/-- The lower coordinate's bound is proved from the same terminating path.
The additional denominator accounts for the generalized eigenvector. -/
theorem expanding_jordan_bound (σ : Substitution A) (f g : A → ℂ) (γ : ℂ)
    (hf : LeftJordan σ f g γ) (hg : LeftEigen σ g γ) (hγ : 1 < ‖γ‖) :
    ∀ (ds : List (ℕ × ℕ)) (κ : Vtx A) (c : A),
      liftSeq σ κ ds = some (0, c, c) →
      ‖coord f κ.1‖ ≤ (R(σ,f) + R(σ,g) / (‖γ‖ - 1)) / (‖γ‖ - 1) := by
  have hden : 0 < ‖γ‖ - 1 := by linarith
  have hfnon := radius_nonneg σ f
  have hgnon := radius_nonneg σ g
  have hnon : 0 ≤ (R(σ,f) + R(σ,g) / (‖γ‖ - 1)) / (‖γ‖ - 1) := by positivity
  intro ds
  induction ds with
  | nil =>
    intro κ c h
    simp only [liftSeq, Option.some.injEq] at h
    subst κ
    simpa using hnon
  | cons d ds ih =>
    intro κ c h
    obtain ⟨s, t⟩ := d
    have hlow := expanding_bound σ g γ hg hγ ((s, t) :: ds) κ c h
    simp only [liftSeq] at h
    by_cases hst : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · rw [dif_pos hst] at h
      let κ' := liftV σ κ s t hst.1 hst.2
      have hchild := ih κ' c h
      have heq : γ * coord f κ.1 =
          coord f κ'.1 - coord g κ.1 - coord f (edgeVec σ κ s t) := by
        rw [show κ' = liftV σ κ s t hst.1 hst.2 from rfl, coord_lift_jordan σ f g γ hf]
        ring
      have hn := (norm_sub_le (coord f κ'.1 - coord g κ.1)
        (coord f (edgeVec σ κ s t))).trans
        (add_le_add (norm_sub_le (coord f κ'.1) (coord g κ.1)) (le_refl _))
      rw [← heq, norm_mul] at hn
      have hb := hn.trans (add_le_add
        (add_le_add hchild hlow) (coord_digit_le σ f κ s t))
      apply le_of_mul_le_mul_left (a := ‖γ‖) ?_ (by linarith)
      calc
        ‖γ‖ * ‖coord f κ.1‖ ≤
            (R(σ,f) + R(σ,g) / (‖γ‖ - 1)) / (‖γ‖ - 1) +
              R(σ,g) / (‖γ‖ - 1) + R(σ,f) := hb
        _ = ‖γ‖ * ((R(σ,f) + R(σ,g) / (‖γ‖ - 1)) / (‖γ‖ - 1)) := by
          field_simp [ne_of_gt hden]
          ring
    · rw [dif_neg hst] at h
      contradiction

/-- On the unit circle the same coupled recurrence gives a linear lower
coordinate bound and a quadratic upper coordinate bound at finite depth.
It does not assert a depth-independent finite region. -/
theorem unit_jordan_depth_bound (σ : Substitution A) (f g : A → ℂ) (γ : ℂ)
    (hf : LeftJordan σ f g γ) (hg : LeftEigen σ g γ) (hγ : ‖γ‖ = 1)
    (κ0 : Vtx A) :
    ∀ (ds : List (ℕ × ℕ)) (κ : Vtx A), liftSeq σ κ0 ds = some κ →
      ‖coord g κ.1‖ ≤ ‖coord g κ0.1‖ + (ds.length : ℝ) * R(σ,g) ∧
      ‖coord f κ.1‖ ≤ ‖coord f κ0.1‖ +
        (ds.length : ℝ) * (R(σ,f) + ‖coord g κ0.1‖) +
        ((ds.length : ℝ) * ((ds.length : ℝ) - 1) / 2) * R(σ,g) := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil =>
    intro κ h
    simp only [liftSeq, Option.some.injEq] at h
    subst κ
    simp
  | append_singleton ds d ih =>
    intro κ h
    rw [liftSeq_append] at h
    cases hp : liftSeq σ κ0 ds with
    | none => simp [hp] at h
    | some κ1 =>
      simp only [hp, Option.bind_some] at h
      obtain ⟨hlow, hupp⟩ := ih κ1 hp
      obtain ⟨s, t⟩ := d
      simp only [liftSeq] at h
      by_cases hst : s < (σ κ1.2.1).length ∧ t < (σ κ1.2.2).length
      · rw [dif_pos hst] at h
        simp only [Option.some.injEq] at h
        subst κ
        have hlg : ‖coord g (liftV σ κ1 s t hst.1 hst.2).1‖ ≤
            ‖coord g κ1.1‖ + R(σ,g) := by
          rw [coord_lift σ g γ hg]
          exact (norm_add_le _ _).trans (by
            rw [norm_mul, hγ, one_mul]
            exact add_le_add (le_refl _) (coord_digit_le σ g κ1 s t))
        have huf : ‖coord f (liftV σ κ1 s t hst.1 hst.2).1‖ ≤
            ‖coord f κ1.1‖ + ‖coord g κ1.1‖ + R(σ,f) := by
          rw [coord_lift_jordan σ f g γ hf]
          exact (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (by rw [norm_mul, hγ, one_mul]))
            (coord_digit_le σ f κ1 s t))
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        constructor
        · nlinarith only [hlg, hlow]
        · nlinarith only [huf, hupp, hlow]
      · rw [dif_neg hst] at h
        contradiction

#print axioms expanding_jordan_bound
#print axioms unit_jordan_depth_bound

end Foundations.Substitutions.Dynamics.ContactJordanBound
