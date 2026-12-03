import Foundations.Substitutions.Dynamics.CoincidenceInflation
import Foundations.Substitutions.Dynamics.ContactFinite

/-!
A path ending at zero has bounded expanding coordinates. The translation
bound is computed from the substitution's words. At a characteristic root,
the coordinate functional is the explicit adjugate row, whose eigen equation
is proved from the incidence matrix. Real and complex roots use one proof.
-/

namespace Foundations.Substitutions.Dynamics.ContactExpandingBound

open Foundations Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ContactTheory
open Foundations.Substitutions.Dynamics.ContactUniversal
open Foundations.Substitutions.Dynamics.ContactFinite (Lmax edgeVec_abs_le)

variable {A : Type*} [Fintype A] [DecidableEq A]

local notation "R(" σ "," f ")" => ((Lmax σ : ℝ) * ∑ a, ‖f a‖)

def coord (f : A → ℂ) (E : A → ℤ) : ℂ := ∑ a, f a * (E a : ℂ)

@[simp] theorem coord_zero (f : A → ℂ) : coord f 0 = 0 := by simp [coord]

theorem coord_add (f : A → ℂ) (E F : A → ℤ) :
    coord f (E + F) = coord f E + coord f F := by
  simp [coord, mul_add, Finset.sum_add_distrib]

/-- A finite incidence-column identity, checked from the substitution. -/
def LeftEigen (σ : Substitution A) (f : A → ℂ) (γ : ℂ) : Prop :=
  ∀ b, ∑ a, f a * ((σ b).count a : ℂ) = γ * f b

theorem coord_Mv (σ : Substitution A) (f : A → ℂ) (γ : ℂ)
    (hf : LeftEigen σ f γ) (E : A → ℤ) : coord f (Mv σ E) = γ * coord f E := by
  unfold LeftEigen at hf
  unfold coord Mv
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ b, ∑ a, f a * (((σ b).count a : ℂ) * (E b : ℂ)) =
        ∑ b, (∑ a, f a * ((σ b).count a : ℂ)) * (E b : ℂ) := by
          simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ b, γ * (f b * (E b : ℂ)) := by
      simp_rw [hf]
      simp only [mul_assoc]

theorem radius_nonneg (σ : Substitution A) (f : A → ℂ) : 0 ≤ R(σ,f) := by
  positivity

/-- The digit bound contains no supplied constant or boundedness premise. -/
theorem coord_digit_le (σ : Substitution A) (f : A → ℂ) (κ : Vtx A) (s t : ℕ) :
    ‖coord f (edgeVec σ κ s t)‖ ≤ R(σ,f) := by
  calc
    ‖coord f (edgeVec σ κ s t)‖ ≤
        ∑ a, ‖f a * (edgeVec σ κ s t a : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖f a‖ * (Lmax σ : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := edgeVec_abs_le σ κ s t a
      have hr : |(edgeVec σ κ s t a : ℝ)| ≤ (Lmax σ : ℝ) := by exact_mod_cast h
      simpa using hr
    _ = R(σ,f) := by rw [← Finset.sum_mul]; exact mul_comm _ _

theorem coord_lift (σ : Substitution A) (f : A → ℂ) (γ : ℂ)
    (hf : LeftEigen σ f γ) (κ : Vtx A) (s t : ℕ)
    (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length) :
    coord f (liftV σ κ s t hs ht).1 =
      γ * coord f κ.1 + coord f (edgeVec σ κ s t) := by
  rw [liftV_fst, coord_add, coord_Mv σ f γ hf]

/-- Backwards induction from the exact terminal vector zero. No inverse of
the incidence matrix and no guard hypothesis is needed. -/
theorem expanding_bound (σ : Substitution A) (f : A → ℂ) (γ : ℂ)
    (hf : LeftEigen σ f γ) (hγ : 1 < ‖γ‖) :
    ∀ (ds : List (ℕ × ℕ)) (κ : Vtx A) (c : A),
      liftSeq σ κ ds = some (0, c, c) →
      ‖coord f κ.1‖ ≤ R(σ,f) / (‖γ‖ - 1) := by
  have hden : 0 < ‖γ‖ - 1 := by linarith
  have hrad := radius_nonneg σ f
  intro ds
  induction ds with
  | nil =>
    intro κ c h
    simp only [liftSeq, Option.some.injEq] at h
    subst κ
    simpa using div_nonneg hrad hden.le
  | cons d ds ih =>
    intro κ c h
    obtain ⟨s, t⟩ := d
    simp only [liftSeq] at h
    by_cases hst : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · rw [dif_pos hst] at h
      let κ' := liftV σ κ s t hst.1 hst.2
      have hchild := ih κ' c h
      have heq : γ * coord f κ.1 = coord f κ'.1 - coord f (edgeVec σ κ s t) := by
        rw [show κ' = liftV σ κ s t hst.1 hst.2 from rfl, coord_lift σ f γ hf]
        ring
      have hnorm := norm_sub_le (coord f κ'.1) (coord f (edgeVec σ κ s t))
      rw [← heq, norm_mul] at hnorm
      have hstep : ‖γ‖ * ‖coord f κ.1‖ ≤ R(σ,f) / (‖γ‖ - 1) + R(σ,f) :=
        hnorm.trans (add_le_add hchild (coord_digit_le σ f κ s t))
      apply le_of_mul_le_mul_left (a := ‖γ‖) ?_ (by linarith)
      calc
        ‖γ‖ * ‖coord f κ.1‖ ≤ R(σ,f) / (‖γ‖ - 1) + R(σ,f) := hstep
        _ = ‖γ‖ * (R(σ,f) / (‖γ‖ - 1)) := by field_simp [ne_of_gt hden]; ring
    · rw [dif_neg hst] at h
      contradiction

/-- The complementary forward induction. Zero eigenvalues are included;
the constant is derived from the starting vector and the image words. -/
theorem contracting_bound (σ : Substitution A) (f : A → ℂ) (γ : ℂ)
    (hf : LeftEigen σ f γ) (hγ : ‖γ‖ < 1) (κ0 : Vtx A) :
    ∀ (ds : List (ℕ × ℕ)) (κ : Vtx A), liftSeq σ κ0 ds = some κ →
      ‖coord f κ.1‖ ≤ ‖coord f κ0.1‖ + R(σ,f) / (1 - ‖γ‖) := by
  have hden : 0 < 1 - ‖γ‖ := by linarith
  have hrad := radius_nonneg σ f
  have hfrac : 0 ≤ R(σ,f) / (1 - ‖γ‖) := div_nonneg hrad hden.le
  intro ds
  induction ds using List.reverseRecOn with
  | nil =>
    intro κ h
    simp only [liftSeq, Option.some.injEq] at h
    subst κ
    linarith
  | append_singleton ds d ih =>
    intro κ h
    rw [liftSeq_append] at h
    cases hprefix : liftSeq σ κ0 ds with
    | none => simp [hprefix] at h
    | some κ1 =>
      simp only [hprefix, Option.bind_some] at h
      obtain ⟨s, t⟩ := d
      simp only [liftSeq] at h
      by_cases hst : s < (σ κ1.2.1).length ∧ t < (σ κ1.2.2).length
      · rw [dif_pos hst] at h
        simp only [Option.some.injEq] at h
        subst κ
        rw [coord_lift σ f γ hf]
        calc
          ‖γ * coord f κ1.1 + coord f (edgeVec σ κ1 s t)‖ ≤
              ‖γ‖ * ‖coord f κ1.1‖ + R(σ,f) := by
                exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exact coord_digit_le σ f κ1 s t)
          _ ≤ ‖γ‖ * (‖coord f κ0.1‖ + R(σ,f) / (1 - ‖γ‖)) + R(σ,f) := by
                gcongr
                exact ih κ1 hprefix
          _ ≤ ‖coord f κ0.1‖ + R(σ,f) / (1 - ‖γ‖) := by
                have hid : ‖γ‖ * (R(σ,f) / (1 - ‖γ‖)) + R(σ,f) =
                    R(σ,f) / (1 - ‖γ‖) := by field_simp [ne_of_gt hden]; ring
                have hmul : ‖γ‖ * ‖coord f κ0.1‖ ≤ ‖coord f κ0.1‖ := by
                  nlinarith [norm_nonneg (coord f κ0.1)]
                nlinarith
      · rw [dif_neg hst] at h
        contradiction

/-- The expanding bound holds at every intermediate vertex of a successful
path, not just at its start. The suffix supplies the terminal condition. -/
theorem expanding_prefix_bound (σ : Substitution A) (f : A → ℂ) (γ : ℂ)
    (hf : LeftEigen σ f γ) (hγ : 1 < ‖γ‖) (κ0 : Vtx A)
    (ds : List (ℕ × ℕ)) (c : A) (h : liftSeq σ κ0 ds = some (0, c, c))
    (i : ℕ) (κ : Vtx A) (hi : liftSeq σ κ0 (ds.take i) = some κ) :
    ‖coord f κ.1‖ ≤ R(σ,f) / (‖γ‖ - 1) := by
  have hfull : liftSeq σ κ0 (ds.take i ++ ds.drop i) = some (0, c, c) := by
    simpa only [List.take_append_drop] using h
  rw [liftSeq_append_list, hi, Option.bind_some] at hfull
  exact expanding_bound σ f γ hf hγ (ds.drop i) κ c hfull

/-- Incidence over the complex numbers, still defined by exact word counts. -/
def incidence (σ : Substitution A) : Matrix A A ℂ := fun a b => ((σ b).count a : ℂ)

/-- A checked nonzero incidence coordinate also certifies its multiplier
as a root. The adjugate identity avoids division or an invertibility premise. -/
theorem leftEigen_charpoly_root (σ : Substitution A) (f : A → ℂ) (γ : ℂ)
    (hf : LeftEigen σ f γ) (r : A) (hr : f r ≠ 0) :
    (incidence σ).charpoly.eval γ = 0 := by
  let B := Matrix.scalar A γ - incidence σ
  have hz : Matrix.vecMul f B = 0 := by
    funext b
    change (∑ a, f a * (Matrix.scalar A γ - incidence σ) a b) = 0
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_sub,
      Finset.sum_sub_distrib]
    have he := hf b
    change (∑ a, f a * incidence σ a b) = γ * f b at he
    simp [he, mul_comm]
  have h := congrArg (fun v => Matrix.vecMul v (Matrix.adjugate B)) hz
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
    Matrix.vecMul_one] at h
  have hrzero : B.det * f r = 0 := by
    simpa using congrFun h r
  have hd : B.det = 0 := (mul_eq_zero.mp hrzero).resolve_right hr
  rw [Matrix.eval_charpoly]
  exact hd

def adjugateRow (σ : Substitution A) (γ : ℂ) (r : A) : A → ℂ :=
  fun a => (Matrix.adjugate (Matrix.scalar A γ - incidence σ)) r a

/-- Derive the eigen equation from the characteristic equation of this
substitution. No eigenvector is assumed in the conjugate bound below. -/
theorem adjugateRow_leftEigen (σ : Substitution A) (γ : ℂ)
    (hroot : (incidence σ).charpoly.eval γ = 0) (r : A) :
    LeftEigen σ (adjugateRow σ γ r) γ := by
  have hdet : (Matrix.scalar A γ - incidence σ).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  intro b
  have h := congrFun (congrFun (Matrix.adjugate_mul (Matrix.scalar A γ - incidence σ)) r) b
  rw [hdet] at h
  simp only [Matrix.mul_apply, zero_smul, Matrix.zero_apply] at h
  have hsum : ∑ a, adjugateRow σ γ r a * (Matrix.scalar A γ - incidence σ) a b =
      γ * adjugateRow σ γ r b - ∑ a, adjugateRow σ γ r a * incidence σ a b := by
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    simp [mul_comm]
  change (∑ a, adjugateRow σ γ r a * incidence σ a b) = γ * adjugateRow σ γ r b
  have hz : γ * adjugateRow σ γ r b - ∑ a, adjugateRow σ γ r a * incidence σ a b = 0 :=
    hsum.symm.trans h
  exact (sub_eq_zero.mp hz).symm

/-- The expanding-coordinate bound derived from the substitution's own
characteristic equation, for real roots and complex pairs alike. -/
theorem conjugate_bound (σ : Substitution A) (γ : ℂ)
    (hroot : (incidence σ).charpoly.eval γ = 0) (hγ : 1 < ‖γ‖)
    (r : A) (ds : List (ℕ × ℕ)) (κ : Vtx A) (c : A)
    (h : liftSeq σ κ ds = some (0, c, c)) :
    ‖coord (adjugateRow σ γ r) κ.1‖ ≤ R(σ,adjugateRow σ γ r) / (‖γ‖ - 1) :=
  expanding_bound σ (adjugateRow σ γ r) γ (adjugateRow_leftEigen σ γ hroot r) hγ ds κ c h

/-- A contracting conjugate's bound is likewise derived from the incidence
polynomial and the actual starting vector. -/
theorem contracting_conjugate_bound (σ : Substitution A) (γ : ℂ)
    (hroot : (incidence σ).charpoly.eval γ = 0) (hγ : ‖γ‖ < 1)
    (r : A) (κ0 κ : Vtx A) (ds : List (ℕ × ℕ)) (h : liftSeq σ κ0 ds = some κ) :
    ‖coord (adjugateRow σ γ r) κ.1‖ ≤ ‖coord (adjugateRow σ γ r) κ0.1‖ +
      R(σ,adjugateRow σ γ r) / (1 - ‖γ‖) :=
  contracting_bound σ (adjugateRow σ γ r) γ (adjugateRow_leftEigen σ γ hroot r)
    hγ κ0 ds κ h

/-- Sound pruning at every intermediate state. Both the eigen equation and
the uniform digit bound are supplied by the substitution itself. -/
theorem conjugate_prefix_bound (σ : Substitution A) (γ : ℂ)
    (hroot : (incidence σ).charpoly.eval γ = 0) (hγ : 1 < ‖γ‖)
    (r : A) (κ0 : Vtx A) (ds : List (ℕ × ℕ)) (c : A)
    (h : liftSeq σ κ0 ds = some (0, c, c))
    (i : ℕ) (κ : Vtx A) (hi : liftSeq σ κ0 (ds.take i) = some κ) :
    ‖coord (adjugateRow σ γ r) κ.1‖ ≤ R(σ,adjugateRow σ γ r) / (‖γ‖ - 1) :=
  expanding_prefix_bound σ (adjugateRow σ γ r) γ
    (adjugateRow_leftEigen σ γ hroot r) hγ κ0 ds c h i κ hi

/-- A vector outside the derived expanding bound cannot be an ancestor
of any exact stall. This is a closed mathematical exclusion, independent
of the duration or outcome of a search. -/
theorem no_termination_outside_bound (σ : Substitution A) (γ : ℂ)
    (hroot : (incidence σ).charpoly.eval γ = 0) (hγ : 1 < ‖γ‖) (r : A) (κ : Vtx A)
    (hout : R(σ,adjugateRow σ γ r) / (‖γ‖ - 1) < ‖coord (adjugateRow σ γ r) κ.1‖) :
    ¬ ∃ (ds : List (ℕ × ℕ)) (c : A), liftSeq σ κ ds = some (0, c, c) := by
  rintro ⟨ds, c, hc⟩
  exact (not_lt_of_ge (conjugate_bound σ γ hroot hγ r ds κ c hc)) hout

#print axioms conjugate_bound
#print axioms contracting_bound
#print axioms expanding_prefix_bound
#print axioms no_termination_outside_bound

end Foundations.Substitutions.Dynamics.ContactExpandingBound
