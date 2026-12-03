import Foundations.Substitutions.Dynamics.NativeSurvivalGeneratingFunction

/-! The count-character lift of indexed survival on a phase-consistent
class. The character is pulled back by incidence at each occurrence,
including when incidence has no inverse. -/

namespace Foundations.Substitutions.Dynamics.SurvivalMass

open Finset

variable {V E G : Type*} [Fintype V] [Fintype E] [AddCommGroup G]

abbrev Character (G : Type*) [AddCommGroup G] := Multiplicative G →* ℂ

private theorem character_nonzero (χ : Character G) (x : G) :
    χ (Multiplicative.ofAdd x) ≠ 0 := by
  intro hz
  have h := χ.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd x)⁻¹
  rw [mul_inv_cancel, map_one, hz, zero_mul] at h
  exact one_ne_zero h

/-- Forward mass transport. Distinct occurrences use distinct summands. -/
noncomputable def forwardMass (target : V → E → V) (weight : V → E → ℝ)
    (f : V → ℂ) (v : V) : ℂ := by
  classical
  exact ∑ s, ∑ e, if target s e = v then (weight s e : ℂ) * f s else 0

/-- The literal emitted prefix charge multiplies the pulled-back
character on the incoming mass. -/
noncomputable def forwardCharacter (target : V → E → V) (weight : V → E → ℝ)
    (A : G →+ G) (digit : V → E → G) (f : V → Character G → ℂ)
    (v : V) (χ : Character G) : ℂ := by
  classical
  exact ∑ s, ∑ e, if target s e = v then
    (weight s e : ℂ) * χ (Multiplicative.ofAdd (digit s e)) *
      f s (χ.comp A.toMultiplicative) else 0

def countCharacterLift (D : V → G) (f : V → ℂ) (s : V) (χ : Character G) : ℂ :=
  χ (Multiplicative.ofAdd (D s)) * f s

/-- A coherent original count assignment intertwines neutral mass with
the natural character transfer. No inverse of the incidence is used,
and zero-weight edges can have arbitrary geometric targets. -/
theorem forwardCharacter_countLift (target : V → E → V) (weight : V → E → ℝ)
    (A : G →+ G) (digit : V → E → G) (D : V → G)
    (coherent : ∀ s e, weight s e ≠ 0 → D (target s e) = A (D s) + digit s e)
    (f : V → ℂ) :
    forwardCharacter target weight A digit (countCharacterLift D f) =
      countCharacterLift D (forwardMass target weight f) := by
  classical
  funext v χ
  simp only [forwardCharacter, forwardMass, countCharacterLift, Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro e _
  by_cases hits : target s e = v
  · simp only [hits, if_true, MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative,
      Function.comp_apply]
    by_cases absent : weight s e = 0
    · simp [absent]
    · have equation := coherent s e absent
      rw [hits] at equation
      rw [equation, show Multiplicative.ofAdd (A (D s) + digit s e) =
        Multiplicative.ofAdd (A (D s)) * Multiplicative.ofAdd (digit s e) from rfl,
        map_mul]
      have castBack : Multiplicative.toAdd (Multiplicative.ofAdd (D s)) = D s := rfl
      rw [castBack]
      ring
  · simp [hits]

theorem forwardCharacter_iterate_countLift (target : V → E → V) (weight : V → E → ℝ)
    (A : G →+ G) (digit : V → E → G) (D : V → G)
    (coherent : ∀ s e, weight s e ≠ 0 → D (target s e) = A (D s) + digit s e)
    (f : V → ℂ) (r : ℕ) :
    (forwardCharacter target weight A digit)^[r] (countCharacterLift D f) =
      countCharacterLift D ((forwardMass target weight)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      forwardCharacter_countLift target weight A digit D coherent]

theorem forwardMass_conserves (target : V → E → V) (weight : V → E → ℝ)
    (full : ∀ s, ∑ e, weight s e = 1) (f : V → ℂ) :
    ∑ v, forwardMass target weight f v = ∑ v, f v := by
  classical
  unfold forwardMass
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  simp only [eq_comm, sum_ite_eq', mem_univ, if_true]
  rw [← sum_mul, ← Complex.ofReal_sum, full, Complex.ofReal_one, one_mul]

/-- The recovered signal at every character conserves the original
mass for every number of steps. A count-character lift of a coherent
conserving class therefore still has the original pole. -/
theorem coherent_character_survival_is_constant (target : V → E → V) (weight : V → E → ℝ)
    (A : G →+ G) (digit : V → E → G) (D : V → G)
    (coherent : ∀ s e, weight s e ≠ 0 → D (target s e) = A (D s) + digit s e)
    (full : ∀ s, ∑ e, weight s e = 1)
    (f : V → ℂ) (χ : Character G) (r : ℕ) :
    (∑ v, ((forwardCharacter target weight A digit)^[r] (countCharacterLift D f)) v χ /
      χ (Multiplicative.ofAdd (D v))) = ∑ v, f v := by
  rw [forwardCharacter_iterate_countLift target weight A digit D coherent]
  have strip :
      (∑ v, countCharacterLift D ((forwardMass target weight)^[r] f) v χ /
        χ (Multiplicative.ofAdd (D v))) = ∑ v, ((forwardMass target weight)^[r] f) v := by
    exact sum_congr rfl (fun v _ => by
      unfold countCharacterLift
      rw [mul_comm, mul_div_cancel_right₀ _ (character_nonzero χ (D v))])
  rw [strip]
  clear strip
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', forwardMass_conserves target weight full, ih]

end Foundations.Substitutions.Dynamics.SurvivalMass
