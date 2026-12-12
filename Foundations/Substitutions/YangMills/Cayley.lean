import Foundations.Substitutions.YangMills.FourD

/-! Momenta and responses over any ring.

The gauge group is the units of a ring acting by conjugation, and the momenta are the ring. A momentum
`a` moves by `(1+a)(1-a)⁻¹` when both are invertible and not at all otherwise. The response of a face is
`x⁻¹ - x`. Only ring operations are used, so the same automaton runs over the real numbers, over a
finite field and over the `p`-adic numbers. -/

namespace Foundations.Substitutions.YangMills

open Classical

variable {R : Type*} [Ring R]

/-- The Cayley move. -/
noncomputable def cayley (a : R) : Rˣ :=
  if h : IsUnit (1+a) ∧ IsUnit (1-a) then h.1.unit * (h.2.unit)⁻¹ else 1

theorem cayley_pos {a : R} (p : IsUnit (1+a)) (m : IsUnit (1-a)) : cayley a = p.unit * (m.unit)⁻¹ := dif_pos ⟨p,m⟩

theorem cayley_not {a : R} (h : ¬ (IsUnit (1+a) ∧ IsUnit (1-a))) : cayley a = 1 := dif_neg h

theorem cayley_commute (a : R) : Commute (cayley a : R) a := by
  by_cases h : IsUnit (1+a) ∧ IsUnit (1-a)
  · rw [cayley_pos h.1 h.2,Units.val_mul]
    refine Commute.mul_left ?_ ?_
    · rw [IsUnit.unit_spec]
      exact (Commute.one_left a).add_left (Commute.refl a)
    · refine Commute.units_inv_left ?_
      rw [IsUnit.unit_spec]
      exact (Commute.one_left a).sub_left (Commute.refl a)
  · rw [cayley_not h]
    exact Commute.one_left a

theorem cayley_neg (a : R) : cayley (-a) = (cayley a)⁻¹ := by
  by_cases h : IsUnit (1+a) ∧ IsUnit (1-a)
  · have p : IsUnit (1 + -a) := by rw [← sub_eq_add_neg]; exact h.2
    have m : IsUnit (1 - -a) := by rw [sub_neg_eq_add]; exact h.1
    have e₁ : p.unit = h.2.unit := Units.ext (by simp [sub_eq_add_neg])
    have e₂ : m.unit = h.1.unit := Units.ext (by simp)
    rw [cayley_pos p m,cayley_pos h.1 h.2,e₁,e₂,mul_inv_rev,inv_inv]
  · rw [cayley_not h,cayley_not,inv_one]
    rintro ⟨p,m⟩
    refine h ⟨?_,?_⟩
    · rwa [sub_neg_eq_add] at m
    · rwa [← sub_eq_add_neg] at p

theorem isUnit_conj (g : Rˣ) (x : R) : IsUnit ((g : R) * x * (↑g⁻¹ : R)) ↔ IsUnit x := by simp

theorem cayley_conj (g : Rˣ) (a : R) : cayley ((g : R) * a * (↑g⁻¹ : R)) = g * cayley a * g⁻¹ := by
  have e₁ : (1 : R) + (g : R) * a * (↑g⁻¹ : R) = (g : R) * (1+a) * (↑g⁻¹ : R) := by rw [mul_add,add_mul,mul_one,Units.mul_inv]
  have e₂ : (1 : R) - (g : R) * a * (↑g⁻¹ : R) = (g : R) * (1-a) * (↑g⁻¹ : R) := by rw [mul_sub,sub_mul,mul_one,Units.mul_inv]
  by_cases h : IsUnit (1+a) ∧ IsUnit (1-a)
  · have p : IsUnit ((1 : R) + (g : R) * a * (↑g⁻¹ : R)) := by rw [e₁,isUnit_conj]; exact h.1
    have m : IsUnit ((1 : R) - (g : R) * a * (↑g⁻¹ : R)) := by rw [e₂,isUnit_conj]; exact h.2
    have u₁ : p.unit = g * h.1.unit * g⁻¹ := Units.ext (by simp [e₁])
    have u₂ : m.unit = g * h.2.unit * g⁻¹ := Units.ext (by simp [e₂])
    rw [cayley_pos p m,cayley_pos h.1 h.2,u₁,u₂]
    group
  · rw [cayley_not h,cayley_not,mul_one,mul_inv_cancel]
    rw [e₁,e₂,isUnit_conj,isUnit_conj]
    exact h

theorem conj_smul (g : ConjAct Rˣ) (a : R) : g • a = ((ConjAct.ofConjAct g : Rˣ) : R) * a * (((ConjAct.ofConjAct g : Rˣ)⁻¹ : Rˣ) : R) :=
  ConjAct.units_smul_def g a

/-- The Cayley momenta of a ring. -/
noncomputable def cayleyMomenta : Momenta (ConjAct Rˣ) R where
  move a := ConjAct.toConjAct (cayley a)
  move_smul g a := by
    rw [conj_smul,cayley_conj]
    rfl
  move_neg a := by
    rw [cayley_neg]
    rfl
  move_fix a := by
    rw [conj_smul]
    change (cayley a : R) * a * (↑(cayley a)⁻¹ : R) = a
    rw [(cayley_commute a).eq,mul_assoc,Units.mul_inv,mul_one]

/-- The response of a face: the inverse of its curvature minus the curvature, with a weight from the centre. -/
def wilsonResponse {X D C : Type*} (S : Complex3 X D C) (w : C → ℤ) (face : ∀ c, w (S.turn c) = w c)
    (flip : ∀ c, w (S.op c) = w c) : S.Response (ConjAct Rˣ) R where
  k c x := w c • ((((ConjAct.ofConjAct x : Rˣ)⁻¹ : Rˣ) : R) - ((ConjAct.ofConjAct x : Rˣ) : R))
  face c := by rw [face]
  flip c := by rw [flip]
  frame c g x := by
    rw [conj_smul]
    have : ConjAct.ofConjAct (g * x * g⁻¹) = ConjAct.ofConjAct g * ConjAct.ofConjAct x * (ConjAct.ofConjAct g)⁻¹ := rfl
    rw [this,mul_inv_rev,mul_inv_rev,inv_inv]
    simp only [Units.val_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_assoc]
  odd c x := by
    have : ConjAct.ofConjAct x⁻¹ = (ConjAct.ofConjAct x)⁻¹ := rfl
    rw [this,inv_inv,← smul_neg,neg_sub]

end Foundations.Substitutions.YangMills
