/- Ravel Project, various models
Generalization of the five-direction exterior calculation of the
11 December draft. See docs/AbelianSurfaces.md. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ManyDirections
noncomputable section
open Finset
variable {g : ℕ} {K : Type*} [Field K]

/-- Cross wedges in a paired eigenbasis. Internal wedges eᵢ ∧ fᵢ
are stored separately, since their return eigenvalue repeats. -/
abbrev Cross (g : ℕ) := {p : Fin g × Fin g // p.1 < p.2} × Bool × Bool

def root (r : Fin g → Bool → K) (p : Cross g) :=
  r p.1.val.1 p.2.1 * r p.1.val.2 p.2.2

def entry (S : Fin g → Fin g → K) (i j : Fin g) (b : Bool) : K :=
  if b then S i j else if i=j then 1 else 0

def minor (S : Fin g → Fin g → K) (i j : Fin g) (p : Cross g) :=
  entry S i p.1.val.1 p.2.1 * entry S j p.1.val.2 p.2.2 -
  entry S j p.1.val.1 p.2.1 * entry S i p.1.val.2 p.2.2

/-- A high plane with rows (I | S) is isotropic for symmetric S. -/
theorem isotropic (S : Fin g → Fin g → K) (sym : ∀ i j, S i j = S j i)
    (i j : Fin g) :
    ∑ k, (entry S i k false * entry S j k true -
      entry S i k true * entry S j k false) = 0 := by
  simp [entry,ite_mul,mul_ite,sum_sub_distrib,sym]

/-- Evaluate an alternating covector with internal readings u and
cross readings v on the wedge of two rows of the high plane. -/
def test (S : Fin g → Fin g → K) (u : Fin g → K) (v : Cross g → K)
    (i j : Fin g) :=
  (∑ k, u k * (entry S i k false * entry S j k true -
      entry S i k true * entry S j k false)) + ∑ p, v p * minor S i j p

theorem internal (S : Fin g → Fin g → K) (sym : ∀ i j, S i j = S j i)
    (u : Fin g → K) (v : Cross g → K) (i j : Fin g) :
    test S u v i j = (u i - u j) * S i j + ∑ p, v p * minor S i j p := by
  simp [test,entry,ite_mul,mul_ite,mul_sub,sum_sub_distrib,sub_mul,sym]

/-- Every cross coordinate occurs in a two-row minor. Only the
diagonal and principal two-by-two minors are needed for this part. -/
theorem touches (S : Fin g → Fin g → K)
    (diagonal : ∀ i, S i i ≠ 0)
    (principal : ∀ i j, i ≠ j → S i i * S j j - S j i * S i j ≠ 0)
    (p : Cross g) : minor S p.1.val.1 p.1.val.2 p ≠ 0 := by
  rcases p with ⟨⟨⟨i,j⟩,lt⟩,a,b⟩
  have ne : i ≠ j := lt.ne
  cases a <;> cases b <;> simp [minor,entry,ne,Ne.symm ne,diagonal,principal i j ne]

/-- In dimension 2g the primitive internal block has dimension g−1.
Use all high-plane wedges together. Linearity on the primitive part
is represented by a covector on the full square killing the inverse
pairing line. No cyclicity of a single wedge is assumed. -/
theorem no_row (S : Fin g → Fin g → K)
    (sym : ∀ i j, S i j = S j i)
    (off : ∀ i j, i ≠ j → S i j ≠ 0)
    (diagonal : ∀ i, S i i ≠ 0)
    (principal : ∀ i j, i ≠ j → S i i * S j j - S j i * S i j ≠ 0)
    (r : Fin g → Bool → K) (μ eig : K)
    (simple : Function.Injective (root r)) (away : ∀ p, root r p ≠ μ)
    (rank : (g:K) ≠ 0)
    (u : Fin g → K) (v : Cross g → K)
    (primitive : ∑ i, u i = 0)
    (eigen₁ : ∀ i, u i * μ = eig * u i)
    (eigen₂ : ∀ p, v p * root r p = eig * v p)
    (low : ∀ i j, test S u v i j = 0) :
    u = 0 ∧ v = 0 := by
  have atCross (p : Cross g) (h : v p ≠ 0) : root r p = eig :=
    mul_left_cancel₀ h ((eigen₂ p).trans (mul_comm _ _))
  by_cases eq : μ = eig
  · have vz : v = 0 := by
      funext p
      by_contra ne
      exact away p ((atCross p ne).trans eq.symm)
    refine ⟨?_,vz⟩
    have constant (i j : Fin g) : u i = u j := by
      by_cases ne : i = j
      · exact congrArg u ne
      have t := low i j
      rw [internal S sym,vz] at t
      simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at t
      exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (off i j ne))
    funext i
    have t : (g:K) * u i = 0 := by
      calc
        _ = ∑ _ : Fin g, u i := by simp
        _ = ∑ j, u j := sum_congr rfl fun j _ => constant i j
        _ = 0 := primitive
    exact (mul_eq_zero.mp t).resolve_left rank
  · have uz : u = 0 := by
      funext i
      by_contra ne
      exact eq (mul_left_cancel₀ ne ((eigen₁ i).trans (mul_comm _ _)))
    refine ⟨uz,?_⟩
    funext p
    by_contra ne
    have t := low p.1.val.1 p.1.val.2
    rw [internal S sym,uz] at t
    simp only [Pi.zero_apply,sub_self,zero_mul,zero_add] at t
    rw [sum_eq_single p] at t
    · exact mul_ne_zero ne (touches S diagonal principal p) t
    · intro q _ different
      have hq : v q = 0 := by
        by_contra nq
        exact different (simple ((atCross q nq).trans (atCross p ne).symm))
      rw [hq,zero_mul]
    · simp

def standard (i j : Fin g) : K := if i=j then 2 else 1

theorem standard_open [CharZero K] :
    let S := standard (g:=g) (K:=K)
    (∀ i j, S i j = S j i) ∧ (∀ i j, i ≠ j → S i j ≠ 0) ∧
    (∀ i, S i i ≠ 0) ∧
    (∀ i j, i ≠ j → S i i * S j j - S j i * S i j ≠ 0) := by
  dsimp only
  refine ⟨fun i j => ?_,fun i j ne => ?_,fun i => ?_,fun i j ne => ?_⟩
  · simp [standard,eq_comm]
  · simp [standard,ne]
  · norm_num [standard]
  · norm_num [standard,ne,Ne.symm ne]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ManyDirections
