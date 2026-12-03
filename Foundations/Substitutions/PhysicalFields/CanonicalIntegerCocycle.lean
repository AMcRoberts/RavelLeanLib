import Mathlib

/-! A canonical signed integer cocycle from a one-letter observable.
Positive and negative source times are explicit finite sums. -/
namespace CanonicalIntegerCocycle
open scoped BigOperators
variable {X : Type*} [AddAction ℤ X]

def cocycle (f : X → ℂ) : ℤ → X → ℂ
  | Int.ofNat n, x => ∑ k ∈ Finset.range n, f ((k:ℤ) +ᵥ x)
  | Int.negSucc n, x => -∑ k ∈ Finset.range (n+1), f ((-(k+1:ℤ)) +ᵥ x)

@[simp] theorem cocycle_zero (f : X → ℂ) (x : X) : cocycle f 0 x=0 := by
  simp [cocycle]

@[simp] theorem cocycle_one (f : X → ℂ) (x : X) : cocycle f 1 x=f x := by
  simp [cocycle]

/-- The same exact increment law holds at every integer time, including
across zero. -/
theorem cocycle_succ (f : X → ℂ) (n : ℤ) (x : X) :
    cocycle f (n+1) x=cocycle f n x+f (n +ᵥ x) := by
  cases n with
  | ofNat n =>
    change (∑ k ∈ Finset.range (n+1), f ((k:ℤ) +ᵥ x)) = _
    rw [Finset.sum_range_succ]
    rfl
  | negSucc n =>
    cases n with
    | zero => simp [cocycle]
    | succ n =>
      have he : Int.negSucc (n+1)+1=Int.negSucc n := by omega
      rw [he]
      change -(∑ k ∈ Finset.range (n+1), f ((-(k+1:ℤ)) +ᵥ x)) =
        -(∑ k ∈ Finset.range (n+2), f ((-(k+1:ℤ)) +ᵥ x))+f (Int.negSucc (n+1) +ᵥ x)
      conv_rhs => rw [Finset.sum_range_succ]
      have ht : -((n+1:ℕ)+1:ℤ)=Int.negSucc (n+1) := by omega
      rw [ht]
      ring

/-- The full integer cocycle law is derived from the actual finite sums,
not required as an additional source-data premise. -/
theorem cocycle_add (f : X → ℂ) (n m : ℤ) (x : X) :
    cocycle f (n+m) x=cocycle f n (m +ᵥ x)+cocycle f m x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show ((n:ℤ)+1)+m=((n:ℤ)+m)+1 by omega,cocycle_succ,cocycle_succ,ih,add_vadd]
    ring
  | pred n ih =>
    have h₁ := cocycle_succ f ((-(n:ℤ)-1)+m) x
    have h₂ := cocycle_succ f (-(n:ℤ)-1) (m +ᵥ x)
    rw [show ((-(n:ℤ)-1)+m)+1=(-(n:ℤ))+m by omega] at h₁
    rw [show (-(n:ℤ)-1)+1=(-(n:ℤ)) by omega] at h₂
    rw [ih,add_vadd] at h₁
    linear_combination h₂-h₁

#print axioms cocycle_zero
#print axioms cocycle_one
#print axioms cocycle_succ
#print axioms cocycle_add
end CanonicalIntegerCocycle
