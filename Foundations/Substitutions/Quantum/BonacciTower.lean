import Foundations.Substitutions.Dynamics.TrapCharge

/-! Labelled sums over the tiles of a bonacci supertile.

On the letters `0, …, d` let `j ↦ 0 (j+1)` and `d ↦ 0`. For `k ≤ d` the word `σᵏ(0)` has `2ᵏ`
letters. Give each letter an element of a monoid and multiply along the word. The sum, over all
tiles, of the product of the labels before the tile is `(1 + g_{k-1}) ⋯ (1 + g_0)`, where `g_t` is
the product over `σᵗ(0)`. In a group the `g_t` can be chosen freely. -/

namespace Foundations.Substitutions.Quantum

open PisotSpec PisotSpec.Subst

/-- The bonacci substitution on `d + 1` letters. -/
def bonacci (d : ℕ) : Subst (d+1) where
  img j := if h : j.val < d then [0,⟨j.val+1,by omega⟩] else [0]

variable {d : ℕ}

theorem iter_left (σ : Subst (d+1)) (k : ℕ) (a : Fin (d+1)) : σ.iter (k+1) a = (σ.img a).flatMap (σ.iter k) := by
  rw [show k+1 = 1+k from add_comm k 1,σ.iter_add]
  simp [Subst.iter]

/-- The supertile of height `t` over the first letter. -/
def tower (d t : ℕ) : List (Fin (d+1)) := (bonacci d).iter t 0

theorem iter_step (k : ℕ) (j : ℕ) (h : j < d) :
    (bonacci d).iter (k+1) ⟨j,by omega⟩ = tower d k ++ (bonacci d).iter k ⟨j+1,by omega⟩ := by
  rw [iter_left]
  simp [bonacci,h,tower]

/-- Iterates of different letters agree except for the last letter. -/
theorem iter_split (k : ℕ) : ∃ w : List (Fin (d+1)), ∀ j (h : j + k ≤ d),
    (bonacci d).iter k ⟨j,by omega⟩ = w ++ [⟨j+k,by omega⟩] := by
  induction k with
  | zero => exact ⟨[],fun j h => by simp [Subst.iter]⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨tower d k ++ w,fun j h => ?_⟩
    rw [iter_step k j (by omega),hw (j+1) (by omega),List.append_assoc]
    congr 4
    omega

theorem tower_zero : tower d 0 = [0] := rfl

theorem tower_succ (k : ℕ) (h : k < d) : ∃ w : List (Fin (d+1)), tower d k = w ++ [⟨k,by omega⟩] ∧
    tower d (k+1) = tower d k ++ (w ++ [⟨k+1,by omega⟩]) := by
  obtain ⟨w,hw⟩ := iter_split (d := d) k
  refine ⟨w,by simpa [tower] using hw 0 (by omega),?_⟩
  have e := iter_step (d := d) k 0 (by omega)
  rw [hw (0+1) (by omega)] at e
  simpa [tower,add_comm] using e

theorem tower_length (k : ℕ) (h : k ≤ d) : (tower d k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨w,h₁,h₂⟩ := tower_succ (d := d) k (by omega)
    have l := ih (by omega)
    rw [h₂,List.length_append,l]
    rw [h₁,List.length_append] at l
    rw [List.length_append]
    simp only [List.length_singleton] at l ⊢
    omega

section Monoid

variable {R : Type*} [Monoid R] (φ : Fin (d+1) → R)

/-- The ordered product of the labels of a word. -/
def val (w : List (Fin (d+1))) : R := (w.map φ).prod

theorem val_append (u v : List (Fin (d+1))) : val φ (u ++ v) = val φ u * val φ v := by simp [val]

/-- The label product before the tile number `i`. -/
def before (k i : ℕ) : R := val φ ((tower d k).take i)

theorem before_low (k i : ℕ) (h : k < d) (hi : i < 2^k) : before φ (k+1) i = before φ k i := by
  obtain ⟨w,h₁,h₂⟩ := tower_succ (d := d) k h
  have l := tower_length (d := d) k h.le
  simp only [before]
  rw [h₂,List.take_append_of_le_length (by omega)]

theorem before_high (k i : ℕ) (h : k < d) (hi : i < 2^k) :
    before φ (k+1) (2^k+i) = val φ (tower d k) * before φ k i := by
  obtain ⟨w,h₁,h₂⟩ := tower_succ (d := d) k h
  have l := tower_length (d := d) k h.le
  simp only [before]
  rw [h₂,List.take_append,List.take_of_length_le (by omega),show 2^k+i-(tower d k).length = i by omega,val_append]
  congr 2
  have lw : (tower d k).length = w.length + 1 := by rw [h₁]; simp
  rw [h₁,List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

/-- The ordered product over the binary digits of `i`. -/
theorem before_digits (k i : ℕ) (h : k ≤ d) (hi : i < 2^k) :
    before φ k i = ((List.range k).reverse.map fun t => if i.testBit t then val φ (tower d t) else 1).prod := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp [before,val]
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,List.prod_cons]
    by_cases c : i < 2^k
    · rw [before_low φ k i (by omega) c,ih i (by omega) c,Nat.testBit_lt_two_pow c]
      simp
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp c)
      have hr : r < 2^k := by rw [pow_succ] at hi; omega
      rw [before_high φ k r (by omega) hr,ih r (by omega) hr]
      congr 1
      · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hr]
        simp
      · congr 1
        apply List.map_congr_left
        intro t ht
        rw [List.mem_reverse,List.mem_range] at ht
        rw [Nat.testBit_two_pow_add_gt ht]

end Monoid

/-- The sum over all tiles of the labels before them. -/
theorem tower_sum {R : Type*} [Ring R] (φ : Fin (d+1) → R) (k : ℕ) (h : k ≤ d) :
    ∑ i ∈ Finset.range (2^k), before φ k i =
      ((List.range k).reverse.map fun t => 1 + val φ (tower d t)).prod := by
  induction k with
  | zero => simp [before,val]
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,List.prod_cons,
      ← ih (by omega),pow_succ,mul_two,Finset.sum_range_add,add_mul,one_mul,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => before_low φ k i (by omega) (Finset.mem_range.mp hi)
    · exact Finset.sum_congr rfl fun i hi => before_high φ k i (by omega) (Finset.mem_range.mp hi)

section Group

variable {G : Type*} [Group G]

/-- Labels that give the tower of height `t` the element `g t`. -/
def label (g : ℕ → G) (a : Fin (d+1)) : G := ((List.range a.val).reverse.map g).prod⁻¹ * g a.val

theorem val_tower (g : ℕ → G) (t : ℕ) (h : t ≤ d) : val (label (d := d) g) (tower d t) = g t := by
  have main : ∀ t ≤ d, val (label (d := d) g) (tower d t) = g t ∧ ∀ w x, tower d t = w ++ [x] →
      val (label (d := d) g) w = ((List.range t).reverse.map g).prod := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [tower_zero,val,label],fun w x e => ?_⟩
      have : w = [] := by
        have := congrArg List.length e
        rw [tower_zero,List.length_append] at this
        simp at this
        exact this
      simp [this,val]
    | succ t ih =>
      intro h
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨w,h₁,h₂⟩ := tower_succ (d := d) t (by omega)
      have inner : val (label (d := d) g) (tower d t ++ w) = ((List.range (t+1)).reverse.map g).prod := by
        rw [val_append,a,b w _ h₁,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
          List.map_cons,List.prod_cons]
      constructor
      · rw [h₂,← List.append_assoc,val_append,inner]
        simp [val,label]
      · intro w' x e
        rw [h₂,← List.append_assoc] at e
        rw [← (List.append_inj' e rfl).1,inner]
  exact (main t h).1

end Group

end Foundations.Substitutions.Quantum
