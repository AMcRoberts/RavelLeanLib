import Mathlib

/-! The two-frame rule on a line of cells: what a disturbance does, and why the parent map is not enough.

Each cell keeps its last and its current bit. A tick replaces them by the current bit and the last
bit plus the product of the two neighbours; marked cells add one instead. -/

namespace Foundations.Substitutions.Evolution

/-- A controlled gate of two fine controls equals the coarse gate for every coarse frame only when the
projected controls are the coarse controls. -/
theorem controls_match {F C : Type*} [DecidableEq C] (p : F → C) (a b : F) (c d : C)
    (same : ∀ q : C → Bool, (q (p a) && q (p b)) = (q c && q d)) : ({p a,p b} : Finset C) = {c,d} := by
  ext x
  have h := same fun y => decide (y ≠ x)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases k : x = p a ∨ x = p b
  · rcases k with k | k <;> subst k <;> simp at h <;> simp <;> tauto
  · push Not at k
    have : (decide (p a ≠ x) && decide (p b ≠ x)) = true := by simp [k.1.symm,k.2.symm]
    rw [this] at h
    simp at h
    simp [k.1,k.2,Ne.symm h.1,Ne.symm h.2]

/-- A cell with a sibling beside it never has the controls of its parent. -/
theorem sibling_obstructs {F : Type*} (p : F → ℤ) (a b : F) (P : ℤ) (sibling : p a = P ∨ p b = P) :
    ¬ ∀ q : ℤ → Bool, (q (p a) && q (p b)) = (q (P-1) && q (P+1)) := by
  intro same
  have e := controls_match p a b (P-1) (P+1) same
  have m : P ∈ ({p a,p b} : Finset ℤ) := by rcases sibling with h | h <;> simp [h]
  rw [e,Finset.mem_insert,Finset.mem_singleton] at m
  omega

abbrev Frames := (ℤ → ZMod 2) × (ℤ → ZMod 2)

def gate (marked : ℤ → Prop) [DecidablePred marked] (q : ℤ → ZMod 2) (i : ℤ) : ZMod 2 :=
  if marked i then 1 else q (i-1) * q (i+1)

def tick (marked : ℤ → Prop) [DecidablePred marked] (s : Frames) : Frames := (s.2,s.1 + gate marked s.2)

/-- The exact law for the difference of two runs on the same cells. -/
theorem defect_law (marked : ℤ → Prop) [DecidablePred marked] (p q dp dq : ℤ → ZMod 2) (i : ℤ) :
    (tick marked (p+dp,q+dq)).2 i - (tick marked (p,q)).2 i =
      dp i + if marked i then 0 else q (i-1) * dq (i+1) + q (i+1) * dq (i-1) + dq (i-1) * dq (i+1) := by
  simp only [tick,gate,Pi.add_apply]
  split_ifs <;> ring

/-- No disturbance crosses a marked cell of a line. -/
theorem marked_wall (marked : ℤ → Prop) [DecidablePred marked] {w : ℤ} (hw : marked w) (k : ℕ) {s t : Frames}
    (same : ∀ i, w ≤ i → s.1 i = t.1 i ∧ s.2 i = t.2 i) :
    ∀ i, w ≤ i → ((tick marked)^[k] s).1 i = ((tick marked)^[k] t).1 i ∧
      ((tick marked)^[k] s).2 i = ((tick marked)^[k] t).2 i := by
  induction k generalizing s t with
  | zero => exact same
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    refine ih fun i hi => ⟨(same i hi).2,?_⟩
    simp only [tick,gate,Pi.add_apply,(same i hi).1]
    congr 1
    by_cases h : marked i
    · simp [h]
    · have lt : w < i := lt_of_le_of_ne hi fun e => h (e ▸ hw)
      simp [h,(same (i-1) (by omega)).2,(same (i+1) (by omega)).2]

/-- Two unmarked neighbours that are zero in both frames stay zero, so nothing crosses them. -/
theorem zero_pair_stays (marked : ℤ → Prop) [DecidablePred marked] {w : ℤ} (h₀ : ¬ marked w) (h₁ : ¬ marked (w+1)) {s : Frames}
    (z : s.1 w = 0 ∧ s.2 w = 0 ∧ s.1 (w+1) = 0 ∧ s.2 (w+1) = 0) :
    (tick marked s).1 w = 0 ∧ (tick marked s).2 w = 0 ∧ (tick marked s).1 (w+1) = 0 ∧ (tick marked s).2 (w+1) = 0 := by
  obtain ⟨a,b,c,d⟩ := z
  simp [tick,gate,h₀,h₁,a,b,c,d]

/-- Six cells between zeros. -/
def six (s : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2)) : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) :=
  (s.2,fun i => s.1 i + (if h : 0 < i.val then s.2 ⟨i.val-1,by omega⟩ else 0) * (if h : i.val < 5 then s.2 ⟨i.val+1,by omega⟩ else 0))

/-- Three ones between zeros, each replaced by a block of two: no number of fine ticks gives the coarse tick. -/
theorem no_schedule (k : ℕ) : six^[k] (0,fun _ => 1) ≠ ((fun _ => 1),fun i => if i.val = 2 ∨ i.val = 3 then 1 else 0) := by
  have per : six^[6] (0,fun _ => 1) = (0,fun _ => 1) := by decide
  have red : six^[k] (0,fun _ => 1) = six^[k % 6] (0,fun _ => 1) := by
    conv_lhs => rw [← Nat.mod_add_div k 6,Function.iterate_add_apply,Function.iterate_mul]
    rw [Function.iterate_fixed per]
  rw [red]
  have : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize k % 6 = j at this
  interval_cases j <;> decide

end Foundations.Substitutions.Evolution
