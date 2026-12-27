import Foundations.Substitutions.Quantum.CircuitTiles
import Foundations.Substitutions.Quantum.BonacciPisot

/-! Readout, cost and the reverse direction for circuits on bonacci tiles. -/

namespace Foundations.Substitutions.Quantum

open PisotSpec PisotSpec.Subst

variable {n d : ℕ}

/-- The number of Hadamards, counted directly. -/
def hadamards : List (Gate n) → ℕ
  | [] => 0
  | .H _ :: c => hadamards c + 1
  | .T _ :: c => hadamards c
  | .C _ _ _ :: c => hadamards c

theorem height_eq (c : List (Gate n)) : height c = hadamards c := by
  induction c with
  | nil => rfl
  | cons g c ih => cases g <;> simp_all [height,compile,hadamards]

section Digits

/-- The number of letters `j` minus the number of later letters. -/
def digitCount (j : ℕ) (w : List (Fin (d+1))) : ℤ :=
  (w.map fun a => if a.val = j then (1:ℤ) else if j < a.val then -1 else 0).sum

/-- The binary digits of a tile number are integer combinations of the letter counts before the tile. -/
theorem digit_of_counts (k i j : ℕ) (hk : k ≤ d) (hi : i < 2^k) (hj : j < k) :
    digitCount j ((tower d k).take i) = if i.testBit j then 1 else 0 := by
  let g : ℕ → Multiplicative ℤ := fun t => Multiplicative.ofAdd (if t = j then 1 else 0)
  have prods (a : ℕ) : ((List.range a).reverse.map g).prod = Multiplicative.ofAdd (if j < a then (1:ℤ) else 0) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,List.prod_cons,ih,
        ← ofAdd_add]
      congr 1
      split_ifs <;> omega
  have lab (a : Fin (d+1)) : label (d := d) g a =
      Multiplicative.ofAdd (if a.val = j then (1:ℤ) else if j < a.val then -1 else 0) := by
    rw [label,prods,← ofAdd_neg,← ofAdd_add]
    congr 1
    split_ifs <;> omega
  have whole (w : List (Fin (d+1))) : val (label (d := d) g) w = Multiplicative.ofAdd (digitCount j w) := by
    induction w with
    | nil => simp [val,digitCount]
    | cons a w ih =>
      have e : val (label (d := d) g) (a :: w) = label (d := d) g a * val (label (d := d) g) w := by simp [val]
      rw [e,ih,lab,← ofAdd_add]
      simp [digitCount]
  have b := before_digits (label (d := d) g) k i hk hi
  rw [before,whole] at b
  have right : ((List.range k).reverse.map fun t => if i.testBit t then val (label (d := d) g) (tower d t) else 1).prod =
      Multiplicative.ofAdd (if i.testBit j then (1:ℤ) else 0) := by
    have each : ∀ t ∈ (List.range k).reverse, (if i.testBit t then val (label (d := d) g) (tower d t) else 1) =
        Multiplicative.ofAdd (if t = j then (if i.testBit j then (1:ℤ) else 0) else 0) := by
      intro t ht
      rw [List.mem_reverse,List.mem_range] at ht
      rw [val_tower g t (by omega)]
      by_cases e : t = j
      · subst e
        by_cases q : i.testBit t <;> simp [g,q]
      · by_cases q : i.testBit t <;> simp [g,q,e]
    rw [List.map_congr_left each]
    have tot (v : ℤ) (a : ℕ) : ((List.range a).reverse.map fun t => Multiplicative.ofAdd (if t = j then v else 0)).prod =
        Multiplicative.ofAdd (if j < a then v else 0) := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,List.prod_cons,ih,
          ← ofAdd_add]
        congr 1
        split_ifs <;> omega
    rw [tot,if_pos hj]
  rw [right] at b
  exact Multiplicative.ofAdd.injective b

end Digits

/-- The labels before a later tile are those before an earlier tile times those between. -/
theorem before_between {R : Type*} [Monoid R] (φ : Fin (d+1) → R) (k i j : ℕ) (h : i ≤ j) :
    before φ k j = before φ k i * val φ (((tower d k).take j).drop i) := by
  rw [before,before,← val_append]
  congr 1
  have : (tower d k).take i = ((tower d k).take j).take i := by rw [List.take_take,min_eq_left h]
  rw [this,List.take_append_drop]

/-- The number of tiles with a given configuration. -/
def tileCount (c : List (Gate n)) (x : Bits n) (p : Config n) : ℕ :=
  ((Finset.range (2^height c)).filter fun i => tile c x i = p).card

/-- The amplitude is a phase-weighted count of tiles. -/
theorem amplitude_count (c : List (Gate n)) (x y : Bits n) :
    sem c y x = root^(height c) * ∑ k : ZMod 8, (tileCount c x (y,k) : ℂ) * phase k := by
  rw [amplitude]
  congr 1
  have e (k : ZMod 8) : (tileCount c x (y,k) : ℂ) * phase k =
      ∑ i ∈ Finset.range (2^height c), if tile c x i = (y,k) then phase k else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (tile c x i).1 = y
  · rw [if_pos h,Finset.sum_eq_single (tile c x i).2]
    · have q : tile c x i = (y,(tile c x i).2) := Prod.ext h rfl
      exact (if_pos q).symm
    · intro k _ hk
      exact if_neg fun q => hk (congrArg Prod.snd q).symm
    · intro q
      exact absurd (Finset.mem_univ _) q
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun k _ => if_neg fun q => h (congrArg Prod.fst q)).symm

theorem conj_phase (a : ZMod 8) : (starRingEnd ℂ) (phase a) = phase (-a) := by
  have h : phase a * phase (-a) = 1 := by rw [← phase_add,add_neg_cancel,phase_zero]
  have unit : ‖phase a‖ = 1 := by
    rw [phase,norm_pow,ζ,show 2*(Real.pi:ℂ)*Complex.I/8 = ((2*Real.pi/8 : ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I,one_pow]
  have s : phase a * (starRingEnd ℂ) (phase a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]
    norm_num
  have ne : phase a ≠ 0 := by
    intro z
    rw [z,zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ ne (s.trans h.symm)

/-- Acceptance probability: a sum over pairs of tiles with the same accepted output. -/
theorem acceptance (c : List (Gate n)) (x : Bits n) (accept : Bits n → Prop) [DecidablePred accept] :
    ∑ y : Bits n, (if accept y then sem c y x * (starRingEnd ℂ) (sem c y x) else 0) =
      (1/2)^(height c) * ∑ i ∈ Finset.range (2^height c), ∑ j ∈ Finset.range (2^height c),
        if (tile c x i).1 = (tile c x j).1 ∧ accept (tile c x i).1 then phase ((tile c x i).2 - (tile c x j).2) else 0 := by
  have r : (starRingEnd ℂ) root = root := by simp [root]
  have e (y : Bits n) : (if accept y then sem c y x * (starRingEnd ℂ) (sem c y x) else 0) =
      (1/2)^(height c) * ∑ i ∈ Finset.range (2^height c), ∑ j ∈ Finset.range (2^height c),
        if accept y ∧ (tile c x i).1 = y ∧ (tile c x j).1 = y then phase ((tile c x i).2 - (tile c x j).2) else 0 := by
    by_cases a : accept y
    · rw [if_pos a,amplitude,map_mul,map_pow,r,map_sum,mul_mul_mul_comm,← mul_pow,root_sq,Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h₁ : (tile c x i).1 = y <;> by_cases h₂ : (tile c x j).1 = y <;>
        simp [a,h₁,h₂,conj_phase,sub_eq_add_neg,phase_add]
    · simp [a]
  simp_rw [e]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (tile c x i).1 = (tile c x j).1
  · rw [Finset.sum_eq_single (tile c x i).1]
    · simp [h]
    · intro y _ hy
      exact if_neg fun q => hy q.2.1.symm
    · intro q
      exact absurd (Finset.mem_univ _) q
  · rw [if_neg fun q => h q.1]
    exact Finset.sum_eq_zero fun y _ => if_neg fun q => h (q.2.1.trans q.2.2.symm)

section Cost

/-- Moves that are products of at most `L` gates, each `X`, `Z`, `T`, controlled not, or an inverse. -/
inductive Cost : Moves n → ℕ → Prop
  | one (L : ℕ) : Cost 1 L
  | step (g m : Moves n) (L : ℕ) (elementary : (∃ w, m = moveX w ∨ m = moveZ w ∨ m = moveT w) ∨ ∃ a t h, m = moveC a t h)
      (rest : Cost g L) : Cost (m*g) (L+1)
  | back (g m : Moves n) (L : ℕ) (elementary : (∃ w, m = moveX w ∨ m = moveZ w ∨ m = moveT w) ∨ ∃ a t h, m = moveC a t h)
      (rest : Cost g L) : Cost (m⁻¹*g) (L+1)

theorem Cost.mono {g : Moves n} {L L' : ℕ} (h : Cost g L) (le : L ≤ L') : Cost g L' := by
  induction h generalizing L' with
  | one L => exact .one L'
  | step g m L e _ ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show L+1+k = L+k+1 by ring]
    exact .step g m _ e (ih (by omega))
  | back g m L e _ ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show L+1+k = L+k+1 by ring]
    exact .back g m _ e (ih (by omega))

theorem Cost.mul {g h : Moves n} {L L' : ℕ} (hg : Cost g L) (hh : Cost h L') : Cost (g*h) (L+L') := by
  induction hg with
  | one L => rw [one_mul]; exact hh.mono (by omega)
  | step g m L e _ ih => rw [mul_assoc,show L+1+L' = L+L'+1 by ring]; exact .step _ m _ e ih
  | back g m L e _ ih => rw [mul_assoc,show L+1+L' = L+L'+1 by ring]; exact .back _ m _ e ih

theorem Cost.inv {g : Moves n} {L : ℕ} (hg : Cost g L) : Cost g⁻¹ L := by
  induction hg with
  | one L => rw [inv_one]; exact .one L
  | step g m L e _ ih =>
    rw [mul_inv_rev]
    have s := Cost.back 1 m 0 e (.one 0)
    rw [mul_one] at s
    exact ih.mul s
  | back g m L e _ ih =>
    rw [mul_inv_rev,inv_inv]
    have s := Cost.step 1 m 0 e (.one 0)
    rw [mul_one] at s
    exact ih.mul s

theorem cost_gate {m : Moves n} (e : (∃ w, m = moveX w ∨ m = moveZ w ∨ m = moveT w) ∨ ∃ a t h, m = moveC a t h) :
    Cost m 1 := by
  have s := Cost.step 1 m 0 e (.one 0)
  rwa [mul_one] at s

theorem compile_cost (c : List (Gate n)) :
    (∀ g ∈ (compile c).1, Cost g (2*c.length)) ∧ Cost (compile c).2 c.length := by
  induction c with
  | nil => exact ⟨by simp [compile],.one 0⟩
  | cons g c ih =>
    obtain ⟨a,b⟩ := ih
    have conj {m : Moves n} (hm : Cost m 1) : (∀ g ∈ (compile c).1.map (fun g => m*g*m⁻¹), Cost g (2*(c.length+1))) ∧
        Cost (m*(compile c).2) (c.length+1) := by
      constructor
      · intro g hg
        obtain ⟨g',h',rfl⟩ := List.mem_map.mp hg
        exact ((hm.mul (a g' h')).mul hm.inv).mono (by omega)
      · exact (hm.mul b).mono (by omega)
    cases g with
    | T w => exact conj (cost_gate (Or.inl ⟨w,Or.inr (Or.inr rfl)⟩))
    | C p q h => exact conj (cost_gate (Or.inr ⟨p,q,h,rfl⟩))
    | H w =>
      have hX : Cost (moveX w) 1 := cost_gate (Or.inl ⟨w,Or.inl rfl⟩)
      have hZ : Cost (moveZ w) 1 := cost_gate (Or.inl ⟨w,Or.inr (Or.inl rfl)⟩)
      refine ⟨fun g hg => ?_,(conj hX).2⟩
      rcases List.mem_append.mp hg with h | h
      · exact (conj hX).1 g h
      · rw [List.mem_singleton.mp h]
        exact (hZ.mul hX.inv).mono (by simp only [List.length_cons]; omega)

/-- Every letter label is a product of polynomially many gates. -/
theorem label_cost (c : List (Gate n)) (a : Fin (height c + 1)) : Cost (labels c a) ((height c + 1)*(2*c.length)) := by
  have one (t : ℕ) : Cost ((compile c).1.getD t 1) (2*c.length) := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (compile c).1[t]? with
    | none => exact .one _
    | some g => exact (compile_cost c).1 g (List.mem_of_getElem? h)
  have prods (k : ℕ) : Cost (((List.range k).reverse.map fun t => (compile c).1.getD t 1).prod) (k*(2*c.length)) := by
    induction k with
    | zero => exact .one _
    | succ k ih =>
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,List.prod_cons]
      exact ((one k).mul ih).mono (le_of_eq (by ring))
  refine ((prods a.val).inv.mul (one a.val)).mono ?_
  have : a.val + 1 ≤ height c + 1 := a.isLt
  calc a.val*(2*c.length) + 2*c.length = (a.val+1)*(2*c.length) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ this

end Cost

section Reverse

theorem lin_phase (g : Moves n) : lin g * lin g⁻¹ = 1 := by rw [← lin_mul,mul_inv_cancel,lin_one]

/-- A move with square minus one gives a unitary step. -/
theorem step_unitary (g : Moves n) (sq : lin g * lin g = -1) :
    (root • (1 + lin g)) * (root • (1 + lin g⁻¹)) = 1 := by
  have inv : lin g⁻¹ = -lin g := by
    have : lin g * (-lin g) = 1 := by rw [mul_neg,sq,neg_neg]
    calc lin g⁻¹ = lin g⁻¹ * (lin g * -lin g) := by rw [this,mul_one]
      _ = -lin g := by rw [← mul_assoc,← lin_mul,inv_mul_cancel,lin_one,one_mul]
  rw [inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_sq]
  have : (1 + lin g) * (1 + -lin g) = (2:ℂ) • (1 : Op n) := by
    rw [mul_add,mul_neg,mul_one,add_mul,one_mul,sq,two_smul]
    abel
  rw [this,smul_smul]
  norm_num

theorem moveXZ_square (w : Fin n) : lin (moveZ w * (moveX w)⁻¹) * lin (moveZ w * (moveX w)⁻¹) = -1 := by
  rw [← lin_mul]
  ext y x
  have o : (1:ZMod 2) + 1 = 0 := rfl
  have e : ((moveZ w * (moveX w)⁻¹) * (moveZ w * (moveX w)⁻¹)).1 (x,0) = (x,4) := by
    change (Function.update (Function.update x w (x w + 1)) w (Function.update x w (x w + 1) w + 1),
      0 - 0 + 4 * bit (Function.update x w (x w + 1) w) - 0 +
        4 * bit (Function.update (Function.update x w (x w + 1)) w (Function.update x w (x w + 1) w + 1) w)) = (x,4)
    have u : Function.update (Function.update x w (x w + 1)) w (Function.update x w (x w + 1) w + 1) = x := by
      simp [add_assoc,o]
    rw [u,Function.update_self]
    refine Prod.ext rfl ?_
    rcases bit_cases (x w) with h | h <;> rw [h]
    · change (0 - 0 + 4 * bit (0+1) - 0 + 4 * bit 0 : ZMod 8) = 4
      decide
    · change (0 - 0 + 4 * bit (1+1) - 0 + 4 * bit 1 : ZMod 8) = 4
      decide
  simp only [lin,e,phase_four,Matrix.neg_apply,Matrix.one_apply]
  by_cases q : x = y
  · simp [q]
  · simp [q,Ne.symm q]

/-- Each compiled move has square minus one, so each step of the tower is unitary. -/
theorem compile_square (c : List (Gate n)) : ∀ g ∈ (compile c).1, lin g * lin g = -1 := by
  have conj (m g : Moves n) (h : lin g * lin g = -1) : lin (m*g*m⁻¹) * lin (m*g*m⁻¹) = -1 := by
    rw [← lin_mul,show m*g*m⁻¹*(m*g*m⁻¹) = m*(g*g)*m⁻¹ by group,lin_mul,lin_mul,lin_mul,h,mul_neg,mul_one,neg_mul,
      lin_phase]
  induction c with
  | nil => simp [compile]
  | cons g c ih =>
    have all (m : Moves n) : ∀ g ∈ (compile c).1.map (fun g => m*g*m⁻¹), lin g * lin g = -1 := by
      intro g hg
      obtain ⟨g',h',rfl⟩ := List.mem_map.mp hg
      exact conj m g' (ih g' h')
    cases g with
    | T w => exact all _
    | C p q h => exact all _
    | H w =>
      intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact all _ g h
      · rw [List.mem_singleton.mp h]
        exact moveXZ_square w

end Reverse

/-- The base of the construction is an invertible Pisot substitution with no real trap. -/
theorem base_no_trap (c : List (Gate n)) (h : 1 ≤ hadamards c) :
    (bonacci (height c)).InvertiblePisot ∧ ¬ (bonacci (height c)).HasRealTrap := by
  have p := bonacci_invertiblePisot (height c) (by rw [height_eq]; exact h)
  exact ⟨p,Resolution.pisot_conjecture _ _ p⟩

end Foundations.Substitutions.Quantum
