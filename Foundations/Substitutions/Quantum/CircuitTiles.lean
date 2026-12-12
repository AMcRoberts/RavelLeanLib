import Foundations.Substitutions.Quantum.BonacciTower

/-! A Hadamard–CNOT–T circuit as a labelled sum over tiles of a bonacci supertile.

A configuration is a bit string with a phase in `ℤ/8`. The gates other than Hadamard permute
configurations, and a Hadamard is the sum of two such permutations divided by `√2`. The compiled
circuit labels the letters of the bonacci substitution by permutations; its amplitudes are the
phase sums over the tiles, divided by a power of `√2`. -/

namespace Foundations.Substitutions.Quantum

open PisotSpec PisotSpec.Subst

abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- A bit string with a phase. -/
abbrev Config (n : ℕ) := Bits n × ZMod 8

/-- The permutations of configurations that commute with changes of phase. -/
def Moves (n : ℕ) : Subgroup (Equiv.Perm (Config n)) where
  carrier := {g | ∀ x k c, g (x,k+c) = ((g (x,k)).1,(g (x,k)).2+c)}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro g h hg hh x k c
    simp only [Equiv.Perm.mul_apply,hh x k c]
    exact hg _ _ c
  inv_mem' := by
    intro g hg x k c
    rw [Equiv.Perm.inv_eq_iff_eq]
    have := hg (g⁻¹ (x,k)).1 (g⁻¹ (x,k)).2 c
    have a : g (g⁻¹ (x,k)) = (x,k) := g.apply_symm_apply _
    rw [Prod.mk.eta,a] at this
    exact this.symm

/-- The eighth root of unity. -/
noncomputable def ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/8)

theorem ζ_pow : ζ^8 = 1 := by
  rw [ζ,← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

theorem ζ_four : ζ^4 = -1 := by
  rw [ζ,← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- The phase as a complex number. -/
noncomputable def phase (k : ZMod 8) : ℂ := ζ^k.val

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_four : phase 4 = -1 := by
  have : (4 : ZMod 8).val = 4 := rfl
  rw [phase,this,ζ_four]

theorem phase_add (a b : ZMod 8) : phase (a+b) = phase a * phase b := by
  rw [phase,phase,phase,← pow_add,ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val+b.val) 8,pow_add,pow_mul,ζ_pow,one_pow,one_mul]

abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

variable {n : ℕ}

/-- The matrix of a move. -/
noncomputable def lin (g : Moves n) : Op n := fun y x =>
  if (g.1 (x,0)).1 = y then phase (g.1 (x,0)).2 else 0

theorem lin_one : lin (1 : Moves n) = 1 := by
  ext y x
  simp [lin,Matrix.one_apply,phase_zero,eq_comm]

theorem lin_mul (g h : Moves n) : lin (g*h) = lin g * lin h := by
  ext y x
  have e : (g*h).1 (x,0) = ((g.1 ((h.1 (x,0)).1,0)).1,(g.1 ((h.1 (x,0)).1,0)).2 + (h.1 (x,0)).2) := by
    have := g.2 (h.1 (x,0)).1 0 (h.1 (x,0)).2
    rw [zero_add] at this
    exact this
  rw [Matrix.mul_apply,Finset.sum_eq_single (h.1 (x,0)).1]
  · simp only [lin,e,if_true,phase_add]
    split_ifs <;> simp
  · intro z _ hz
    simp [lin,hz.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrix of a move, as a homomorphism. -/
noncomputable def linHom : Moves n →* Op n where
  toFun := lin
  map_one' := lin_one
  map_mul' := lin_mul

/-- The move given by an involution-free description: a permutation of the bits and a phase. -/
def move (e : Equiv.Perm (Bits n)) (f : Bits n → ZMod 8) : Moves n :=
  ⟨{ toFun := fun p => (e p.1,p.2 + f p.1)
     invFun := fun p => (e.symm p.1,p.2 - f (e.symm p.1))
     left_inv := fun p => by simp
     right_inv := fun p => by simp },fun x k c => by
       change (e x,k+c+f x) = (e x,k+f x+c)
       rw [add_right_comm]⟩

/-- A bit as a phase: `0` or `1`. -/
def bit (b : ZMod 2) : ZMod 8 := if b = 0 then 0 else 1

def flip (w : Fin n) : Equiv.Perm (Bits n) where
  toFun x := Function.update x w (x w + 1)
  invFun x := Function.update x w (x w + 1)
  left_inv x := by
    have : (1:ZMod 2) + 1 = 0 := rfl
    simp [add_assoc,this]
  right_inv x := by
    have : (1:ZMod 2) + 1 = 0 := rfl
    simp [add_assoc,this]

def control (c t : Fin n) (h : c ≠ t) : Equiv.Perm (Bits n) where
  toFun x := Function.update x t (x t + x c)
  invFun x := Function.update x t (x t + x c)
  left_inv x := by
    have : x c + x c = 0 := CharTwo.add_self_eq_zero _
    simp [h,add_assoc,this]
  right_inv x := by
    have : x c + x c = 0 := CharTwo.add_self_eq_zero _
    simp [h,add_assoc,this]

def moveX (w : Fin n) : Moves n := move (flip w) 0
def moveZ (w : Fin n) : Moves n := move 1 fun x => 4 * bit (x w)
def moveT (w : Fin n) : Moves n := move 1 fun x => bit (x w)
def moveC (c t : Fin n) (h : c ≠ t) : Moves n := move (control c t h) 0

inductive Gate (n : ℕ)
  | H (w : Fin n)
  | T (w : Fin n)
  | C (c t : Fin n) (h : c ≠ t)

noncomputable def root : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem root_sq : root * root = 1/2 := by
  rw [root,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The usual gate matrices. -/
noncomputable def gate : Gate n → Op n
  | .H w => fun y x => if ∀ v, v ≠ w → y v = x v then root * (if x w = 1 ∧ y w = 1 then -1 else 1) else 0
  | .T w => Matrix.diagonal fun x => if x w = 1 then ζ else 1
  | .C c t _ => fun y x => if y = Function.update x t (x t + x c) then 1 else 0

/-- Circuits list the last gate first. -/
noncomputable def sem : List (Gate n) → Op n
  | [] => 1
  | g :: c => gate g * sem c

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gate_T (w : Fin n) : gate (.T w) = lin (moveT w) := by
  ext y x
  simp only [gate,lin,moveT,move,Matrix.diagonal_apply,Equiv.coe_fn_mk,zero_add,Equiv.Perm.coe_one,id]
  by_cases e : x = y
  · subst e
    rcases bit_cases (x w) with h | h <;> simp [h,bit,phase,ZMod.val_one'']
  · simp [e,Ne.symm e]

theorem gate_C (c t : Fin n) (h : c ≠ t) : gate (.C c t h) = lin (moveC c t h) := by
  ext y x
  simp only [gate,lin,moveC,move,control,Equiv.coe_fn_mk,Pi.zero_apply,add_zero,phase_zero]
  simp only [eq_comm]

theorem gate_H (w : Fin n) : gate (.H w) = root • (lin (moveX w) + lin (moveZ w)) := by
  ext y x
  have X : lin (moveX w) y x = if Function.update x w (x w + 1) = y then 1 else 0 := by
    simp [lin,moveX,move,flip,phase_zero]
  have Z : lin (moveZ w) y x = if x = y then (if x w = 1 then -1 else 1) else 0 := by
    simp only [lin,moveZ,move,Equiv.coe_fn_mk,zero_add,Equiv.Perm.coe_one,id]
    by_cases e : x = y
    · rcases bit_cases (x w) with h | h
      · simp [e ▸ h,e,bit,phase_zero]
      · simp [e ▸ h,e,bit,phase_four]
    · simp [e]
  rw [Matrix.smul_apply,Matrix.add_apply,X,Z,smul_eq_mul]
  simp only [gate]
  by_cases a : ∀ v, v ≠ w → y v = x v
  · rw [if_pos a]
    congr 1
    have ux : Function.update x w (x w + 1) = y ↔ y w = x w + 1 := by
      constructor
      · rintro rfl
        simp
      · intro h
        funext v
        by_cases hv : v = w
        · subst hv; simp [h]
        · simp [hv,a v hv]
    have ex : x = y ↔ y w = x w := by
      constructor
      · rintro rfl; rfl
      · intro h
        funext v
        by_cases hv : v = w
        · subst hv; exact h.symm
        · exact (a v hv).symm
    simp only [ux,ex]
    have o : (1:ZMod 2) + 1 = 0 := rfl
    have z : (0:ZMod 2) ≠ 1 := by decide
    rcases bit_cases (x w) with h | h <;> rcases bit_cases (y w) with k | k <;> simp [h,k,o,z,z.symm]
  · rw [if_neg a]
    push Not at a
    obtain ⟨v,hv,ne⟩ := a
    have n₁ : Function.update x w (x w + 1) ≠ y := by
      rintro rfl
      exact ne (by simp [hv])
    have n₂ : x ≠ y := by
      rintro rfl
      exact ne rfl
    simp [n₁,n₂]

/-- The compiled circuit: one move for each Hadamard, the oldest first, and a final move. -/
def compile : List (Gate n) → List (Moves n) × Moves n
  | [] => ([],1)
  | .H w :: c => ((compile c).1.map (fun g => moveX w * g * (moveX w)⁻¹) ++ [moveZ w * (moveX w)⁻¹],moveX w * (compile c).2)
  | .T w :: c => ((compile c).1.map (fun g => moveT w * g * (moveT w)⁻¹),moveT w * (compile c).2)
  | .C a t h :: c => ((compile c).1.map (fun g => moveC a t h * g * (moveC a t h)⁻¹),moveC a t h * (compile c).2)

/-- The number of Hadamards. -/
def height (c : List (Gate n)) : ℕ := (compile c).1.length

noncomputable def factors (gs : List (Moves n)) : Op n := (gs.reverse.map fun g => 1 + lin g).prod

theorem conj_factors (m : Moves n) (gs : List (Moves n)) :
    lin m * factors gs = factors (gs.map fun g => m*g*m⁻¹) * lin m := by
  induction gs using List.reverseRecOn with
  | nil => simp [factors]
  | append_singleton gs g ih =>
    have e : lin m * (1 + lin g) = (1 + lin (m*g*m⁻¹)) * lin m := by
      rw [mul_add,add_mul,mul_one,one_mul,← lin_mul,← lin_mul,inv_mul_cancel_right]
    simp only [factors,List.map_append,List.reverse_append,List.map_cons,List.map_nil,List.reverse_singleton,
      List.singleton_append,List.prod_cons] at ih ⊢
    rw [← mul_assoc,e,mul_assoc,ih,← mul_assoc]

/-- The circuit is the product of the compiled factors. -/
theorem sem_compile (c : List (Gate n)) :
    sem c = root^(height c) • (factors (compile c).1 * lin (compile c).2) := by
  induction c with
  | nil => simp [sem,compile,height,factors,lin_one]
  | cons g c ih =>
    have plain (m : Moves n) : lin m * sem c =
        root^(height c) • (factors ((compile c).1.map fun g => m*g*m⁻¹) * lin (m*(compile c).2)) := by
      rw [ih,Matrix.mul_smul,← mul_assoc,conj_factors,lin_mul,mul_assoc]
    cases g with
    | T w =>
      rw [sem,gate_T,plain]
      simp [height,compile]
    | C a t h =>
      rw [sem,gate_C,plain]
      simp [height,compile]
    | H w =>
      have e : lin (moveX w) + lin (moveZ w) = (1 + lin (moveZ w * (moveX w)⁻¹)) * lin (moveX w) := by
        rw [add_mul,one_mul,← lin_mul,inv_mul_cancel_right]
      rw [sem,gate_H,e,Matrix.smul_mul,mul_assoc,plain,Matrix.mul_smul,smul_smul]
      have k : height (Gate.H w :: c) = height c + 1 := by simp [height,compile]
      rw [k,pow_succ']
      congr 1
      simp only [compile,factors,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,
        List.prod_cons,mul_assoc]

/-- The label of each letter of the bonacci substitution on `height c + 1` letters. -/
def labels (c : List (Gate n)) : Fin (height c + 1) → Moves n :=
  label fun t => (compile c).1.getD t 1

/-- The configuration at a tile of the supertile: the input moved by the final move and the labels before the tile. -/
def tile (c : List (Gate n)) (x : Bits n) (i : ℕ) : Config n :=
  (before (labels c) (height c) i * (compile c).2).1 (x,0)

theorem factors_eq (c : List (Gate n)) :
    factors (compile c).1 = ∑ i ∈ Finset.range (2^height c), lin (before (labels c) (height c) i) := by
  have s := tower_sum (d := height c) (fun a => lin (labels c a)) (height c) le_rfl
  have hom (w : List (Fin (height c + 1))) : val (fun a => lin (labels c a)) w = lin (val (labels c) w) := by
    have := map_list_prod (linHom (n := n)) (w.map (labels c))
    rw [List.map_map] at this
    exact this.symm
  simp only [before,hom] at s
  simp only [before]
  rw [s,factors]
  congr 1
  apply List.ext_getElem
  · simp [height]
  · intro i h₁ h₂
    have hi : i < (compile c).1.length := by simpa using h₁
    simp only [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range]
    congr 2
    rw [labels,val_tower _ _ (by omega)]
    simp [height,List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

/-- The amplitudes of the circuit are phase sums over the tiles of the supertile. -/
theorem amplitude (c : List (Gate n)) (x y : Bits n) :
    sem c y x = root^(height c) * ∑ i ∈ Finset.range (2^height c),
      if (tile c x i).1 = y then phase (tile c x i).2 else 0 := by
  rw [sem_compile,factors_eq,Finset.sum_mul,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← lin_mul]; rfl

end Foundations.Substitutions.Quantum
