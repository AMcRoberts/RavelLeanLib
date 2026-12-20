/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
The square has opposite reciprocal roots. A chamber is an oriented edge. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open DihedralGroup

abbrev Weyl := DihedralGroup 4
abbrev Slot := ZMod 4

def move : Weyl → Slot → Slot
  | r i, x => i + x
  | sr i, x => -(i + x)

theorem move_mul (g h : Weyl) (x : Slot) : move (g*h) x = move g (move h x) := by
  cases g <;> cases h <;> simp [move] <;> ring

theorem move_one (x : Slot) : move 1 x = x := by rw [one_def,move,zero_add]

def chamber (a b : Slot) : Weyl :=
  if b = a+1 then r a else sr (-a)

theorem recover_move (w : Weyl) : chamber (move w 0) (move w 1) = w := by
  cases w with
  | r i => simp [chamber,move]
  | sr i =>
    have h : -(i+1) ≠ -i + 1 := by
      intro e
      have bad : (-1 : Slot) = 1 := by linear_combination e
      exact (by decide : (-1 : Slot) ≠ 1) bad
    simp only [move,add_zero,chamber,if_neg h,neg_neg]

theorem allowed (a b : Slot) :
    b ≠ a ∧ b ≠ a+2 ↔ b = a+1 ∨ b = a-1 := by
  revert a b
  decide

theorem move_chamber {a b : Slot} (h : b ≠ a ∧ b ≠ a+2) :
    move (chamber a b) 0 = a ∧ move (chamber a b) 1 = b := by
  rcases (allowed a b).mp h with rfl | rfl
  · simp [chamber,move]
  · have ne : a-1 ≠ a+1 := by
      intro e
      have bad : (-1 : Slot) = 1 := by linear_combination e
      exact (by decide : (-1 : Slot) ≠ 1) bad
    simp [chamber,ne,move]
    ring

theorem opposite (w : Weyl) (x : Slot) : move w (x+2) = move w x + 2 := by
  cases w with
  | r i => simp [move,add_assoc]
  | sr i =>
    have h : (-2 : Slot) = 2 := by decide
    simp only [move,← add_assoc,neg_add_rev,h,add_comm]

theorem eight : Fintype.card Weyl = 8 := DihedralGroup.card

variable {D : Type} [CommGroup D]

def readings (z : Slot → D) (w : Weyl) : D × D :=
  (z (move w 0),z (move w 0)*z (move w 1))

theorem readings_injective (z : Slot → D) (hz : Function.Injective z) :
    Function.Injective (readings z) := by
  intro a b eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  rw [e] at f
  exact (recover_move a).symm.trans ((congrArg₂ chamber (hz e)
    (hz (mul_left_cancel f))).trans (recover_move b))

def torus (a b : D) : D × D × D := (a,b⁻¹/a,b/a)

def spin (x : D × D × D) : Fin 4 → D :=
  ![x.1,x.1*x.2.2,x.1*x.2.1,x.1*x.2.1*x.2.2]

theorem spin_order (a b : D) : spin (torus a b) = ![a,b,b⁻¹,a⁻¹] := by
  funext i
  fin_cases i <;> simp [spin,torus,div_eq_mul_inv,mul_assoc,mul_comm]

theorem chamber_order (z : Slot → D) (pair : ∀ i, z (i+2) = (z i)⁻¹) (w : Weyl) :
    spin (torus (z (move w 0)) (z (move w 1))) =
      ![z (move w 0),z (move w 1),z (move w 3),z (move w 2)] := by
  have h3 : z (move w 3) = (z (move w 1))⁻¹ := by
    rw [show (3 : Slot) = 1+2 by decide,opposite,pair]
  have h2 : z (move w 2) = (z (move w 0))⁻¹ := by
    rw [← zero_add (2 : Slot),opposite,pair]
  rw [spin_order,h3,h2]

def search [DecidableEq D] (z : Slot → D) (q : D × D) : Option Weyl :=
  ((List.range 4).map (fun i : ℕ => r (i : Slot)) ++
   (List.range 4).map (fun i : ℕ => sr (i : Slot))).find? fun w => decide (readings z w = q)

theorem search_exact [DecidableEq D] (z : Slot → D) (hz : Function.Injective z) (w : Weyl) :
    search z (readings z w) = some w := by
  unfold search
  have mem : w ∈ ((List.range 4).map (fun i : ℕ => r (i : Slot)) ++
      (List.range 4).map (fun i : ℕ => sr (i : Slot))) := by
    cases w with
    | r i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,by simp⟩)
    | sr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,by simp⟩)
  generalize e : List.find? _ _ = v
  cases v with
  | none =>
    have h := List.find?_eq_none.mp e w mem
    simp at h
  | some u =>
    have h := List.find?_some e
    exact congrArg some (readings_injective z hz (of_decide_eq_true h))

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
