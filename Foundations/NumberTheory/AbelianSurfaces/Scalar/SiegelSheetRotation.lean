import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelShiftTest
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralInsertion

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram Central SpinSheets
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

abbrev Flags := Fin 2 → Bool
def rot (B : Type) [CommRing B] (s : Flags) : Four B :=
  let A := Matrix.diagonal (fun i => if s i then (0:B) else 1)
  let C := Matrix.diagonal (fun i => if s i then (1:B) else 0)
  fromBlocks A (-C) C A

theorem rot_mul (B : Type) [CommRing B] (s : Flags) :
    rot B s * (rot B s)ᵀ = 1 := by
  unfold rot
  dsimp only
  rw [fromBlocks_transpose,fromBlocks_multiply,← fromBlocks_one]
  rw [fromBlocks_inj]; refine ⟨?_,?_,?_,?_⟩ <;>
    ext i j <;> by_cases e : i = j <;>
      simp [Matrix.one_apply,e,mul_comm] <;>
        split <;> simp

theorem rot_form (B : Type) [CommRing B] (s : Flags) :
    (rot B s)ᵀ * Matrix.J (Fin 2) B * rot B s = Matrix.J (Fin 2) B := by
  rw [← SymplecticGroup.mem_iff',rot,SymplecticGroup.fromBlocks_mem_iff]
  simp only [Matrix.diagonal_transpose,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,
    diagonal_mul_diagonal]
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> by_cases e : i = j <;>
    simp [Matrix.one_apply,e,mul_comm]
  split <;> simp

def localRot (u : RatPlace) (s : Flags) : Four R :=
  Matrix.of fun i j => Deck.pack fun w =>
    if w = u then rot (Deck.RingAt w) s i j else (1 : Four (Deck.RingAt w)) i j

theorem localRot_read (u w : RatPlace) (s : Flags) :
    (localRot u s).map (Deck.ev w) = if w = u then rot (Deck.Loc w) s else 1 := by
  apply Matrix.ext; intro i j
  change ((if w = u then rot (Deck.RingAt w) s i j else
    (1 : Four (Deck.RingAt w)) i j) : Deck.RingAt w).val = _
  by_cases e : w = u
  · rw [if_pos e,if_pos e]
    rcases i with i|i <;> rcases j with j|j <;>
      by_cases a : i = j <;> simp [rot,a,apply_ite]
  rw [if_neg e,if_neg e]
  by_cases a : i = j <;> simp [Matrix.one_apply,a]

theorem localRot_mul (u : RatPlace) (s : Flags) :
    localRot u s * (localRot u s)ᵀ = 1 := by
  apply Deck.four_places
  intro w
  rw [Matrix.map_mul,Matrix.transpose_map,localRot_read,Matrix.map_one _ (map_zero _) (map_one _)]
  split
  · exact rot_mul _ _
  simp

def turn (u : RatPlace) (s : Flags) : FinitePart ℚ :=
  ⟨(⟨localRot u s,(localRot u s)ᵀ,localRot_mul u s,mul_eq_one_comm.mp (localRot_mul u s)⟩,1),by
    change (localRot u s)ᵀ * Matrix.J (Fin 2) R * localRot u s = (1:R) • Matrix.J (Fin 2) R
    rw [one_smul]
    apply Deck.four_places
    intro w
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J,localRot_read]
    split
    · exact rot_form _ _
    simp⟩

theorem turn_mem {u : RatPlace} (good : u ∉ fourSupport) (s : Flags) :
    turn u s ∈ principalFour := by
  have integral (i j : Index) : localRot u s i j ∈ intSubring ℚ := by
    intro w
    exact (show Deck.RingAt w from if w = u then rot (Deck.RingAt w) s i j else
      (1 : Four (Deck.RingAt w)) i j).property
  refine ⟨⟨integral,fun i j => integral j i,one_mem _,one_mem _⟩,?_⟩
  intro w hw
  have ne : w ≠ u := fun e => good (e ▸ hw)
  constructor
  · intro i j
    have eq := localRot_read u w s
    rw [if_neg ne] at eq
    change Valued.v (((localRot u s).map (Deck.ev w)) i j - (1:Four (Deck.Loc w)) i j) ≤ _
    rw [eq,sub_self,map_zero]
    exact zero_le
  change Valued.v ((1:Deck.Loc w)-1) ≤ _
  simp


def row (s : Flags) (i : Fin 2) : Index := if s i then .inl i else .inr i
def col (s : Flags) (i : Fin 2) : Index := if s i then .inr i else .inl i

theorem cover (i j : Index) (ne : i ≠ j) :
    ∃ (s : Flags) (a b : Fin 2), row s a = i ∧ col s b = j := by
  rcases i with i|i <;> rcases j with j|j
  · have neq : i ≠ j := fun e => ne (congrArg Sum.inl e)
    exact ⟨fun k => decide (k=i),i,j,by simp [row],by simp [col,neq.symm]⟩
  · exact ⟨fun _ => true,i,j,rfl,rfl⟩
  · exact ⟨fun _ => false,i,j,rfl,rfl⟩
  have neq : i ≠ j := fun e => ne (congrArg Sum.inr e)
  exact ⟨fun k => decide (k=j),i,j,by simp [row,neq],by simp [col]⟩

theorem rotated_entry {B : Type} [CommRing B] (s : Flags) (M : Four B) (a b : Fin 2) :
    ((rot B s)ᵀ * M * rot B s) (Sum.inr a) (Sum.inl b) =
      if s a then -(M (row s a) (col s b)) else M (row s a) (col s b) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rot, Matrix.transpose_apply,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.neg_apply, Matrix.diagonal_apply,ite_mul,mul_ite,neg_ite,neg_zero,zero_mul,mul_zero]
  simp [row,col]
  cases s a <;> cases s b <;> simp

#print axioms turn_mem
#print axioms rotated_entry
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
