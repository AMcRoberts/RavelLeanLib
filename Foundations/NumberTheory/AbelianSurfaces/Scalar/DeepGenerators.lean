/- Ravel Project, various models
Four first-level elements over the original field suffice simultaneously
over every finite extension. We never request first-level images again
over the extension. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepImage
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ResidualTwist
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Betti TraceComparison
noncomputable section
namespace Spin
variable {K : Type} [Field K]
def upper (A : Two K) : Four K := fromBlocks 1 A 0 1
def lower (A : Two K) : Four K := fromBlocks 1 0 (-A) 1
def off (K : Type) [Field K] : Two K := !![0,1;1,0]

theorem up_nil (A : Two K) : (upper A - 1)^2 = 0 := by
  have e : upper A - 1 = fromBlocks 0 A 0 0 := by
    ext i j; cases i <;> cases j <;> simp [upper,Matrix.one_apply]
  rw [e,pow_two,fromBlocks_multiply]
  simp
theorem down_nil (A : Two K) : (lower A - 1)^2 = 0 := by
  have e : lower A - 1 = fromBlocks 0 0 (-A) 0 := by
    ext i j; cases i <;> cases j <;> simp [lower,Matrix.one_apply]
  rw [e,pow_two,fromBlocks_multiply]
  simp

theorem down_conj (A : Two K) :
    Matrix.J (Fin 2) K * upper A * (-Matrix.J (Fin 2) K) = lower A := by
  simp [Matrix.J,upper,lower,fromBlocks_multiply]
  ext i j; cases i <;> cases j <;> simp

theorem weyl (A : Two K) (sq : A*A=1) :
    upper A * lower A * upper A = fromBlocks 0 A (-A) 0 := by
  simp [upper,lower,fromBlocks_multiply,sq]

theorem shear_block : shear K = upper !![1,0;0,0] := by
  ext i j
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [shear,upper]

theorem basic_words :
    let S := exchange K
    let T := shear K
    let U := mix K
    let B : Four K := fromBlocks !![1,-1;0,1] 0 0 !![1,0;1,1]
    U * B = 1 ∧
    T * (S * T * S) = upper (1 : Two K) ∧
    U * (S * T * S) * B = upper (1 + off K) := by
  dsimp only
  rw [shear_block]
  simp only [exchange,mix,upper,off,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_one,Matrix.one_mul,zero_add,add_zero]
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> cases i <;> cases j <;> rename_i i j <;>
    fin_cases i <;> fin_cases j <;> simp

end Spin

namespace Surface
open Spin
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (ρ : G →* Four ℤ_[p]) (H : Subgroup G) [H.FiniteIndex]

theorem read_pair (hp : 5 ≤ p)
    (hj : Matrix.J (Fin 2) (ZMod p) ∈ Set.range (reduceFour ρ))
    (A : Two (ZMod p)) (ha : upper A ∈ Set.range (reduceFour ρ)) :
    upper A ∈ readable ρ H ∧ lower A ∈ readable ρ H := by
  refine ⟨read_unipotent ρ H hp (up_nil A) ha,read_unipotent ρ H hp (down_nil A) ?_⟩
  obtain ⟨j,hj⟩ := hj
  obtain ⟨a,ha⟩ := ha
  have e : reduceFour ρ j⁻¹ = -Matrix.J (Fin 2) (ZMod p) := by
    have h : Matrix.J (Fin 2) (ZMod p) * (-Matrix.J (Fin 2) (ZMod p)) = 1 := by
      rw [Matrix.mul_neg,Matrix.J,fromBlocks_multiply]
      ext i k; cases i <;> cases k <;> simp [Matrix.one_apply]
    rw [← hj] at h ⊢
    exact Matrix.right_inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one]) h
  exact ⟨j*a*j⁻¹,by rw [map_mul,map_mul,hj,ha,e,down_conj]⟩

theorem deep_gram (hp : 5 ≤ p)
    (hs : exchange (ZMod p) ∈ Set.range (reduceFour ρ))
    (hj : Matrix.J (Fin 2) (ZMod p) ∈ Set.range (reduceFour ρ))
    (ht : shear (ZMod p) ∈ Set.range (reduceFour ρ))
    (hu : mix (ZMod p) ∈ Set.range (reduceFour ρ)) :
    ∃ a : Fin 16 → H, (gram (restrictedQ ρ H ∘ a)).det ≠ 0 := by
  have tmem := read_unipotent ρ H hp (by rw [shear_block]; apply up_nil) ht
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu⟩ := hu
  obtain ⟨inv,w,v⟩ := basic_words (K := ZMod p)
  have e := Matrix.right_inv_eq_right_inv (A := mix (ZMod p)) (B := reduceFour ρ u⁻¹)
    (by rw [← hu,← map_mul,mul_inv_cancel,map_one]) inv
  obtain ⟨a,b⟩ := read_pair ρ H hp hj 1 ⟨t*(s*t*s),by simp only [map_mul,ht,hs,w]⟩
  obtain ⟨c,d⟩ := read_pair ρ H hp hj (1+off (ZMod p))
    ⟨u*(s*t*s)*u⁻¹,by simp only [map_mul,ht,hs,hu,e,v]⟩
  let R := readable ρ H
  have jm := R.neg_mem (R.mul_mem (R.mul_mem a b) a)
  rw [weyl _ (mul_one _),show -fromBlocks (0 : Two (ZMod p)) (1 : Two (ZMod p)) (-1 : Two (ZMod p)) (0 : Two (ZMod p)) =
      Matrix.J (Fin 2) (ZMod p) by ext i k; cases i <;> cases k <;> simp [Matrix.J]] at jm
  have oc : upper (off (ZMod p)) ∈ R := by
    have h := R.add_mem (R.sub_mem c a) R.one_mem
    convert h using 1
    ext i k; cases i <;> cases k <;> simp [upper,Matrix.one_apply]
  have od : lower (off (ZMod p)) ∈ R := by
    have h := R.add_mem (R.sub_mem d b) R.one_mem
    convert h using 1
    ext i k; cases i <;> cases k <;> simp [lower,Matrix.one_apply]
  have sm := R.mul_mem (R.mul_mem (R.mul_mem oc od) oc) jm
  rw [weyl _ (by ext i k; fin_cases i <;> fin_cases k <;> simp [off]),
    show fromBlocks 0 (off (ZMod p)) (-(off (ZMod p))) 0 * Matrix.J (Fin 2) (ZMod p) =
      exchange (ZMod p) by simp [off,Matrix.J,exchange,fromBlocks_multiply]] at sm
  exact gram_of_readable ρ H sm jm tmem
end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
