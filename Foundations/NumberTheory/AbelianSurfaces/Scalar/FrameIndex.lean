/- Ravel Project, various models
Measure the index of the return to the actual image inside Sp₄.
This works in any coordinates, without assuming the image preserves J. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Spin
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (r : G →* Four (ZMod p))

def frameImage : Subgroup (symplecticGroup (Fin 2) (ZMod p)) where
  carrier := {x | x.val ∈ Set.range r}
  one_mem' := ⟨1,map_one _⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,by rw [map_mul,ha,hb]; rfl⟩
  inv_mem' := by
    rintro x ⟨a,ha⟩
    refine ⟨a⁻¹,Matrix.right_inv_eq_right_inv (A := r a) ?_ ?_⟩
    · rw [← map_mul,mul_inv_cancel,map_one]
    · rw [ha]
      exact congrArg Subtype.val (mul_inv_cancel x)

theorem small_index_word (small : (frameImage r).index < p)
    (X : Four (ZMod p)) (sym : X ∈ symplecticGroup (Fin 2) (ZMod p)) (sq : (X-1)^2 = 0) :
    X ∈ Set.range r := by
  let a : symplecticGroup (Fin 2) (ZMod p) := ⟨X,sym⟩
  obtain ⟨n,pos,le,g,h⟩ := (frameImage r).exists_pow_mem_of_index_ne_zero
    Subgroup.index_ne_zero_of_finite a
  let k := ((n : ZMod p)⁻¹).val
  have nz : (n : ZMod p) ≠ 0 := fun z =>
    Nat.not_dvd_of_pos_of_lt pos (le.trans_lt small) ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have e : r g = X^n := h.trans (map_pow (symplecticGroup (Fin 2) (ZMod p)).subtype a n)
  refine ⟨g^k,?_⟩
  rw [map_pow,e,← pow_mul,power_congr X sq,Nat.cast_mul,
    show (k : ZMod p) = (n : ZMod p)⁻¹ from ZMod.natCast_zmod_val _,mul_inv_cancel₀ nz,
    one_smul,add_sub_cancel]

theorem upper_sym (D : Two (ZMod p)) (h : Dᵀ = D) :
    upper D ∈ symplecticGroup (Fin 2) (ZMod p) := by
  rw [SymplecticGroup.mem_iff]
  simp [upper,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,h]

theorem lower_sym (D : Two (ZMod p)) (h : Dᵀ = D) :
    lower D ∈ symplecticGroup (Fin 2) (ZMod p) := by
  rw [SymplecticGroup.mem_iff]
  simp [lower,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,h]

theorem frame_words (small : (frameImage r).index < p) :
    exchange (ZMod p) ∈ Set.range r ∧ Matrix.J (Fin 2) (ZMod p) ∈ Set.range r ∧
    shear (ZMod p) ∈ Set.range r ∧ mix (ZMod p) ∈ Set.range r := by
  have mul {x y : Four (ZMod p)} (a : x ∈ Set.range r) (b : y ∈ Set.range r) :
      x*y ∈ Set.range r := by
    obtain ⟨g,rfl⟩ := a
    obtain ⟨h,rfl⟩ := b
    exact ⟨g*h,map_mul _ _ _⟩
  have up (D : Two (ZMod p)) (h : Dᵀ = D) :=
    small_index_word r small _ (upper_sym D h) (up_nil D)
  have lo (D : Two (ZMod p)) (h : Dᵀ = D) :=
    small_index_word r small _ (lower_sym D h) (down_nil D)
  have j := mul (mul (up (-1) (by simp)) (lo (-1) (by simp))) (up (-1) (by simp))
  rw [weyl _ (by simp),neg_neg] at j
  have so : (off (ZMod p))ᵀ = off (ZMod p) := by
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  have s := mul (mul (mul (up _ so) (lo _ so)) (up _ so)) j
  change Matrix.J (Fin 2) (ZMod p) ∈ Set.range r at j
  rw [weyl _ (by ext i k; fin_cases i <;> fin_cases k <;> simp [off])] at s
  have t := small_index_word r small _ (shear_symplectic (ZMod p))
    (by rw [shear_block]; apply up_nil)
  refine ⟨?_,j,t,?_⟩
  · simpa [exchange,off,fromBlocks_multiply] using s
  let D : Two (ZMod p) := !![0,0;0,1]
  have sd : Dᵀ = D := by ext i k; fin_cases i <;> fin_cases k <;> rfl
  have u := mul (mul (mul (mul (up _ so) (lo (-D) (by rw [transpose_neg,sd])))
    (up (-(off (ZMod p))) (by rw [transpose_neg,so]))) (lo _ sd)) t
  convert u using 1
  rw [shear_block]
  simp only [mix,upper,lower,off,D,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.mul_one,Matrix.one_mul,zero_add,add_zero,neg_neg]
  ext i k; cases i <;> cases k <;> rename_i i k <;> fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
