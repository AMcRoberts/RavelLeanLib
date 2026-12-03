import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Foundations.Substitutions.Dynamics.TrapIntertwining

/-!
# Trap registers in the length kernel, and the affine tensor identity

No hypothesis on `σ` beyond a length vector. Write `K_λ := {δ ∈ ℤⁿ : Σ_a ℓ_a δ_a = 0}` (the length kernel; it is
`M`-invariant, and it is nonzero exactly when `χ_M` carries more than one copy of the minimal polynomial of `β`).
For a trap whose offsets have integer lifts `d`:

* `ovCoeff_register`: `Σ_t A t s • C(t) − M C(s) ∈ K_λ`, where `C(t) = ovCoeff ℓ t (d t)` (overlap-length lifts);
* `child_register`: each child `t` of `s` has `d t − (M d s + stepDefect s j k) ∈ K_λ` for its subtile indices `j k`;
* `trap_tensor_split`: the tensor `C ⊗ d` satisfies, exactly over `ℤ`,
    `Σ_t A t s · C(t)_a d(t)_b = (Σ_t A t s • C t)_a (M d s)_b + Σ_t A t s · C(t)_a (d t − M d s)_b`.

So the only places the trap can store a non-coincidence register beyond the prefix defects of `σ` are `K_λ`
(the trap-forming factor of `χ_M`) and the defect term. When `K_λ = 0` the registers vanish and the identities
are exact intertwinings (`trap_intertwine` is the symmetric case).
-/

open Classical

namespace PisotSpec

namespace Subst

open Matrix

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section Registers

variable (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) (T : Finset (Overlap n))
  (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
  (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)

/-- **Overlap-length register.** The defect of the length intertwining lies in the length kernel. -/
theorem ovCoeff_register (d : T → Fin n → ℤ) (hd : ∀ s : T, s.1.2.2 = ∑ a, ℓ a * (d s a : ℝ)) (s : T) :
    ∑ a, ℓ a * (((∑ t : T, (trapMatZ hℓ hβ T hTo hT t s) • ovCoeff ℓ t.1 (d t)) -
      σ.mat *ᵥ ovCoeff ℓ s.1 (d s)) a : ℝ) = 0 := by
  have hL : ∑ a, ℓ a * (((∑ t : T, (trapMatZ hℓ hβ T hTo hT t s) • ovCoeff ℓ t.1 (d t)) a : ℤ) : ℝ)
      = β * ovLen ℓ s.1 := by
    rw [← trap_len_eigen_real hℓ hβ T hTo hT s]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ovLen_coeff t.1 (d t) (hd t), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hR : ∑ a, ℓ a * ((σ.mat *ᵥ ovCoeff ℓ s.1 (d s)) a : ℝ) = β * ovLen ℓ s.1 := by
    rw [length_mulVec hℓ, ovLen_coeff s.1 (d s) (hd s)]
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hL, hR, sub_self]

/-- **Offset register.** Each child's offset lift is `M d(s)` plus a prefix defect of `σ`, up to `K_λ`. -/
theorem child_register (d : T → Fin n → ℤ) (hd : ∀ s : T, s.1.2.2 = ∑ a, ℓ a * (d s a : ℝ)) (s t : T)
    (ht : t ∈ (trapWord hℓ hβ T hTo hT).img s) :
    ∃ j k, j < (σ.img s.1.1).length ∧ k < (σ.img s.1.2.1).length ∧
      ∑ a, ℓ a * ((d t - (σ.mat *ᵥ d s + σ.stepDefect s.1 j k)) a : ℝ) = 0 := by
  have hmem : t.1 ∈ σ.trapSub β ℓ s.1 := by
    have h1 : t.1 ∈ (trapImg hℓ hβ T hTo hT s).map Subtype.val := List.mem_map_of_mem ht
    rwa [trapImg_val] at h1
  obtain ⟨j, k, hj, hk, hc, -⟩ := trapSub_mem hℓ hβ (hTo s.1 s.2).1 hmem
  refine ⟨j, k, hj, hk, ?_⟩
  have hoff : t.1.2.2 = β * s.1.2.2 + pos ℓ (σ.img s.1.2.1) k - pos ℓ (σ.img s.1.1) j := by
    rw [hc]
  have e := child_lift hℓ s.1 j k (d s) (hd s).symm
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [e, ← hd t, hoff]; ring

/-- **Tensor split** (exact over `ℤ`, no hypothesis on `σ`). -/
theorem trap_tensor_split (d : T → Fin n → ℤ) (s : T) (a b : Fin n) :
    ∑ t : T, trapMatZ hℓ hβ T hTo hT t s * (ovCoeff ℓ t.1 (d t) a * d t b) =
      (∑ t : T, (trapMatZ hℓ hβ T hTo hT t s) • ovCoeff ℓ t.1 (d t)) a * (σ.mat *ᵥ d s) b +
        ∑ t : T, trapMatZ hℓ hβ T hTo hT t s *
          (ovCoeff ℓ t.1 (d t) a * (d t - σ.mat *ᵥ d s) b) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.sub_apply]; ring

end Registers

end Subst

end PisotSpec
