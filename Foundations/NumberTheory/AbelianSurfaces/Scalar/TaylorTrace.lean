/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
Restriction followed by ordered projection has trace as inverse. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorProjection

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
variable {K M N : Type} [Field K] [CharP K 3] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]

/-- Only the chosen central orbit enters the source of the comparison. -/
def orbit (ρ : Weyl →* Module.End K M) (C : Submodule K M) :=
  Submodule.span K {x | ∃ w : Weyl, ∃ y ∈ C, ρ w y = x}

theorem eight_unit : (8 : K) ≠ 0 := by
  rw [show (8:K) = 1+1 + (3:ℕ) + (3:ℕ) by norm_num,CharP.cast_eq_zero K 3]
  have h := CharP.cast_eq_zero K 3
  have e : (1 : K) + 1 = -1 := by
    rw [eq_neg_iff_add_eq_zero]; norm_num at h; linear_combination h
  simp [e]

variable (ρ : Weyl →* Module.End K M) (C : Submodule K M)
    (pull : N →ₗ[K] M) (tr : M →ₗ[K] N)

theorem pull_injective (index : ∀ y, tr (pull y) = (8 : K) • y) :
    Function.Injective pull := by
  intro x y e
  apply smul_right_injective N (eight_unit (K := K))
  change (8 : K) • x = (8 : K) • y
  rw [← index,← index,e]

/-- Works with generalized chambers of any length, including a zero
central block. No direct-sum or dimension identity is assumed. -/
theorem trace_inverse (index : ∀ y, tr (pull y) = (8 : K) • y)
    (norm : ∀ x, pull (tr x) = ∑ w, ρ w x)
    (block : ∀ y, pull y ∈ orbit ρ C)
    (P : Module.End K M)
    (act : ∀ w, ∀ x ∈ C, P (ρ w x) = if w = 1 then x else 0) :
    (∀ y, P (pull y) ∈ C) ∧ (∀ y, tr (P (pull y)) = y) ∧
    (∀ x ∈ C, P (pull (tr x)) = x) := by
  have inv (w : Weyl) (x : M) : tr (ρ w x) = tr x := by
    apply pull_injective pull tr index
    rw [norm,norm]
    simp only [← Module.End.mul_apply,← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight w) (fun i => ρ i x)
  have proj (x) (hx : x ∈ C) : P (pull (tr x)) = x := by
    rw [norm,map_sum]
    simp [fun w => act w x hx]
  have onto (y) : y ∈ LinearMap.range (tr.comp C.subtype) := by
    have inc : orbit ρ C ≤ (LinearMap.range (tr.comp C.subtype)).comap tr := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(inv w x).symm⟩
    have mem : tr (pull y) ∈ LinearMap.range (tr.comp C.subtype) := inc (block y)
    rw [index] at mem
    simpa [inv_smul_smul₀ (eight_unit (K := K))] using
      (LinearMap.range (tr.comp C.subtype)).smul_mem (8:K)⁻¹ mem
  refine ⟨fun y => ?_,fun y => ?_,proj⟩
  · obtain ⟨⟨x,hx⟩,rfl⟩ := onto y
    change P (pull (tr x)) ∈ C
    rwa [proj x hx]
  · obtain ⟨⟨x,hx⟩,rfl⟩ := onto y
    change tr (P (pull (tr x))) = tr x
    rw [proj x hx]

def chamberEquiv [DecidableEq K] (z : Slot → Kˣ) (hz : Function.Injective z)
    (T : Bool → Module.End K M) (k : ℕ)
    (index : ∀ y, tr (pull y) = (8 : K) • y)
    (norm : ∀ x, pull (tr x) = ∑ w, ρ w x)
    (block : ∀ y, pull y ∈ orbit ρ C)
    (jet : ∀ w, ∀ x ∈ C, ∀ i, ∃ m ≤ 3^k,
      ((T i - value z w i • 1)^m : Module.End K M) (ρ w x) = 0) :
    N ≃ₗ[K] C := by
  have act (w) (x) (hx : x ∈ C) :
      projection z T k others (ρ w x) = if w = 1 then x else 0 := by
    rw [project_chamber z hz T k w _ (jet w x hx)]
    split
    next e => simp [e]
    next => rfl
  have h := trace_inverse ρ C pull tr index norm block _ act
  exact {
    toLinearMap := ((projection z T k others).comp pull).codRestrict C h.1
    invFun := fun x => tr x.val
    left_inv := h.2.1
    right_inv := fun x => Subtype.ext (h.2.2 x.val x.property) }

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
