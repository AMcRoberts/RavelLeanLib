/- Ravel Project, various models
Finite inflation probes for a single strip. Use maximality of the
cyclic span, without assuming that the strip vector is cyclic. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotCancellation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Module
noncomputable section
variable {n : ℕ}
local notation "V" => Fin n → ℝ

def prefixSpan (L : Module.End ℝ (V)) (v : V) (k : ℕ) : Submodule ℝ (V) :=
  Submodule.span ℝ ((fun i : ℕ => (L^i) v) '' Set.Iio k)

theorem prefix_stationary (L : Module.End ℝ (V)) (v : V) :
    ∃ k ≤ n, prefixSpan L v (k+1) = prefixSpan L v k := by
  by_contra! h
  have grow (k : ℕ) (le : k ≤ n+1) : k ≤ finrank ℝ (prefixSpan L v k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have s : prefixSpan L v k ≤ prefixSpan L v (k+1) :=
        Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
      have t := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne s (Ne.symm (h k (by omega))))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt t)
  have h₁ := grow _ le_rfl
  have h₂ := (prefixSpan L v (n+1)).finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at h₂
  omega

theorem finite_cyclic_kill (L : Module.End ℝ (V)) (v : V) (f : Module.Dual ℝ (V))
    (inj : Function.Injective (L - (LinearMap.id : Module.End ℝ (V))))
    (zero : ∀ i : ℕ, i < n → f ((L^i) (L v - v)) = 0) :
    f v = 0 := by
  obtain ⟨k,le,eq⟩ := prefix_stationary L v
  let S := prefixSpan L v k
  have inside (i : ℕ) (hi : i < k+1) : (L^i) v ∈ S := by
    unfold S
    rw [← eq]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  have start : v ∈ S := by simpa using inside 0 (Nat.zero_lt_succ k)
  let D : Module.End ℝ (V) := L - LinearMap.id
  have closed : S ≤ S.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change i < k at hi
    change L ((L^i) v) - (L^i) v ∈ S
    rw [← Module.End.mul_apply,← pow_succ']
    exact S.sub_mem (inside _ (by omega)) (inside _ (by omega))
  have kill : S ≤ LinearMap.ker (f.comp D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change i < k at hi
    change f (L ((L^i) v) - (L^i) v) = 0
    have t := zero i (by omega)
    rw [map_sub,← Module.End.mul_apply,← pow_succ] at t
    rw [← Module.End.mul_apply,← pow_succ']
    exact t
  let R : Module.End ℝ S := D.restrict (fun _ h => closed h)
  have i : Function.Injective R := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := (@LinearMap.surjective_of_injective ℝ S _ _ _ _ R i) ⟨v,start⟩
  have e : D x.val = v := congrArg Subtype.val hx
  rw [← e]
  exact kill x.property
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
