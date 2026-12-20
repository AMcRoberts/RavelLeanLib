/- Ravel Project, various models
**Two-block Taylor maps and integral rescaling of formal group laws.**

* `rename_mem_intSeries`, `rescale_rename`, `rename_mem_geomSeries`: renaming variables along an
  embedding preserves integral and geometric series.
* `tensorTaylor τ : B ⊗[K] B →ₐ[K] K⟦U ⊔ V⟧`: the two-block Taylor map `a ⊗ b ↦ τ(a)(U) τ(b)(V)`;
  `tensorTaylor_mem_geomSeries`: it has geometric denominators when `τ` does.
* `exists_rescale_inv_intSeries`: finitely many geometric series with zero constant term and
  integral linear part become integral after `φ ↦ M⁻¹ φ(M ·)` (any variable set) — the integral
  rescaling of a formal group law `F(U, V) = U + V + …` in `2g` variables.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalTaylor
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.TensorProduct.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section RenameSeries
variable {K : Type*} [Field K] (O : Subring K) {σ τ : Type*}

theorem rename_mem_intSeries (e : σ ↪ τ) {φ : MvPowerSeries σ K} (h : φ ∈ intSeries O) :
    rename e φ ∈ intSeries O := fun x => by
  rw [coeff_rename]
  exact Subring.sum_mem _ fun y _ => h y

theorem rescale_rename (e : σ ↪ τ) (a : K) (φ : MvPowerSeries σ K) :
    rescale (fun _ => a) (rename e φ) = rename e (rescale (fun _ => a) φ) := by
  ext x
  rw [coeff_rescale_const, coeff_rename, coeff_rename, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [coeff_rescale_const]
  have hy' : Finsupp.mapDomain e y = x := by simpa using hy
  rw [← hy', Finsupp.degree_mapDomain]

theorem rename_mem_geomSeries (e : σ ↪ τ) {φ : MvPowerSeries σ K} (h : φ ∈ geomSeries O) :
    rename e φ ∈ geomSeries O := by
  obtain ⟨N, M, hN, hM, hb⟩ := h
  refine ⟨N, M, hN, hM, ?_⟩
  unfold GeomBound at *
  rw [rescale_rename, ← rename_C e, ← map_mul]
  exact rename_mem_intSeries O e hb

end RenameSeries

section TensorTaylor
variable {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K B] {σ : Type*}

/-- The two-block Taylor map `a ⊗ b ↦ τ(a)(U) · τ(b)(V)` into `K⟦σ ⊕ σ⟧`. -/
def tensorTaylor (τ : B →ₐ[K] MvPowerSeries σ K) :
    TensorProduct K B B →ₐ[K] MvPowerSeries (σ ⊕ σ) K :=
  Algebra.TensorProduct.lift ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).comp τ)
    ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).comp τ) fun _ _ => Commute.all _ _

theorem tensorTaylor_tmul (τ : B →ₐ[K] MvPowerSeries σ K) (a b : B) :
    tensorTaylor τ (a ⊗ₜ b) =
      rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (τ a) *
        rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (τ b) := by
  simp [tensorTaylor]

theorem tensorTaylor_mem_geomSeries (O : Subring K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, τ b ∈ geomSeries O) (t : TensorProduct K B B) :
    tensorTaylor τ t ∈ geomSeries O := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | tmul a b =>
    rw [tensorTaylor_tmul]
    exact Subring.mul_mem _ (rename_mem_geomSeries O _ (hτ a))
      (rename_mem_geomSeries O _ (hτ b))
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

end TensorTaylor

section IntegralRescale
variable {K : Type*} [Field K] [CharZero K] (O : Subring K) {σ : Type*}

/-- **Integral rescaling** of finitely many geometric series with zero constant term and
integral linear part: `M⁻¹ φ(M ·)` is integral for one common `M ≠ 0`. -/
theorem exists_rescale_inv_intSeries {ι : Type*} (s : Finset ι) {φ : ι → MvPowerSeries σ K}
    (hφ : ∀ i ∈ s, φ i ∈ geomSeries O) (h0 : ∀ i ∈ s, constantCoeff (φ i) = 0)
    (hlin : ∀ i ∈ s, ∀ j, coeff (Finsupp.single j 1) (φ i) ∈ O) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ i ∈ s, C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (φ i) ∈ intSeries O := by
  obtain ⟨N, M₀, hN, hM₀, hb⟩ := exists_common_geomBound O s hφ
  set M := M₀ * M₀ * N
  have hM : M ≠ 0 := by positivity
  refine ⟨M, hM, fun i hi d => ?_⟩
  rw [coeff_C_mul, coeff_rescale_const]
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
  · rw [Finsupp.degree_eq_zero_iff] at hd0
    rw [hd0, coeff_zero_eq_constantCoeff_apply, h0 i hi, mul_zero, mul_zero]
    exact O.zero_mem
  · by_cases hd1 : d.degree = 1
    · rw [hd1, pow_one, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM)]
      obtain ⟨j, hj⟩ : ∃ j, d = Finsupp.single j 1 := by
        have hsum : d.sum (fun _ k => k) = 1 := hd1
        have hne : d.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [Finsupp.sum, hemp] at hsum
        obtain ⟨j, hj⟩ := hne
        have hdj : d j = 1 := by
          have hle : d j ≤ ∑ k ∈ d.support, d k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
          have hpos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          change ∑ k ∈ d.support, d k = 1 at hsum
          omega
        refine ⟨j, ?_⟩
        classical
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [hdj]
        · rw [Finsupp.single_eq_of_ne hkj]
          by_contra hdk
          have hk : k ∈ d.support := Finsupp.mem_support_iff.mpr hdk
          have hle : d j + d k ≤ ∑ l ∈ d.support, d l :=
            Finset.add_le_sum (fun _ _ => Nat.zero_le _) hj hk (Ne.symm hkj)
          have hpos : 0 < d k := Nat.pos_of_ne_zero hdk
          change ∑ l ∈ d.support, d l = 1 at hsum
          omega
      rw [hj]
      exact hlin i hi j
    · have hd2 : 2 ≤ d.degree := by omega
      have hbd := hb i hi d
      rw [coeff_C_mul, coeff_rescale_const] at hbd
      have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM
      have hfactor : (M : K)⁻¹ * ((M : K) ^ d.degree * coeff d (φ i)) =
          ((M₀ : K) ^ (2 * d.degree - 2 - d.degree) * (N : K) ^ (d.degree - 2)) *
            ((N : K) * ((M₀ : K) ^ d.degree * coeff d (φ i))) := by
        have hM_eq : (M : K) = (M₀ : K) ^ 2 * (N : K) := by push_cast [M]; ring
        have hpow : (M : K)⁻¹ * (M : K) ^ d.degree = (M : K) ^ (d.degree - 1) := by
          conv_lhs => rw [show d.degree = (d.degree - 1) + 1 by omega]
          rw [pow_succ, mul_comm ((M : K) ^ _), ← mul_assoc, inv_mul_cancel₀ hMK, one_mul]
        rw [← mul_assoc, hpow, hM_eq, mul_pow, ← pow_mul]
        have h1 : 2 * (d.degree - 1) = (2 * d.degree - 2 - d.degree) + d.degree := by omega
        have h2 : d.degree - 1 = (d.degree - 2) + 1 := by omega
        rw [h1, h2, pow_add, pow_succ]
        ring
      rw [hfactor]
      exact O.mul_mem (O.mul_mem (O.pow_mem (natCast_mem O M₀) _)
        (O.pow_mem (natCast_mem O N) _)) hbd

end IntegralRescale

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
