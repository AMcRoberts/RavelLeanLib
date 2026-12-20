/- Ravel Project, various models
**p-closedness of the difference derivation** of a cyclic translation of order `p`.

With `T = T_h`, `δ = (T - 1)/c` (`h_i ∈ (c)`), and `[p] h = 0`:
* `IntFGL.deltaLin`, `IntFGL.trans_toLinearMap`: `T = 1 + c • δ` in `End_A A⟦U⟧`.
* `IntFGL.trans_toLinearMap_pow_eq_one`: `T ^ p = 1`.
* `IntFGL.delta_pow_identity`: `c^(p-1) • δ^p φ = -(p • (δ φ + c • ψ))` (binomial theorem and
  `p ∣ (p choose k)`).
* `IntFGL.pow_dvd_prime`: over a valuation domain of characteristic zero, if some `h_i = c`
  then `c^(p-1) ∣ p`.
* `IntFGL.delta_pClosed`: hence `δ^p φ = -(λ • (δ φ + c • ψ))` with `c^(p-1) λ = p`:
  modulo `c`, `δ^p = -λ δ`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientDerivation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Filter Topology

/-- A topologically nilpotent ideal of a nontrivial Hausdorff ring contains no unit. -/
theorem TopNilIdeal.not_isUnit {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    [Nontrivial A] (J : TopNilIdeal A) {a : A} (ha : a ∈ J.I) : ¬ IsUnit a := by
  intro hu
  have h1 : (1 : A) ∈ J.I := by
    obtain ⟨u, rfl⟩ := hu
    have := J.I.mul_mem_left (↑u⁻¹ : A) ha
    rwa [Units.inv_mul] at this
  have ht := J.nil 1 h1
  simp only [IsTopologicallyNilpotent, one_pow] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

section PClosed
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] (G : IntFGL A σ)
  (J' : TopNilIdeal A) {c : A} (hJ' : J'.I = Ideal.span {c})
  {h : σ → A} (hh : ∀ i, h i ∈ J'.I)
include hJ' hh

theorem delta_smul [IsDomain A] (hc : c ≠ 0) (a : A) (φ : MvPowerSeries σ A) :
    G.delta J' hJ' hh (a • φ) = a • G.delta J' hJ' hh φ := by
  refine (G.delta_eq_of_mul J' hJ' hh hc ?_).symm
  rw [map_smul, ← smul_sub, ← G.C_mul_delta J' hJ' hh, MvPowerSeries.smul_eq_C_mul,
    MvPowerSeries.smul_eq_C_mul]
  ring

/-- `δ` as an `A`-linear endomorphism of `A⟦U⟧`. -/
def deltaLin [IsDomain A] (hc : c ≠ 0) : Module.End A (MvPowerSeries σ A) where
  toFun := G.delta J' hJ' hh
  map_add' := G.delta_add J' hJ' hh hc
  map_smul' := G.delta_smul J' hJ' hh hc

theorem deltaLin_apply [IsDomain A] (hc : c ≠ 0) (φ : MvPowerSeries σ A) :
    G.deltaLin J' hJ' hh hc φ = G.delta J' hJ' hh φ := rfl

/-- `T_h = 1 + c • δ`. -/
theorem trans_toLinearMap [IsDomain A] (hc : c ≠ 0) :
    (G.trans J' hh).toLinearMap = 1 + c • G.deltaLin J' hJ' hh hc := by
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, deltaLin_apply]
  rw [MvPowerSeries.smul_eq_C_mul, G.C_mul_delta J' hJ' hh]
  ring

omit hJ' in
theorem trans_toLinearMap_pow (k : ℕ) :
    (G.trans J' hh).toLinearMap ^ k = (G.trans J' (G.nsmulPt J' h hh k).2).toLinearMap := by
  induction k with
  | zero =>
    rw [pow_zero, G.trans_congr J' _ (fun _ => J'.I.zero_mem)
      (rfl : (G.nsmulPt J' h hh 0).1 = 0), G.trans_zero]
    rfl
  | succ k ih =>
    rw [pow_succ', ih, ← G.trans_nsmulPt_succ J' h hh k]
    rfl

omit hJ' in
/-- `T_h ^ p = 1` when `[p] h = 0`. -/
theorem trans_toLinearMap_pow_eq_one {p : ℕ} (hord : (G.nsmulPt J' h hh p).1 = 0) :
    (G.trans J' hh).toLinearMap ^ p = 1 := by
  rw [G.trans_toLinearMap_pow, G.trans_congr J' _ (fun _ => J'.I.zero_mem) hord, G.trans_zero]
  rfl

/-- **The order-`p` identity for `δ`**: `c^(p-1) • δ^p φ = -(p • (δ φ + c • ψ))`. -/
theorem delta_pow_identity [IsDomain A] (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hord : (G.nsmulPt J' h hh p).1 = 0) (φ : MvPowerSeries σ A) :
    ∃ ψ, c ^ (p - 1) • (G.deltaLin J' hJ' hh hc ^ p) φ =
      -((p : A) • (G.deltaLin J' hJ' hh hc φ + c • ψ)) := by
  set Δ := G.deltaLin J' hJ' hh hc with hΔ
  have h1 : (c • Δ + 1) ^ p = 1 := by
    rw [add_comm, ← G.trans_toLinearMap J' hJ' hh hc, G.trans_toLinearMap_pow_eq_one J' hh hord]
  rw [(Commute.one_right (c • Δ)).add_pow] at h1
  have h2 := LinearMap.congr_fun h1 φ
  have hterm : ∀ m, ((c • Δ) ^ m * 1 ^ (p - m) *
      ((p.choose m : ℕ) : Module.End A (MvPowerSeries σ A)) : Module.End A (MvPowerSeries σ A)) φ =
      (c ^ m * (p.choose m : A)) • (Δ ^ m) φ := by
    intro m
    rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, smul_pow,
      LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul A, smul_smul, mul_comm]
  rw [LinearMap.sum_apply] at h2
  simp only [hterm, Module.End.one_apply] at h2
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ'] at h2
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
    Module.End.one_apply, Nat.choose_self, pow_one, Nat.choose_one_right, zero_add] at h2
  let b : ℕ → ℕ := fun m => (n + 2).choose (m + 2) / (n + 2)
  have hb : ∀ m ∈ Finset.range n, ((n + 2).choose (m + 1 + 1) : A) = ((n + 2 : ℕ) : A) * b m :=
    fun m hm => by
      have hm' := Finset.mem_range.mp hm
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))]
  refine ⟨∑ m ∈ Finset.range n, (c ^ m * (b m : A)) • (Δ ^ (m + 2)) φ, ?_⟩
  have hS : ∑ m ∈ Finset.range n, (c ^ (m + 1 + 1) * ((n + 2).choose (m + 1 + 1) : A)) •
      (Δ ^ (m + 1 + 1)) φ = c • (((n + 2 : ℕ) : A) • (c • ∑ m ∈ Finset.range n,
        (c ^ m * (b m : A)) • (Δ ^ (m + 2)) φ)) := by
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hb m hm, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [hS] at h2
  set S := ∑ m ∈ Finset.range n, (c ^ m * (b m : A)) • (Δ ^ (m + 2)) φ with hSdef
  have h2' : c ^ (n + 2) • (Δ ^ (n + 2)) φ =
      -((c * ((n + 2 : ℕ) : A)) • Δ φ + c • ((n + 2 : ℕ) : A) • c • S) := by
    rw [eq_neg_iff_add_eq_zero]
    have := congrArg (· - φ) h2
    simp only [sub_self] at this
    rw [← this]
    abel
  have h3 : c • (c ^ (n + 1) • (Δ ^ (n + 2)) φ) = c • -(((n + 2 : ℕ) : A) • (Δ φ + c • S)) := by
    rw [smul_smul, ← pow_succ']
    rw [h2', smul_neg, smul_add, smul_add, smul_smul c ((n + 2 : ℕ) : A) (Δ φ)]
  have e : n + 2 - 1 = n + 1 := by omega
  rw [e]
  ext d
  have h4 := congrArg (coeff d) h3
  simp only [coeff_smul, map_neg] at h4 ⊢
  exact mul_left_cancel₀ hc h4

/-- **Valuation bound for a point of order `p`**: if some `h_i = c`, then `c^(p-1) ∣ p`. -/
theorem pow_dvd_prime [IsDomain A] [ValuationRing A] [CharZero A] (hc : c ≠ 0) {p : ℕ}
    (hp : p.Prime) (hord : (G.nsmulPt J' h hh p).1 = 0) {i : σ} (hi : h i = c) :
    c ^ (p - 1) ∣ (p : A) := by
  have hcc : constantCoeff (G.delta J' hJ' hh (X i)) = 1 := by
    have := G.constantCoeff_delta_X J' hJ' hh i
    rw [hi] at this
    exact mul_left_cancel₀ hc (this.trans (mul_one c).symm)
  obtain ⟨ψ, hψ⟩ := G.delta_pow_identity J' hJ' hh hc hp hord (X i)
  obtain ⟨e, he | he⟩ := PreValuationRing.cond (c ^ (p - 1)) (p : A)
  · exact ⟨e, he.symm⟩
  · have hcm : c ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr
      (J'.not_isUnit (by rw [hJ']; exact Ideal.mem_span_singleton_self c))
    by_cases hu : IsUnit e
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨↑u⁻¹, by rw [← he, mul_assoc, Units.mul_inv, mul_one]⟩
    · exfalso
      have hem : e ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr hu
      have hp0 : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [← he, mul_smul] at hψ
      have h0 := congrArg (coeff 0) hψ
      simp only [coeff_smul, map_neg, map_add, coeff_zero_eq_constantCoeff_apply,
        deltaLin_apply, hcc] at h0
      have h5 := mul_left_cancel₀ hp0 (h0.trans (mul_neg _ _).symm)
      have h1 : (1 : A) = -(e * constantCoeff ((G.deltaLin J' hJ' hh hc ^ p) (X i))) -
          c * constantCoeff ψ := by linear_combination h5
      have hm : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
        rw [h1]
        exact Ideal.sub_mem _ (Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hem))
          (Ideal.mul_mem_right _ _ hcm)
      exact (IsLocalRing.mem_maximalIdeal 1).mp hm isUnit_one

/-- **p-closedness**: with `c^(p-1) λ = p`, `δ^p φ = -(λ • (δ φ + c • ψ))`; modulo `c`,
`δ^p = -λ δ`. -/
theorem delta_pClosed [IsDomain A] (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hord : (G.nsmulPt J' h hh p).1 = 0) {lam : A} (hlam : c ^ (p - 1) * lam = p)
    (φ : MvPowerSeries σ A) :
    ∃ ψ, (G.deltaLin J' hJ' hh hc ^ p) φ =
      -(lam • (G.deltaLin J' hJ' hh hc φ + c • ψ)) := by
  obtain ⟨ψ, hψ⟩ := G.delta_pow_identity J' hJ' hh hc hp hord φ
  refine ⟨ψ, ?_⟩
  rw [← hlam, mul_smul, ← smul_neg] at hψ
  ext d
  have h4 := congrArg (coeff d) hψ
  simp only [coeff_smul] at h4 ⊢
  exact mul_left_cancel₀ (pow_ne_zero _ hc) h4

end IntFGL

end PClosed

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
