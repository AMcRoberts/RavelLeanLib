/- Ravel Project, various models
**The reduced trace** of a cyclic translation of order `p` (invariants for step (b)2).

With `T = 1 + c • δ`, `T^p = 1`, `c^(p-1) λ = p`:
* `IntFGL.redTrace`: `τ = δ^(p-1) + λ • ∑_{m < p-1} ((p choose (m+1))/p) c^m δ^m`, so that
  `c^(p-1) τ = ∑_{k<p} T^k` (the trace of `⟨T⟩`).
* `IntFGL.delta_redTrace`: `δ ∘ τ = 0`; `IntFGL.trans_redTrace`: `T (τ φ) = τ φ`.
* `IntFGL.redTrace_apply_eq`: `τ φ = δ^(p-1) φ + λ • φ + c • ψ`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientPClosed
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Filter Topology

section Trace
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] (G : IntFGL A σ)
  (J' : TopNilIdeal A) {c : A} (hJ' : J'.I = Ideal.span {c})
  {h : σ → A} (hh : ∀ i, h i ∈ J'.I)
include hJ' hh

/-- **The reduced trace** `τ = (∑_{k<p} T^k) / c^(p-1)`. -/
def redTrace [IsDomain A] (hc : c ≠ 0) (p : ℕ) (lam : A) : Module.End A (MvPowerSeries σ A) :=
  G.deltaLin J' hJ' hh hc ^ (p - 1) + lam • ∑ m ∈ Finset.range (p - 1),
    (c ^ m * ((p.choose (m + 1) / p : ℕ) : A)) • G.deltaLin J' hJ' hh hc ^ m

/-- **`τ` lands in the invariants of `δ`.** -/
theorem delta_redTrace [IsDomain A] (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hord : (G.nsmulPt J' h hh p).1 = 0) {lam : A} (hlam : c ^ (p - 1) * lam = p) :
    G.deltaLin J' hJ' hh hc * G.redTrace J' hJ' hh hc p lam = 0 := by
  set Δ := G.deltaLin J' hJ' hh hc with hΔ
  have h1 : (c • Δ + 1) ^ p = 1 := by
    rw [add_comm, ← G.trans_toLinearMap J' hJ' hh hc, G.trans_toLinearMap_pow_eq_one J' hh hord]
  rw [(Commute.one_right (c • Δ)).add_pow] at h1
  have hterm : ∀ m, ((c • Δ) ^ m * 1 ^ (p - m) *
      ((p.choose m : ℕ) : Module.End A (MvPowerSeries σ A)) : Module.End A (MvPowerSeries σ A)) =
      (c ^ m * (p.choose m : A)) • Δ ^ m := by
    intro m
    rw [one_pow, mul_one, smul_pow, smul_mul_assoc, ← Nat.cast_comm, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul A, smul_smul]
  simp only [hterm] at h1
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e : n + 2 - 1 = n + 1 := by omega
  rw [e] at hlam
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h1
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
    Nat.choose_self] at h1
  have hb : ∀ m ∈ Finset.range (n + 1),
      ((n + 2).choose (m + 1) : A) = ((n + 2 : ℕ) : A) * (((n + 2).choose (m + 1) / (n + 2) : ℕ) : A) :=
    fun m hm => by
      have hm' := Finset.mem_range.mp hm
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))]
  have key : c ^ (n + 2) • (Δ * G.redTrace J' hJ' hh hc (n + 2) lam) = 0 := by
    unfold redTrace
    rw [e, ← hΔ, mul_add, mul_smul_comm, Finset.mul_sum, smul_add, smul_smul]
    have hsum : (c ^ (n + 2) * lam) • ∑ m ∈ Finset.range (n + 1),
        Δ * ((c ^ m * (((n + 2).choose (m + 1) / (n + 2) : ℕ) : A)) • Δ ^ m) =
        ∑ m ∈ Finset.range (n + 1), (c ^ (m + 1) * ((n + 2).choose (m + 1) : A)) • Δ ^ (m + 1) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mul_smul_comm, ← pow_succ', smul_smul, hb m hm]
      congr 1
      calc c ^ (n + 2) * lam * (c ^ m * (((n + 2).choose (m + 1) / (n + 2) : ℕ) : A))
          = c * (c ^ (n + 1) * lam) * (c ^ m * (((n + 2).choose (m + 1) / (n + 2) : ℕ) : A)) := by
            ring
        _ = _ := by rw [hlam]; push_cast; ring
    rw [hsum, ← pow_succ']
    have := congrArg (· - (1 : Module.End A (MvPowerSeries σ A))) h1
    simp only [sub_self] at this
    rw [← this]
    abel
  refine LinearMap.ext fun φ => ?_
  have h4 := LinearMap.congr_fun key φ
  rw [LinearMap.smul_apply, LinearMap.zero_apply] at h4
  rw [LinearMap.zero_apply]
  ext d
  have h5 := congrArg (coeff d) h4
  rw [coeff_smul, map_zero] at h5
  rw [map_zero]
  exact (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hc)

/-- **`τ φ` is invariant** under `T_h`. -/
theorem trans_redTrace [IsDomain A] (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hord : (G.nsmulPt J' h hh p).1 = 0) {lam : A} (hlam : c ^ (p - 1) * lam = p)
    (φ : MvPowerSeries σ A) :
    G.trans J' hh (G.redTrace J' hJ' hh hc p lam φ) = G.redTrace J' hJ' hh hc p lam φ := by
  have h1 := LinearMap.congr_fun (G.trans_toLinearMap J' hJ' hh hc)
    (G.redTrace J' hJ' hh hc p lam φ)
  have h2 := LinearMap.congr_fun (G.delta_redTrace J' hJ' hh hc hp hord hlam) φ
  rw [Module.End.mul_apply, LinearMap.zero_apply] at h2
  rw [AlgHom.toLinearMap_apply] at h1
  rw [h1, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, h2, smul_zero,
    add_zero]

/-- **`τ φ ≡ δ^(p-1) φ + λ φ` modulo `c`.** -/
theorem redTrace_apply_eq [IsDomain A] (hc : c ≠ 0) {p : ℕ} (hp : p.Prime) (lam : A)
    (φ : MvPowerSeries σ A) :
    ∃ ψ, G.redTrace J' hJ' hh hc p lam φ =
      (G.deltaLin J' hJ' hh hc ^ (p - 1)) φ + lam • φ + c • ψ := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e : n + 2 - 1 = n + 1 := by omega
  refine ⟨lam • ∑ m ∈ Finset.range n, (c ^ m * (((n + 2).choose (m + 1 + 1) / (n + 2) : ℕ) : A)) •
    (G.deltaLin J' hJ' hh hc ^ (m + 1)) φ, ?_⟩
  unfold redTrace
  rw [e, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_range_succ',
    add_assoc]
  congr 1
  simp only [pow_zero, one_mul, zero_add, Nat.choose_one_right,
    Nat.div_self (show 0 < n + 2 by omega), Nat.cast_one, LinearMap.smul_apply,
    Module.End.one_apply, one_smul]
  rw [smul_add, add_comm, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

end IntFGL

end Trace

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
