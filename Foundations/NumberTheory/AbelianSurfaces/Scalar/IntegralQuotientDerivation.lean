/- Ravel Project, various models
**The difference derivation of a cyclic translation** (step (b)2, construction of `W_j`).

For a point `h` all of whose coordinates lie in a closed principal ideal `(c)`, `c ≠ 0`, of a
domain `A`:
* `IntFGL.trans_sub_mem_span`: `T_h φ - φ ∈ c · A⟦U⟧`.
* `IntFGL.delta`: `δ φ = (T_h φ - φ) / c`, with `C_mul_delta`, uniqueness `delta_eq_of_mul`,
  additivity, `delta_C = 0`, and the twisted Leibniz rule `delta_mul`:
  `δ(φψ) = δ φ · T_h ψ + φ · δ ψ` — modulo `𝔪 · A⟦U⟧` a `k`-derivation of `k⟦U⟧`.
* `IntFGL.aeval_zero_left`: `F(0, t) = t`; hence `constantCoeff_delta_X`:
  `c · δ(U_i)(0) = h_i` (so `δ(U_1)(0) = 1`, `δ(U_j)(0) = 0` when `h = (c, 0, …, 0)`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientNorm
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Filter Topology

section Derivation
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] (G : IntFGL A σ) (J : TopNilIdeal A)

/-- **Unit law at points**: `F(0, t) = t`. -/
theorem aeval_zero_left {t : σ → A} (ht : HasEval (Sum.elim (0 : σ → A) t)) (htt : HasEval t)
    (i : σ) : aeval ht (G.F i) = t i := by
  let ε : MvPowerSeries (σ ⊕ σ) A →ₐ[A] A :=
    (aeval htt).comp (killCompl (R := A) (Function.Embedding.inr : σ ↪ σ ⊕ σ))
  have hε : Continuous ε := (continuous_aeval htt).comp (continuous_killCompl _)
  have hu := aeval_unique (ε := ε) hε
  have hpt : (fun k => ε (X k)) = Sum.elim (0 : σ → A) t := by
    funext k
    rcases k with k | k
    · change aeval htt (killCompl _ (X (Sum.inl k))) = 0
      rw [killCompl_X_eq_zero (by simp), map_zero]
    · change aeval htt (killCompl _ (X ((Function.Embedding.inr : σ ↪ σ ⊕ σ) k))) = t k
      rw [killCompl_X, aeval_X']
  rw [← aeval_congr (HasEval.X.map hε) ht hpt, hu]
  change aeval htt (killCompl _ (G.F i)) = t i
  rw [G.unitR, aeval_X']

/-- `constantCoeff (F(U, t)) = t`. -/
theorem constantCoeff_transSeries_eq {t : σ → A} (ht : ∀ i, t i ∈ J.I) (i : σ) :
    constantCoeff (G.transSeries J ht i) = t i := by
  let cc : MvPowerSeries σ A →ₐ[A] A :=
    { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
  have hcc : Continuous cc := (uniformContinuous_coeff A 0).continuous.congr fun f => by
    change coeff 0 f = constantCoeff f; exact coeff_zero_eq_constantCoeff_apply f
  have h := DFunLike.congr_fun (comp_aeval (hasEval_transPt J ht) hcc) (G.F i)
  change cc (G.transSeries J ht i) = _ at h
  change cc (G.transSeries J ht i) = t i
  rw [h]
  have hpt : (fun k => cc (transPt t k)) = Sum.elim (0 : σ → A) t := by
    funext k
    rcases k with k | k
    · exact constantCoeff_X k
    · exact constantCoeff_C (t k)
  rw [aeval_congr _ (hasEval_pt J (elim_mem J (fun _ => J.I.zero_mem) ht)) hpt]
  exact G.aeval_zero_left (hasEval_pt J (elim_mem J (fun _ => J.I.zero_mem) ht))
    (hasEval_pt J ht) i

variable (J' : TopNilIdeal A) {c : A} (hJ' : J'.I = Ideal.span {c})
  {h : σ → A} (hh : ∀ i, h i ∈ J'.I)
include hJ' hh

/-- **Divisibility**: `T_h φ - φ ∈ c · A⟦U⟧` coefficientwise. -/
theorem trans_sub_mem_span (φ : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    ∃ a : A, a * c = coeff d (G.trans J' hh φ - φ) := by
  have := G.trans_sub_mem J' hh φ d
  rw [hJ'] at this
  exact Ideal.mem_span_singleton'.mp this

/-- **The difference operator** `δ φ = (T_h φ - φ) / c`. -/
def delta (φ : MvPowerSeries σ A) : MvPowerSeries σ A := fun d =>
  (G.trans_sub_mem_span J' hJ' hh φ d).choose

theorem C_mul_delta (φ : MvPowerSeries σ A) :
    C c * G.delta J' hJ' hh φ = G.trans J' hh φ - φ := by
  ext d
  rw [coeff_C_mul, mul_comm]
  exact (G.trans_sub_mem_span J' hJ' hh φ d).choose_spec

theorem delta_eq_of_mul [IsDomain A] (hc : c ≠ 0) {φ ψ : MvPowerSeries σ A}
    (hψ : C c * ψ = G.trans J' hh φ - φ) : ψ = G.delta J' hJ' hh φ := by
  ext d
  have h1 := congrArg (coeff d) (hψ.trans (G.C_mul_delta J' hJ' hh φ).symm)
  rw [coeff_C_mul, coeff_C_mul] at h1
  exact mul_left_cancel₀ hc h1

theorem delta_add [IsDomain A] (hc : c ≠ 0) (φ ψ : MvPowerSeries σ A) :
    G.delta J' hJ' hh (φ + ψ) = G.delta J' hJ' hh φ + G.delta J' hJ' hh ψ := by
  refine (G.delta_eq_of_mul J' hJ' hh hc ?_).symm
  rw [mul_add, G.C_mul_delta, G.C_mul_delta, map_add]; ring

theorem delta_C [IsDomain A] (hc : c ≠ 0) (a : A) : G.delta J' hJ' hh (C a) = 0 := by
  refine (G.delta_eq_of_mul J' hJ' hh hc ?_).symm
  rw [mul_zero, G.trans_C, sub_self]

/-- **Twisted Leibniz rule**: `δ(φψ) = δ φ · T_h ψ + φ · δ ψ`. -/
theorem delta_mul [IsDomain A] (hc : c ≠ 0) (φ ψ : MvPowerSeries σ A) :
    G.delta J' hJ' hh (φ * ψ) =
      G.delta J' hJ' hh φ * G.trans J' hh ψ + φ * G.delta J' hJ' hh ψ := by
  refine (G.delta_eq_of_mul J' hJ' hh hc ?_).symm
  rw [mul_add, ← mul_assoc, G.C_mul_delta, mul_left_comm, G.C_mul_delta, map_mul]; ring

/-- **The twist is trivial modulo `I · A⟦U⟧`**: `δ(φψ) ≡ δ φ · ψ + φ · δ ψ`. -/
theorem delta_mul_sub_mem [IsDomain A] (hc : c ≠ 0) (φ ψ : MvPowerSeries σ A) :
    G.delta J' hJ' hh (φ * ψ) - (G.delta J' hJ' hh φ * ψ + φ * G.delta J' hJ' hh ψ) ∈
      coeffIdeal (σ := σ) J'.I := by
  rw [G.delta_mul J' hJ' hh hc, add_sub_add_right_eq_sub, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (G.trans_sub_mem J' hh ψ)

/-- **Initial values**: `c · δ(U_i)(0) = h_i`. -/
theorem constantCoeff_delta_X (i : σ) :
    c * constantCoeff (G.delta J' hJ' hh (X i)) = h i := by
  have h1 := congrArg constantCoeff (G.C_mul_delta J' hJ' hh (X i))
  rw [map_mul, constantCoeff_C, map_sub, G.trans_X, constantCoeff_X, sub_zero,
    G.constantCoeff_transSeries_eq J' hh i] at h1
  exact h1

end IntFGL

end Derivation

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
