import Foundations.Substitutions.WilsonTick.RavelContinuumTime
import Foundations.Substitutions.WilsonTick.RavelSpectralCount
import Foundations.Substitutions.WilsonTick.RavelSpectralMeasure

/-!
# One continuum Källén–Lehmann measure per vector

Along the dyadic OS tower the embeddings are isometric and intertwine `T_m` with `T_{m+1}²`.
Hence the spectral measure at level `m` is the pushforward of the level-`m+1` measure under
`y ↦ y²` (moments determine finite measures on `[-1,1]`, by Weierstrass). Squaring doubles the
energy exactly when the mesh halves, so every level defines **the same** energy measure:

* `measure_eq_of_moments`: moment uniqueness on `[-1,1]`.
* `energy_consistent`: `ν(level m, mesh a) = ν(level m+1, mesh a/2)`.
* `tower_energy`: the level-`k` energy measure of the embedded vector is the level-0 one.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

noncomputable section

/-! ## Moment uniqueness -/

theorem integral_poly_eq {μ ν : Measure Sym1} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂μ = ∫ x, (x : ℝ) ^ n ∂ν) (p : Polynomial ℝ) :
    ∫ x, p.eval (x : ℝ) ∂μ = ∫ x, p.eval (x : ℝ) ∂ν := by
  have hint : ∀ (ρ : Measure Sym1) [IsFiniteMeasure ρ] (n : ℕ),
      Integrable (fun x : Sym1 => p.coeff n * (x : ℝ) ^ n) ρ := fun ρ _ n =>
    (continuous_const.mul (continuous_subtype_val.pow n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finset_sum _ fun n _ => hint μ n, integral_finset_sum _ fun n _ => hint ν n]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, integral_const_mul, h n]

/-- **Moments determine finite measures on `[-1,1]`.** -/
theorem measure_eq_of_moments {μ ν : Measure Sym1} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂μ = ∫ x, (x : ℝ) ^ n ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  set F : C(Sym1, ℝ) := f.toContinuousMap
  have key : ∀ ε > 0, |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ε * (μ.real univ + ν.real univ) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 F ε hε
    have hpt : ∀ x : Sym1, |p.eval (x : ℝ) - f x| ≤ ε := fun x => by
      have := (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc (-1 : ℝ) 1) - F) x).trans
        hp.le
      simpa [F, Real.norm_eq_abs] using this
    have hfi : ∀ (ρ : Measure Sym1) [IsFiniteMeasure ρ], Integrable (fun x => f x) ρ := fun ρ _ =>
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpi : ∀ (ρ : Measure Sym1) [IsFiniteMeasure ρ], Integrable (fun x : Sym1 => p.eval (x : ℝ)) ρ :=
      fun ρ _ => (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hbd : ∀ (ρ : Measure Sym1) [IsFiniteMeasure ρ],
        |∫ x, p.eval (x : ℝ) ∂ρ - ∫ x, f x ∂ρ| ≤ ε * ρ.real univ := fun ρ _ => by
      rw [← integral_sub (hpi ρ) (hfi ρ)]
      have := norm_integral_le_of_norm_le_const (μ := ρ) (C := ε)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hpt x)
      rw [Real.norm_eq_abs] at this
      linarith [this, mul_comm ε (ρ.real univ)]
    have e := integral_poly_eq h p
    have h1 := hbd μ
    have h2 := hbd ν
    rw [e] at h1
    calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
        = |(∫ x, p.eval (x : ℝ) ∂ν - ∫ x, f x ∂ν) - (∫ x, p.eval (x : ℝ) ∂ν - ∫ x, f x ∂μ)| := by
          ring_nf
      _ ≤ |∫ x, p.eval (x : ℝ) ∂ν - ∫ x, f x ∂ν| + |∫ x, p.eval (x : ℝ) ∂ν - ∫ x, f x ∂μ| :=
          abs_sub _ _
      _ ≤ ε * ν.real univ + ε * μ.real univ := add_le_add h2 h1
      _ = ε * (μ.real univ + ν.real univ) := by ring
  by_contra hne
  have hpos : 0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set C := μ.real univ + ν.real univ + 1
  have hC : 0 < C := by positivity
  have := key (|∫ x, f x ∂μ - ∫ x, f x ∂ν| / (2 * C)) (by positivity)
  have h3 : |∫ x, f x ∂μ - ∫ x, f x ∂ν| / (2 * C) * (μ.real univ + ν.real univ) <
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [measureReal_nonneg (μ := μ) (s := univ), measureReal_nonneg (μ := ν) (s := univ)]
  linarith

/-! ## Squaring and energies -/

/-- `y ↦ y²` on `[-1,1]`. -/
def sqS (y : Sym1) : Sym1 :=
  ⟨(y : ℝ) ^ 2, by
    constructor
    · nlinarith [sq_nonneg (y : ℝ)]
    · have := y.2; nlinarith [this.1, this.2]⟩

theorem sqS_continuous : Continuous sqS :=
  (continuous_subtype_val.pow 2).subtype_mk _

theorem energyMeasure_sq {a : ℝ} (ha : 0 < a) (μ : Measure Sym1) :
    energyMeasure a (μ.map sqS) = energyMeasure (a / 2) μ := by
  unfold energyMeasure
  have hS : MeasurableSet {x : Sym1 | (x : ℝ) ≠ 0} :=
    (measurableSet_singleton (0:ℝ)).compl.preimage continuous_subtype_val.measurable
  rw [Measure.restrict_map sqS_continuous.measurable hS,
    Measure.map_map (energyOf_measurable a) sqS_continuous.measurable]
  have hpre : sqS ⁻¹' {x : Sym1 | (x : ℝ) ≠ 0} = {x : Sym1 | (x : ℝ) ≠ 0} := by
    ext y; simp [sqS]
  rw [hpre]
  congr 1
  funext y
  simp only [Function.comp_apply, energyOf, sqS]
  rw [abs_pow, Real.log_pow]
  field_simp
  ring

/-! ## The tower -/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : ℕ → OSSystem X) (K : ∀ m, OSLink (S m) (S (m + 1)))

theorem embedOp_inner (m : ℕ) (x y : OSHilbertG (S m)) :
    ⟪embedOp (K m) x, embedOp (K m) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let L : OSHilbertG (S m) →ₗᵢ[ℂ] OSHilbertG (S (m + 1)) :=
    ⟨(embedOp (K m)).toLinearMap, fun z => embedOp_norm (K m) z⟩
  exact L.inner_map_map x y

/-- The spectral measure of a vector at level `m`. -/
def levelMeasure (m : ℕ) (x : OSHilbertG (S m)) : Measure Sym1 :=
  specMeasure (transferOp (S m)) (transferOp_selfAdjoint S m) (transferOp_norm_le S m) x

instance (m : ℕ) (x : OSHilbertG (S m)) : IsFiniteMeasure (levelMeasure S m x) := by
  unfold levelMeasure specMeasure
  infer_instance

theorem levelMeasure_moments (m : ℕ) (x : OSHilbertG (S m)) (n : ℕ) :
    ∫ y, (y : ℝ) ^ n ∂(levelMeasure S m x) = RCLike.re ⟪x, (transferOp (S m) ^ n) x⟫_ℂ :=
  specMeasure_moments _ _ _ x n

/-- **Squaring relation between consecutive levels.** -/
theorem levelMeasure_step (m : ℕ) (x : OSHilbertG (S m)) :
    levelMeasure S m x = (levelMeasure S (m + 1) (embedOp (K m) x)).map sqS := by
  haveI : IsFiniteMeasure ((levelMeasure S (m + 1) (embedOp (K m) x)).map sqS) :=
    Measure.isFiniteMeasure_map _ _
  refine measure_eq_of_moments fun n => ?_
  rw [integral_map sqS_continuous.measurable.aemeasurable
    (by fun_prop : Continuous fun y : Sym1 => (y : ℝ) ^ n).aestronglyMeasurable]
  simp only [sqS]
  simp_rw [← pow_mul]
  rw [levelMeasure_moments, levelMeasure_moments, pow_mul, sq,
    ← embedOp_transfer_pow S K m n x, embedOp_inner]

/-- **Energy consistency across one refinement.** -/
theorem energy_consistent {a : ℝ} (ha : 0 < a) (m : ℕ) (x : OSHilbertG (S m)) :
    energyMeasure a (levelMeasure S m x) =
      energyMeasure (a / 2) (levelMeasure S (m + 1) (embedOp (K m) x)) := by
  rw [levelMeasure_step S K m x, energyMeasure_sq ha]

/-- **One continuum energy measure per vector.** -/
theorem tower_energy {a : ℝ} (ha : 0 < a) (k : ℕ) (G : OSHilbertG (S 0)) :
    energyMeasure (a / 2 ^ k) (levelMeasure S k (towerEmbed S K k G)) =
      energyMeasure a (levelMeasure S 0 G) := by
  induction k with
  | zero => simp [towerEmbed]
  | succ k ih =>
    rw [← ih, energy_consistent S K (by positivity) k,
      show a / 2 ^ (k + 1) = a / 2 ^ k / 2 by rw [pow_succ]; ring]
    rfl

/-- The continuum Källén–Lehmann measure of a level-0 vector (base mesh `a`). -/
def klMeasure (a : ℝ) (G : OSHilbertG (S 0)) : Measure ℝ := energyMeasure a (levelMeasure S 0 G)

instance (a : ℝ) (G : OSHilbertG (S 0)) : IsFiniteMeasure (klMeasure S a G) := by
  unfold klMeasure energyMeasure
  infer_instance

/-- **The continuum two-point function at every dyadic time** is the Laplace transform of the one
measure `klMeasure`: at level `k`, `n` steps of `T_k²` is physical time `2n · a / 2^k`. -/
theorem continuum_two_point {a : ℝ} (ha : 0 < a) (G : OSHilbertG (S 0)) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    RCLike.re ⟪towerEmbed S K k G, (transferOp (S k) ^ (2 * n)) (towerEmbed S K k G)⟫_ℂ =
      ∫ E, Real.exp (-(2 * n * (a / 2 ^ k)) * E) ∂(klMeasure S a G) := by
  rw [two_point_energy _ _ _ _ (by positivity : (0:ℝ) < a / 2 ^ k) hn]
  unfold klMeasure
  rw [← tower_energy S K ha k G]
  rfl

/-- **Trace law from the counting law of the continuum Källén–Lehmann measure.** -/
theorem kl_trace_law {a : ℝ} (G : OSHilbertG (S 0)) {A : ℝ}
    (hcount : Tendsto (fun t => (klMeasure S a G (Ioo 0 t)).toReal * Real.log t ^ 2 / t ^ 8)
      atTop (𝓝 A)) :
    Tendsto (fun r : ℝ => r ^ 8 * Real.log r⁻¹ ^ 2 *
        (∫⁻ E in Ioi 0, ENNReal.ofReal (Real.exp (-r * E)) ∂(klMeasure S a G)).toReal) (𝓝[>] 0)
      (𝓝 (40320 * A)) := by
  have h := stieltjes_log_law 8 (klMeasure S a G) (by norm_num) hcount
  simpa [Nat.factorial] using h

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.tower_energy
#print axioms Foundations.Substitutions.WilsonTick.continuum_two_point
#print axioms Foundations.Substitutions.WilsonTick.kl_trace_law
