import Mathlib

/-!
# Uniform contraction on balls from pointwise contraction and equicontinuity
-/

namespace Foundations.Substitutions.Geometry

open Filter Topology

/-- Pointwise contraction plus a uniform Lipschitz bound is uniform contraction on every ball
of a proper normed group. -/
theorem uniform_of_pointwise {G : Type*} [NormedAddCommGroup G] [ProperSpace G]
    (F : ℕ → G → G) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ k x y, ‖F k x - F k y‖ ≤ L * ‖x - y‖)
    (hpt : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 0)) (r δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ z : G, ‖z‖ ≤ r → ‖F k z‖ < δ := by
  have hK0 : IsCompact (Metric.closedBall (0 : G) r) := isCompact_closedBall _ _
  have hε : 0 < δ / (2 * L) := by positivity
  obtain ⟨t, htK, htfin, hcov⟩ := hK0.finite_cover_balls hε
  have hev : ∀ x ∈ t, ∀ᶠ k in atTop, ‖F k x‖ < δ / 2 := by
    intro x _
    have := (hpt x).eventually (Metric.ball_mem_nhds (0 : G) (show 0 < δ / 2 by positivity))
    filter_upwards [this] with k hk
    simpa using hk
  have hall : ∀ᶠ k in atTop, ∀ x ∈ t, ‖F k x‖ < δ / 2 :=
    (Filter.eventually_all_finite htfin).2 hev
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hall
  refine ⟨K, fun k hk z hz => ?_⟩
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.1 (hcov (by simpa using hz))
  have h1 : ‖z - x‖ < δ / (2 * L) := by rw [← dist_eq_norm]; exact hzx
  have h2 : ‖F k z - F k x‖ ≤ L * ‖z - x‖ := hlip k z x
  have h3 : L * ‖z - x‖ < δ / 2 := by
    calc L * ‖z - x‖ < L * (δ / (2 * L)) := by gcongr
      _ = δ / 2 := by field_simp
  calc ‖F k z‖ = ‖(F k z - F k x) + F k x‖ := by congr 1; abel
    _ ≤ ‖F k z - F k x‖ + ‖F k x‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := by have := hK k hk x hxt; linarith
    _ = δ := by ring

/-- Iterates of a linear map of a finite-dimensional real space that tend to `0` pointwise are
uniformly Lipschitz. -/
theorem exists_lipschitz_of_pointwise_findim {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V)
    (hpt : ∀ x, Tendsto (fun k => (⇑f)^[k] x) atTop (𝓝 0)) :
    ∃ L : ℝ, 0 < L ∧ ∀ k x y, ‖(⇑f)^[k] x - (⇑f)^[k] y‖ ≤ L * ‖x - y‖ := by
  let g : ℕ → V →L[ℝ] V := fun k => LinearMap.toContinuousLinearMap (f ^ k)
  have hgk : ∀ k x, g k x = (⇑f)^[k] x := by
    intro k x
    simp only [g, LinearMap.coe_toContinuousLinearMap', Module.End.pow_apply]
  have hb : ∀ x, ∃ C, ∀ k, ‖g k x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hpt x)).exists_norm_le
    exact ⟨C, fun k => by rw [hgk]; exact hC _ ⟨k, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun k x y => ?_⟩
  have := (g k).le_opNorm (x - y)
  rw [map_sub, hgk, hgk] at this
  calc ‖(⇑f)^[k] x - (⇑f)^[k] y‖ ≤ ‖g k‖ * ‖x - y‖ := this
    _ ≤ max C 1 * ‖x - y‖ := by
      gcongr
      exact (hC k).trans (le_max_left _ _)

end Foundations.Substitutions.Geometry
