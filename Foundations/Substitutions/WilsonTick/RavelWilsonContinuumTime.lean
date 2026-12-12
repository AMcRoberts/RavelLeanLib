import Foundations.Substitutions.WilsonTick.RavelWilsonContinuumOS
import Foundations.Substitutions.WilsonTick.RavelSolenoidTower
import Foundations.Substitutions.WilsonTick.RavelContinuumTime

/-!
# The Wilson continuum OS tower with continuous time

From the public Wilson laws alone: one subsequence of meshes and one of volumes, consistent
infinite-volume continuum measures `ρ m`, an OS system at every level, refinement links between
consecutive levels (isometric OS embeddings, one coarse step = two fine steps), and time continuity:
on the physical space `closure (range T₀)` the time step `2⁻ᵏ` tends strongly to the identity.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology

noncomputable section

/-- The conclusion for any tower. -/
theorem tower_package {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (S : ℕ → OSSystem X) (K : ∀ m, OSLink (S m) (S (m + 1))) :
    (∀ m, IsSelfAdjoint (transferOp (S m)) ∧ ‖transferOp (S m)‖ ≤ 1) ∧
      ∀ v ∈ closure (Set.range (transferOp (S 0))),
        Tendsto (fun k => ‖(transferOp (S (k + 1)) * transferOp (S (k + 1)))
          (towerEmbed S K (k + 1) v) - towerEmbed S K (k + 1) v‖) atTop (𝓝 0) :=
  ⟨fun m => ⟨transferOp_selfAdjoint S m, transferOp_norm_le S m⟩,
    fun _ hv => continuum_time_continuity S K hv⟩

set_option maxHeartbeats 4000000 in
/-- **The Wilson continuum OS tower, with continuous time.** -/
theorem wilson_continuum_time_of (g : GaugeGroup) (h₀ : ℕ → ℕ) (L₀ : ℕ → ℕ+)
    (hL₀ : ∀ p, (L₀ p : ℕ) = 2 * h₀ p) (hh₀ : ∀ p, 0 < h₀ p)
    (hgrow : Tendsto h₀ atTop atTop) (β : ℕ → ℕ → ℝ) (hβ : ∀ p M, 0 ≤ β p M)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ (S : ℕ → OSSystem (ZConf g)) (K : ∀ m, OSLink (S m) (S (m + 1))),
      (∀ m, IsSelfAdjoint (transferOp (S m)) ∧ ‖transferOp (S m)‖ ≤ 1) ∧
      ∀ v ∈ closure (Set.range (transferOp (S 0))),
        Tendsto (fun k => ‖(transferOp (S (k + 1)) * transferOp (S (k + 1)))
          (towerEmbed S K (k + 1) v) - towerEmbed S K (k + 1) v‖) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, ν, hlim, hcons⟩ :=
    towers_limit (fun p => dyadicWilsonTower g (L₀ p) (β p)) haar
  obtain ⟨ψ, hψ, ρ, hρ, hρcons⟩ := infinite_solenoid ν hcons
  exact ⟨_, _, tower_package
    (fun m => infiniteOS hL₀ hgrow ν
      (fun p m G hG hloc => solenoid_reflection_positive (hL₀ p) (hh₀ p) (β p) (hβ p) haar hφ
        (hlim p) m hG hloc)
      (fun p m => (solenoid_reflConf_invariant (hL₀ p) (hh₀ p) (β p) haar hφ (hlim p) m).map_eq)
      (fun p m y => solenoid_shift_invariant (β p) haar hφ (hlim p) m y) hψ hρ m)
    (fun m => solenoidLink hL₀ hgrow ν
      (fun p m G hG hloc => solenoid_reflection_positive (hL₀ p) (hh₀ p) (β p) (hβ p) haar hφ
        (hlim p) m hG hloc)
      (fun p m => (solenoid_reflConf_invariant (hL₀ p) (hh₀ p) (β p) haar hφ (hlim p) m).map_eq)
      (fun p m y => solenoid_shift_invariant (β p) haar hφ (hlim p) m y) hψ hρ hρcons m)⟩

/-- **The Wilson continuum OS tower, with continuous time.** -/
theorem wilson_continuum_time (g : GaugeGroup) (h₀ : ℕ → ℕ) (hh₀ : ∀ p, 0 < h₀ p)
    (hgrow : Tendsto h₀ atTop atTop) (β : ℕ → ℕ → ℝ) (hβ : ∀ p M, 0 ≤ β p M)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ (S : ℕ → OSSystem (ZConf g)) (K : ∀ m, OSLink (S m) (S (m + 1))),
      (∀ m, IsSelfAdjoint (transferOp (S m)) ∧ ‖transferOp (S m)‖ ≤ 1) ∧
      ∀ v ∈ closure (Set.range (transferOp (S 0))),
        Tendsto (fun k => ‖(transferOp (S (k + 1)) * transferOp (S (k + 1)))
          (towerEmbed S K (k + 1) v) - towerEmbed S K (k + 1) v‖) atTop (𝓝 0) :=
  wilson_continuum_time_of g h₀ (torusBase h₀ hh₀) (fun _ => rfl) hh₀ hgrow β hβ haar

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilson_continuum_time
