import ChallengeSpec
import Foundations.Substitutions.WilsonTick.RavelExpChart

/-!
# The key lemma for a gauge group

The matrices of `g.image` form a closed set closed under powers and inverses, so limit directions
of logarithms of group elements near the identity lie in `g.lieAlgebra` (via `generates`).
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable (g : GaugeGroup)

/-- The matrices of the gauge group. -/
def groupMats : Set (MatC g.n) := Set.range fun u : g.image => (u.1 : MatC g.n)

theorem groupMats_closed : IsClosed (groupMats g) := by
  have h1 : IsClosed (Matrix.unitaryGroup (Fin (g.n + 1)) ℂ : Set (MatC g.n)) := isClosed_unitary
  have e1 := h1.isClosedEmbedding_subtypeVal
  have e2 := g.imageClosed.isClosedEmbedding_subtypeVal
  have := (e1.comp e2).isClosed_range
  exact this

theorem groupMats_pow : ∀ U ∈ groupMats g, ∀ n : ℕ, U ^ n ∈ groupMats g := by
  rintro _ ⟨u, rfl⟩ n
  exact ⟨u ^ n, by simp⟩

theorem groupMats_inv : ∀ U ∈ groupMats g, U⁻¹ ∈ groupMats g := by
  rintro _ ⟨u, rfl⟩
  refine ⟨u⁻¹, ?_⟩
  symm
  apply Matrix.inv_eq_left_inv
  have := congrArg (fun v : g.image => (v.1 : MatC g.n)) (inv_mul_cancel u)
  simpa using this

/-- **Limit directions of group logarithms lie in the Lie algebra.** -/
theorem mem_lieAlgebra_of_limit_direction {Xs : ℕ → MatC g.n}
    (hmem : ∀ k, NormedSpace.exp (Xs k) ∈ groupMats g) (hne : ∀ k, Xs k ≠ 0)
    (h0 : Filter.Tendsto Xs Filter.atTop (nhds 0)) {X : MatC g.n}
    (hdir : Filter.Tendsto (fun k => ‖Xs k‖⁻¹ • Xs k) Filter.atTop (nhds X)) :
    X ∈ g.lieAlgebra :=
  (g.generates X).mpr fun t =>
    exp_mem_of_limit_direction_all (groupMats_closed g) (groupMats_pow g) (groupMats_inv g)
      hmem hne h0 hdir t


/-- **No transverse directions.** For a subspace `V` meeting the Lie algebra only in `0`, there is no
sequence of nonzero `Y_k ∈ V`, `Y_k → 0`, with `exp Y_k` in the group. -/
theorem no_transverse (V : Submodule ℝ (MatC g.n)) (hV : g.lieAlgebra ⊓ V = ⊥)
    {Ys : ℕ → V} (hmem : ∀ k, NormedSpace.exp ((Ys k : MatC g.n)) ∈ groupMats g)
    (hne : ∀ k, Ys k ≠ 0) (h0 : Filter.Tendsto Ys Filter.atTop (nhds 0)) : False := by
  set Zs : ℕ → V := fun k => ‖Ys k‖⁻¹ • Ys k
  have hZ : ∀ k, Zs k ∈ Metric.sphere (0 : V) 1 := fun k => by
    simp only [Zs, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne k))
  obtain ⟨Y, hY, φ, hφ, hlim⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hZ
  have hYV : (Y : MatC g.n) ∈ g.lieAlgebra := by
    refine mem_lieAlgebra_of_limit_direction g (Xs := fun k => (Ys (φ k) : MatC g.n))
      (fun k => hmem (φ k)) (fun k => by simpa using hne (φ k)) ?_ ?_
    · have := (continuous_subtype_val.tendsto (0 : V)).comp (h0.comp hφ.tendsto_atTop)
      exact this
    · have := (continuous_subtype_val.tendsto Y).comp hlim
      refine this.congr fun k => ?_
      simp [Zs, Submodule.coe_norm]
  have h0Y : (Y : MatC g.n) ∈ g.lieAlgebra ⊓ V := ⟨hYV, Y.2⟩
  rw [hV, Submodule.mem_bot] at h0Y
  have : Y = 0 := Subtype.ext h0Y
  rw [this, mem_sphere_iff_norm, sub_zero, norm_zero] at hY
  exact zero_ne_one hY

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.mem_lieAlgebra_of_limit_direction
#print axioms Foundations.Substitutions.WilsonTick.no_transverse
