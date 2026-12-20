import Implementation.Substitutions.SourceRelativeDensity
import Foundations.Substitutions.Geometry.ConstantDegree
import Foundations.Substitutions.Geometry.UniformContraction

/-!
# The source self-replicating tiling data

Instantiates `SelfReplicatingTiling` on the relative representation space
`sourceRelativeMTTarget p` for an admitted relation `p`; the abstract constant-degree theorem
then applies.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The relative target. -/
abbrev PT (p : SourceData) : Type := sourceRelativeMTTarget p

theorem sourceMTInflate_kernel (p : SourceData) (z : sourceMTTarget p)
    (hz : realEvaluation p.domain.β z.1 = 0) :
    realEvaluation p.domain.β (sourceMTInflate p z).1 = 0 := by
  show realEvaluation p.domain.β ((realGreedyCompanion p.rel).mulVec z.1) = 0
  rw [source_realEvaluation_companion, hz, mul_zero]

theorem sourceMTDeflate_kernel (p : SourceData) (z : sourceMTTarget p)
    (hz : realEvaluation p.domain.β z.1 = 0) :
    realEvaluation p.domain.β (sourceMTDeflate p z).1 = 0 := by
  have h := source_realEvaluation_companion p ((realGreedyCompanion p.rel)⁻¹.mulVec z.1)
  have h2 : (realGreedyCompanion p.rel).mulVec ((realGreedyCompanion p.rel)⁻¹.mulVec z.1) = z.1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 (sourceRealCompanion_det_ne_zero p)), Matrix.one_mulVec]
  rw [h2, hz] at h
  have hβ : p.domain.β ≠ 0 := by have := p.domain.one_lt; positivity
  exact (mul_eq_zero.1 h.symm).resolve_left hβ

theorem sourceMTInflate_add (p : SourceData) (x y : sourceMTTarget p) :
    sourceMTInflate p (x + y) = sourceMTInflate p x + sourceMTInflate p y := by
  apply Prod.ext
  · show (realGreedyCompanion p.rel).mulVec (x.1 + y.1) = _
    rw [Matrix.mulVec_add]; rfl
  · funext i
    show primAct _ _ _ (x.2 i + y.2 i) = primAct _ _ _ (x.2 i) + primAct _ _ _ (y.2 i)
    exact map_add _ _ _

theorem sourceMTInflate_deflate (p : SourceData) (z : sourceMTTarget p) :
    sourceMTInflate p (sourceMTDeflate p z) = z := by
  apply Prod.ext
  · show (realGreedyCompanion p.rel).mulVec ((realGreedyCompanion p.rel)⁻¹.mulVec z.1) = z.1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 (sourceRealCompanion_det_ne_zero p)), Matrix.one_mulVec]
  · funext i
    show primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p) _
      ((primHomeo ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p)).symm (z.2 i)) = z.2 i
    rw [← primHomeo_apply _ _ (sourceCompanion_det_ne_zero p)]
    exact Homeomorph.apply_symm_apply _ _

/-- The inflation as an additive automorphism of the relative target. -/
noncomputable def sourceΦ (p : SourceData) : PT p ≃+ PT p where
  toFun z := ⟨sourceMTInflate p z.val, sourceMTInflate_kernel p z.val z.property⟩
  invFun z := ⟨sourceMTDeflate p z.val, sourceMTDeflate_kernel p z.val z.property⟩
  left_inv z := Subtype.ext (sourceMTDeflate_inflate p z.val)
  right_inv z := Subtype.ext (sourceMTInflate_deflate p z.val)
  map_add' x y := Subtype.ext (sourceMTInflate_add p x.val y.val)

theorem sourceΦ_val (p : SourceData) (z : PT p) :
    ((sourceΦ p z : PT p) : sourceMTTarget p) = sourceMTInflate p z.val := rfl

theorem sourceΦ_symm_val (p : SourceData) (z : PT p) :
    (((sourceΦ p).symm z : PT p) : sourceMTTarget p) = sourceMTDeflate p z.val := rfl

theorem sourceMTInflate_continuous (p : SourceData) : Continuous (sourceMTInflate p) := by
  apply Continuous.prodMk
  · exact (LinearMap.continuous_of_finiteDimensional
      (Matrix.mulVecLin (realGreedyCompanion p.rel))).comp continuous_fst
  · apply continuous_pi
    intro i
    exact (primHomeo ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
      (sourceCompanion_det_ne_zero p)).continuous.comp ((continuous_apply i).comp continuous_snd)

theorem sourceΦ_continuous (p : SourceData) : Continuous (sourceΦ p) :=
  Continuous.subtype_mk ((sourceMTInflate_continuous p).comp continuous_subtype_val) _

theorem sourceΦ_symm_continuous (p : SourceData) : Continuous (sourceΦ p).symm :=
  Continuous.subtype_mk ((sourceMTDeflate_continuous p).comp continuous_subtype_val) _

/-! ### Uniform contraction on balls -/

/-- The stable kernel as a submodule. -/
noncomputable def sourceV (p : SourceData) : Submodule ℝ (Fin p.rel.length → ℝ) :=
  LinearMap.ker (sourceEvalLin p)

theorem mem_sourceV (p : SourceData) (x : Fin p.rel.length → ℝ) :
    x ∈ sourceV p ↔ realEvaluation p.domain.β x = 0 := by
  rw [sourceV, LinearMap.mem_ker, sourceEvalLin_apply]

theorem sourceAs_mem (p : SourceData) :
    ∀ x ∈ sourceV p, (realGreedyCompanion p.rel).mulVecLin x ∈ sourceV p := by
  intro x hx
  rw [mem_sourceV] at hx ⊢
  rw [Matrix.mulVecLin_apply, source_realEvaluation_companion, hx, mul_zero]

noncomputable def sourceAs (p : SourceData) : sourceV p →ₗ[ℝ] sourceV p :=
  ((realGreedyCompanion p.rel).mulVecLin).restrict (sourceAs_mem p)

theorem sourceAs_iterate_val (p : SourceData) (k : ℕ) (x : sourceV p) :
    (((⇑(sourceAs p))^[k] x : sourceV p) : Fin p.rel.length → ℝ) =
      (realGreedyCompanion p.rel).mulVec^[k] (x : Fin p.rel.length → ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem sourceAs_pointwise (p : SourceData) (x : sourceV p) :
    Tendsto (fun k => (⇑(sourceAs p))^[k] x) atTop (𝓝 0) := by
  apply (Topology.IsInducing.subtypeVal).tendsto_nhds_iff.2
  simpa [Function.comp_def, sourceAs_iterate_val] using
    real_kernel_iterates_tendsto_zero p.domain p.law x.1 ((mem_sourceV p _).1 x.2)

theorem source_stable_uniform (p : SourceData) (r δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : Fin p.rel.length → ℝ, realEvaluation p.domain.β x = 0 → ‖x‖ ≤ r →
      ‖(realGreedyCompanion p.rel).mulVec^[k] x‖ < δ := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_of_pointwise_findim (sourceAs p) (sourceAs_pointwise p)
  obtain ⟨K, hK⟩ := uniform_of_pointwise (fun k (x : sourceV p) => (⇑(sourceAs p))^[k] x) L hL hlip
    (sourceAs_pointwise p) r δ hδ
  refine ⟨K, fun k hk x hx hxr => ?_⟩
  have := hK k hk ⟨x, (mem_sourceV p x).2 hx⟩ hxr
  have h2 : ‖((⇑(sourceAs p))^[k] ⟨x, (mem_sourceV p x).2 hx⟩ : sourceV p)‖ =
      ‖(realGreedyCompanion p.rel).mulVec^[k] x‖ := by
    have h3 := sourceAs_iterate_val p k ⟨x, (mem_sourceV p x).2 hx⟩
    exact congrArg (fun y : Fin p.rel.length → ℝ => ‖y‖) h3
  rwa [h2] at this

theorem source_local_uniform (p : SourceData) (i : Fin (betaPrimes (relationRing p)).length)
    (r δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ z : Prim ((betaPrimes (relationRing p)).get i) (sourceCompanion p),
      ‖z‖ ≤ r → ‖(primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] z‖ < δ := by
  haveI : Fact ((betaPrimes (relationRing p)).get i).Prime := betaPrime_fact _ i
  set pr := (betaPrimes (relationRing p)).get i
  let F : ℕ → Prim pr (sourceCompanion p) → Prim pr (sourceCompanion p) := fun k z =>
    (primAct pr (sourceCompanion p) (sourceCompanion_det_ne_zero p))^[k] z
  have hnon : ∀ k z, ‖F k z‖ ≤ ‖z‖ := by
    intro k; induction k with
    | zero => intro z; exact le_rfl
    | succ k ih =>
      intro z
      show ‖(primAct pr (sourceCompanion p) (sourceCompanion_det_ne_zero p))^[k+1] z‖ ≤ ‖z‖
      rw [Function.iterate_succ_apply]
      exact (ih _).trans (norm_primAct_le pr (sourceCompanion p) _ z)
  have hadd : ∀ k z y, F k (z - y) = F k z - F k y := by
    intro k; induction k with
    | zero => intro z y; rfl
    | succ k ih =>
      intro z y
      show (primAct pr (sourceCompanion p) (sourceCompanion_det_ne_zero p))^[k+1] (z - y) =
        (primAct pr (sourceCompanion p) (sourceCompanion_det_ne_zero p))^[k+1] z -
          (primAct pr (sourceCompanion p) (sourceCompanion_det_ne_zero p))^[k+1] y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have := ih z y
      change (primAct pr (sourceCompanion p) (sourceCompanion_det_ne_zero p))^[k] (z - y) = _ at this
      rw [this, map_sub]
  obtain ⟨K, hK⟩ := uniform_of_pointwise F 1 one_pos
    (fun k x y => by rw [← hadd]; simpa using hnon k (x - y))
    (fun x => betaLocal_contracting (relationRing p) p.pos (source_ring_rel0_ne p) i x) r δ hδ
  exact ⟨K, hK⟩

theorem sourceΦ_iterate_val (p : SourceData) (k : ℕ) (z : PT p) :
    (((⇑(sourceΦ p))^[k] z : PT p) : sourceMTTarget p) = (sourceMTInflate p)^[k] z.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sourceΦ_val, ih]

/-- **Uniform contraction of `Φ` on balls of the relative target.** -/
theorem sourceΦ_contract (p : SourceData) (r δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ z : PT p, ‖z‖ ≤ r → ‖(⇑(sourceΦ p))^[k] z‖ < δ := by
  obtain ⟨Ks, hKs⟩ := source_stable_uniform p r δ hδ
  have hloc : ∀ i, ∃ K : ℕ, ∀ k ≥ K, ∀ z : Prim ((betaPrimes (relationRing p)).get i) (sourceCompanion p),
      ‖z‖ ≤ r → ‖(primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] z‖ < δ := fun i => source_local_uniform p i r δ hδ
  have hevl : ∀ᶠ k in atTop, ∀ i, ∀ z : Prim ((betaPrimes (relationRing p)).get i) (sourceCompanion p),
      ‖z‖ ≤ r → ‖(primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] z‖ < δ := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨K, hK⟩ := hloc i
    exact Filter.eventually_atTop.2 ⟨K, hK⟩
  obtain ⟨Kl, hKl⟩ := Filter.eventually_atTop.1 hevl
  refine ⟨max Ks Kl, fun z hz => ?_⟩
  set k := max Ks Kl
  have hz1 : ‖z.val.1‖ ≤ r := (norm_fst_le z.val).trans hz
  have hz2 : ∀ i, ‖z.val.2 i‖ ≤ r := fun i =>
    ((norm_le_pi_norm z.val.2 i).trans (norm_snd_le z.val)).trans hz
  have e : ‖(⇑(sourceΦ p))^[k] z‖ = ‖(sourceMTInflate p)^[k] z.val‖ := by
    rw [← sourceΦ_iterate_val]; rfl
  rw [e, Prod.norm_def]
  refine max_lt ?_ ?_
  · rw [sourceMTInflate_iterate_fst]
    exact hKs k (le_max_left _ _) _ z.property hz1
  · rw [pi_norm_lt_iff hδ]
    intro i
    rw [sourceMTInflate_iterate_snd]
    exact hKl k (le_max_right _ _) i _ (hz2 i)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
