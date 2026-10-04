import Implementation.Substitutions.ParryRelativeDensity
import Foundations.Substitutions.Geometry.ConstantDegree
import Foundations.Substitutions.Geometry.UniformContraction

/-!
# The Parry self-replicating tiling data

Instantiates `SelfReplicatingTiling` on the relative representation space
`parryRelativeMTTarget p` for an admitted relation `p`; the abstract constant-degree theorem
then applies.
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The relative target. -/
abbrev PT (p : ParrySourceParam) : Type := parryRelativeMTTarget p

theorem parryMTInflate_kernel (p : ParrySourceParam) (z : parryMTTarget p)
    (hz : realEvaluation p.domain.β z.1 = 0) :
    realEvaluation p.domain.β (parryMTInflate p z).1 = 0 := by
  show realEvaluation p.domain.β ((realGreedyCompanion p.1).mulVec z.1) = 0
  rw [parry_realEvaluation_companion, hz, mul_zero]

theorem parryMTDeflate_kernel (p : ParrySourceParam) (z : parryMTTarget p)
    (hz : realEvaluation p.domain.β z.1 = 0) :
    realEvaluation p.domain.β (parryMTDeflate p z).1 = 0 := by
  have h := parry_realEvaluation_companion p ((realGreedyCompanion p.1)⁻¹.mulVec z.1)
  have h2 : (realGreedyCompanion p.1).mulVec ((realGreedyCompanion p.1)⁻¹.mulVec z.1) = z.1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 (parryRealCompanion_det_ne_zero p)), Matrix.one_mulVec]
  rw [h2, hz] at h
  have hβ : p.domain.β ≠ 0 := by have := p.domain.one_lt; positivity
  exact (mul_eq_zero.1 h.symm).resolve_left hβ

theorem parryMTInflate_add (p : ParrySourceParam) (x y : parryMTTarget p) :
    parryMTInflate p (x + y) = parryMTInflate p x + parryMTInflate p y := by
  apply Prod.ext
  · show (realGreedyCompanion p.1).mulVec (x.1 + y.1) = _
    rw [Matrix.mulVec_add]; rfl
  · funext i
    show primAct _ _ _ (x.2 i + y.2 i) = primAct _ _ _ (x.2 i) + primAct _ _ _ (y.2 i)
    exact map_add _ _ _

theorem parryMTInflate_deflate (p : ParrySourceParam) (z : parryMTTarget p) :
    parryMTInflate p (parryMTDeflate p z) = z := by
  apply Prod.ext
  · show (realGreedyCompanion p.1).mulVec ((realGreedyCompanion p.1)⁻¹.mulVec z.1) = z.1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 (parryRealCompanion_det_ne_zero p)), Matrix.one_mulVec]
  · funext i
    show primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p) _
      ((primHomeo ((betaPrimes (parryRing p)).get i) (parryCompanion p)
        (parryCompanion_det_ne_zero p)).symm (z.2 i)) = z.2 i
    rw [← primHomeo_apply _ _ (parryCompanion_det_ne_zero p)]
    exact Homeomorph.apply_symm_apply _ _

/-- The inflation as an additive automorphism of the relative target. -/
noncomputable def parryΦ (p : ParrySourceParam) : PT p ≃+ PT p where
  toFun z := ⟨parryMTInflate p z.val, parryMTInflate_kernel p z.val z.property⟩
  invFun z := ⟨parryMTDeflate p z.val, parryMTDeflate_kernel p z.val z.property⟩
  left_inv z := Subtype.ext (parryMTDeflate_inflate p z.val)
  right_inv z := Subtype.ext (parryMTInflate_deflate p z.val)
  map_add' x y := Subtype.ext (parryMTInflate_add p x.val y.val)

theorem parryΦ_val (p : ParrySourceParam) (z : PT p) :
    ((parryΦ p z : PT p) : parryMTTarget p) = parryMTInflate p z.val := rfl

theorem parryΦ_symm_val (p : ParrySourceParam) (z : PT p) :
    (((parryΦ p).symm z : PT p) : parryMTTarget p) = parryMTDeflate p z.val := rfl

theorem parryMTInflate_continuous (p : ParrySourceParam) : Continuous (parryMTInflate p) := by
  apply Continuous.prodMk
  · exact (LinearMap.continuous_of_finiteDimensional
      (Matrix.mulVecLin (realGreedyCompanion p.1))).comp continuous_fst
  · apply continuous_pi
    intro i
    exact (primHomeo ((betaPrimes (parryRing p)).get i) (parryCompanion p)
      (parryCompanion_det_ne_zero p)).continuous.comp ((continuous_apply i).comp continuous_snd)

theorem parryΦ_continuous (p : ParrySourceParam) : Continuous (parryΦ p) :=
  Continuous.subtype_mk ((parryMTInflate_continuous p).comp continuous_subtype_val) _

theorem parryΦ_symm_continuous (p : ParrySourceParam) : Continuous (parryΦ p).symm :=
  Continuous.subtype_mk ((parryMTDeflate_continuous p).comp continuous_subtype_val) _

/-! ### Uniform contraction on balls -/

/-- The stable kernel as a submodule. -/
noncomputable def parryV (p : ParrySourceParam) : Submodule ℝ (Fin p.1.length → ℝ) :=
  LinearMap.ker (parryEvalLin p)

theorem mem_parryV (p : ParrySourceParam) (x : Fin p.1.length → ℝ) :
    x ∈ parryV p ↔ realEvaluation p.domain.β x = 0 := by
  rw [parryV, LinearMap.mem_ker, parryEvalLin_apply]

theorem parryAs_mem (p : ParrySourceParam) :
    ∀ x ∈ parryV p, (realGreedyCompanion p.1).mulVecLin x ∈ parryV p := by
  intro x hx
  rw [mem_parryV] at hx ⊢
  rw [Matrix.mulVecLin_apply, parry_realEvaluation_companion, hx, mul_zero]

noncomputable def parryAs (p : ParrySourceParam) : parryV p →ₗ[ℝ] parryV p :=
  ((realGreedyCompanion p.1).mulVecLin).restrict (parryAs_mem p)

theorem parryAs_iterate_val (p : ParrySourceParam) (k : ℕ) (x : parryV p) :
    (((⇑(parryAs p))^[k] x : parryV p) : Fin p.1.length → ℝ) =
      (realGreedyCompanion p.1).mulVec^[k] (x : Fin p.1.length → ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem parryAs_pointwise (p : ParrySourceParam) (x : parryV p) :
    Tendsto (fun k => (⇑(parryAs p))^[k] x) atTop (𝓝 0) := by
  apply (Topology.IsInducing.subtypeVal).tendsto_nhds_iff.2
  simpa [Function.comp_def, parryAs_iterate_val] using
    real_kernel_iterates_tendsto_zero p.domain p.law x.1 ((mem_parryV p _).1 x.2)

theorem parry_stable_uniform (p : ParrySourceParam) (r δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : Fin p.1.length → ℝ, realEvaluation p.domain.β x = 0 → ‖x‖ ≤ r →
      ‖(realGreedyCompanion p.1).mulVec^[k] x‖ < δ := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_of_pointwise_findim (parryAs p) (parryAs_pointwise p)
  obtain ⟨K, hK⟩ := uniform_of_pointwise (fun k (x : parryV p) => (⇑(parryAs p))^[k] x) L hL hlip
    (parryAs_pointwise p) r δ hδ
  refine ⟨K, fun k hk x hx hxr => ?_⟩
  have := hK k hk ⟨x, (mem_parryV p x).2 hx⟩ hxr
  have h2 : ‖((⇑(parryAs p))^[k] ⟨x, (mem_parryV p x).2 hx⟩ : parryV p)‖ =
      ‖(realGreedyCompanion p.1).mulVec^[k] x‖ := by
    have h3 := parryAs_iterate_val p k ⟨x, (mem_parryV p x).2 hx⟩
    exact congrArg (fun y : Fin p.1.length → ℝ => ‖y‖) h3
  rwa [h2] at this

theorem parry_local_uniform (p : ParrySourceParam) (i : Fin (betaPrimes (parryRing p)).length)
    (r δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ z : Prim ((betaPrimes (parryRing p)).get i) (parryCompanion p),
      ‖z‖ ≤ r → ‖(primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p)
        (parryCompanion_det_ne_zero p))^[k] z‖ < δ := by
  haveI : Fact ((betaPrimes (parryRing p)).get i).Prime := betaPrime_fact _ i
  set pr := (betaPrimes (parryRing p)).get i
  let F : ℕ → Prim pr (parryCompanion p) → Prim pr (parryCompanion p) := fun k z =>
    (primAct pr (parryCompanion p) (parryCompanion_det_ne_zero p))^[k] z
  have hnon : ∀ k z, ‖F k z‖ ≤ ‖z‖ := by
    intro k; induction k with
    | zero => intro z; exact le_rfl
    | succ k ih =>
      intro z
      show ‖(primAct pr (parryCompanion p) (parryCompanion_det_ne_zero p))^[k+1] z‖ ≤ ‖z‖
      rw [Function.iterate_succ_apply]
      exact (ih _).trans (norm_primAct_le pr (parryCompanion p) _ z)
  have hadd : ∀ k z y, F k (z - y) = F k z - F k y := by
    intro k; induction k with
    | zero => intro z y; rfl
    | succ k ih =>
      intro z y
      show (primAct pr (parryCompanion p) (parryCompanion_det_ne_zero p))^[k+1] (z - y) =
        (primAct pr (parryCompanion p) (parryCompanion_det_ne_zero p))^[k+1] z -
          (primAct pr (parryCompanion p) (parryCompanion_det_ne_zero p))^[k+1] y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have := ih z y
      change (primAct pr (parryCompanion p) (parryCompanion_det_ne_zero p))^[k] (z - y) = _ at this
      rw [this, map_sub]
  obtain ⟨K, hK⟩ := uniform_of_pointwise F 1 one_pos
    (fun k x y => by rw [← hadd]; simpa using hnon k (x - y))
    (fun x => betaLocal_contracting (parryRing p) p.pos (parry_ring_rel0_ne p) i x) r δ hδ
  exact ⟨K, hK⟩

theorem parryΦ_iterate_val (p : ParrySourceParam) (k : ℕ) (z : PT p) :
    (((⇑(parryΦ p))^[k] z : PT p) : parryMTTarget p) = (parryMTInflate p)^[k] z.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', parryΦ_val, ih]

/-- **Uniform contraction of `Φ` on balls of the relative target.** -/
theorem parryΦ_contract (p : ParrySourceParam) (r δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ z : PT p, ‖z‖ ≤ r → ‖(⇑(parryΦ p))^[k] z‖ < δ := by
  obtain ⟨Ks, hKs⟩ := parry_stable_uniform p r δ hδ
  have hloc : ∀ i, ∃ K : ℕ, ∀ k ≥ K, ∀ z : Prim ((betaPrimes (parryRing p)).get i) (parryCompanion p),
      ‖z‖ ≤ r → ‖(primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p)
        (parryCompanion_det_ne_zero p))^[k] z‖ < δ := fun i => parry_local_uniform p i r δ hδ
  have hevl : ∀ᶠ k in atTop, ∀ i, ∀ z : Prim ((betaPrimes (parryRing p)).get i) (parryCompanion p),
      ‖z‖ ≤ r → ‖(primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p)
        (parryCompanion_det_ne_zero p))^[k] z‖ < δ := by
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
  have e : ‖(⇑(parryΦ p))^[k] z‖ = ‖(parryMTInflate p)^[k] z.val‖ := by
    rw [← parryΦ_iterate_val]; rfl
  rw [e, Prod.norm_def]
  refine max_lt ?_ ?_
  · rw [parryMTInflate_iterate_fst]
    exact hKs k (le_max_left _ _) _ z.property hz1
  · rw [pi_norm_lt_iff hδ]
    intro i
    rw [parryMTInflate_iterate_snd]
    exact hKl k (le_max_right _ _) i _ (hz2 i)

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
