import Implementation.Substitutions.ParryArithmeticDensity
import Foundations.Spectral.PisotKronecker
import Foundations.Spectral.BetaPrimaryDensity
import Foundations.Spectral.RationalBetaCompanion
import Implementation.Substitutions.ParryFiniteness
import Implementation.Substitutions.ParryUpgradeConjecture
import Implementation.Substitutions.ParryLocalFiniteness

/-!
# A-grade upgrade: the arithmetic images are dense in the whole relative carrier

`ParryRelativeImagesDense`.  Route C of the TODO: the images of the integer vectors `ℤⁿ`
(which are β-localized return vectors, being the unit shifts `Aʲ e₀ = eⱼ`) are jointly dense in
`ker ℓβ × ∏ U_p`, with `U_p` the compact open image of `ℤ_p^n`; then `Φ^{-k}` scaling.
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

theorem parryUnitShift_eq_single (p : ParrySourceParam) (j : ℕ) (hj : j < p.1.length) :
    parryUnitShift p j = Pi.single ⟨j, hj⟩ 1 := by
  induction j with
  | zero =>
    funext i
    change (rationalizeZVector p.1.length
      (latticePowerBasisVector p.1.length (finAlphabetTable p.scan.N) p.weight
        (basisVector ⟨0,p.scan_pos⟩))) i = _
    rw [latticePowerBasisVector_basis, rationalizeZVector_apply,
      zcoeff_znormalize_of_lt _ _ _ i.isLt, p.weight_eq, zcoeff_ofFn, greedyVec_zero]
    by_cases hi : i.val = 0
    · have : i = ⟨0, hj⟩ := Fin.ext hi
      subst this; simp
    · have : i ≠ ⟨0, hj⟩ := fun h => hi (by rw [h])
      simp [hi, Pi.single_apply, this]
  | succ j ih =>
    have hj' : j < p.1.length := by omega
    rw [parryUnitShift_beta, ih hj']
    funext i
    simp only [rationalBetaMul, qcoeff]
    have hr : (parrySchema.basis () () p).rank = p.1.length := rfl
    have hlast : ¬ ((parrySchema.basis () () p).rank - 1 = j) := by omega
    have hz : (if h : (parrySchema.basis () () p).rank - 1 < (parrySchema.basis () () p).rank then
        (Pi.single (⟨j, hj'⟩ : Fin p.1.length) (1 : ℚ) : Fin p.1.length → ℚ)
          ⟨(parrySchema.basis () () p).rank - 1, h⟩ else 0) = 0 := by
      rw [dif_pos (by omega), Pi.single_apply, if_neg (by
        intro h; exact hlast (by simpa using (congrArg Fin.val h)))]
    rw [hz, zero_mul, sub_zero]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, Pi.single_apply, if_neg (by
        intro h; have := congrArg Fin.val h; simp at this; omega)]
    · rw [if_neg hi0, dif_pos (by have := i.isLt; omega), Pi.single_apply, Pi.single_apply]
      by_cases hij : i.1 = j + 1
      · rw [if_pos (Fin.ext (by simp; omega)), if_pos (Fin.ext (by simp; omega))]
      · rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega),
          if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]

/-- Every integer power-basis vector is a β-localized return vector: `eⱼ = Aʲ e₀` are unit
shifts. -/
theorem parryLocalizedGroup_int_mem (p : ParrySourceParam) (z : Fin p.1.length → ℤ) :
    (fun i => ((z i : ℤ) : ℚ)) ∈ parryLocalizedGroup p := by
  have h : (fun i => ((z i : ℤ) : ℚ)) =
      ∑ j : Fin p.1.length, (z j) • (Pi.single j (1 : ℚ) : Fin p.1.length → ℚ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
  have := parryUnitShift_mem p j.1
  rwa [parryUnitShift_eq_single p j.1 j.2] at this

/-- The power-basis ring and companion matrix of a Parry source. -/
abbrev parryRing (p : ParrySourceParam) : ExactPowerBasisRing :=
  ⟨p.1.length, p.1.map Neg.neg⟩

abbrev parryCompanion (p : ParrySourceParam) : Matrix (Fin p.1.length) (Fin p.1.length) ℤ :=
  betaCompanionMatrix (parryRing p)

theorem parryCompanion_det_ne_zero (p : ParrySourceParam) : (parryCompanion p).det ≠ 0 :=
  companion_det_ne_zero (parryRing p) p.pos (parry_ring_rel0_ne p)

/-- The localized return group is closed under `β`-division. -/
theorem parryLocalizedGroup_of_iterate_mem (p : ParrySourceParam) (k : ℕ)
    (q : QCoordinateState p.1.length)
    (h : (⇑(ratAct (parryCompanion p)))^[k] q ∈ parryLocalizedGroup p) :
    q ∈ parryLocalizedGroup p := by
  obtain ⟨m, v, hv, hmq⟩ := h
  refine ⟨m + k, v, hv, ?_⟩
  rw [rationalBetaPowMul_eq_iterate, Function.iterate_add_apply]
  rw [rationalBetaPowMul_eq_iterate] at hmq
  exact hmq

theorem exists_localized_preimage (p : ParrySourceParam) (k : ℕ)
    (z : QCoordinateState p.1.length) (hz : z ∈ parryLocalizedGroup p) :
    ∃ q ∈ parryLocalizedGroup p, (⇑(ratAct (parryCompanion p)))^[k] q = z := by
  obtain ⟨q, hq⟩ := ratAct_iterate_surjective (parryCompanion p) (parryCompanion_det_ne_zero p) k z
  refine ⟨q, parryLocalizedGroup_of_iterate_mem p k q (by rw [hq]; exact hz), hq⟩

theorem parryGammaTranslation_ratAct (p : ParrySourceParam)
    (q : QCoordinateState p.1.length) :
    parryGammaTranslation p (ratAct (parryCompanion p) q) =
      parryMTInflate p (parryGammaTranslation p q) := by
  apply Prod.ext
  · have hcast : (fun i => ((ratAct (parryCompanion p) q i : ℚ) : ℝ)) =
        (realGreedyCompanion p.1).mulVec (fun i => (q i : ℝ)) := by
      funext i
      simp [ratAct, realGreedyCompanion, Foundations.Substitutions.greedyBoundMatrix,
        Matrix.mulVec, dotProduct]
    show powerBasisStableProjection p.domain (fun i => ((ratAct (parryCompanion p) q i : ℚ) : ℝ)) =
      (realGreedyCompanion p.1).mulVec (powerBasisStableProjection p.domain (fun i => (q i : ℝ)))
    rw [hcast]
    exact powerBasisStableProjection_commutes p.domain p.law _
  · funext i
    show mk _ _ (fun j => ((ratAct (parryCompanion p) q j : ℚ) :
        ℚ_[(betaPrimes (parryRing p)).get i])) =
      primAct _ _ _ (mk _ _ (fun j => ((q j : ℚ) : ℚ_[(betaPrimes (parryRing p)).get i])))
    rw [primAct_mk]
    congr 1
    exact (act_cast _ _ q).symm

theorem parryGammaTranslation_ratAct_iterate (p : ParrySourceParam) (k : ℕ)
    (q : QCoordinateState p.1.length) :
    parryGammaTranslation p ((⇑(ratAct (parryCompanion p)))^[k] q) =
      (parryMTInflate p)^[k] (parryGammaTranslation p q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      parryGammaTranslation_ratAct, ih]

theorem parryRealCompanion_eq (p : ParrySourceParam) :
    realGreedyCompanion p.1 = (parryCompanion p).map (Int.castRingHom ℝ) := by
  ext i j
  simp [realGreedyCompanion, Foundations.Substitutions.greedyBoundMatrix]

theorem parryRealCompanion_det_ne_zero (p : ParrySourceParam) :
    (realGreedyCompanion p.1).det ≠ 0 := by
  rw [parryRealCompanion_eq]
  have h := RingHom.map_det (Int.castRingHom ℝ) (parryCompanion p)
  have h2 : ((parryCompanion p).map (Int.castRingHom ℝ)).det =
      ((parryCompanion p).det : ℝ) := by
    exact h.symm.trans (by simp)
  rw [h2]
  exact_mod_cast parryCompanion_det_ne_zero p

/-- The inverse of the inflation on the ambient target. -/
noncomputable def parryMTDeflate (p : ParrySourceParam) : parryMTTarget p → parryMTTarget p :=
  fun z => ((realGreedyCompanion p.1)⁻¹.mulVec z.1,
    fun i => (primHomeo ((betaPrimes (parryRing p)).get i) (parryCompanion p)
      (parryCompanion_det_ne_zero p)).symm (z.2 i))

theorem parryMTDeflate_continuous (p : ParrySourceParam) : Continuous (parryMTDeflate p) := by
  apply Continuous.prodMk
  · exact (LinearMap.continuous_of_finiteDimensional
      (Matrix.mulVecLin (realGreedyCompanion p.1)⁻¹)).comp continuous_fst
  · apply continuous_pi
    intro i
    exact (primHomeo ((betaPrimes (parryRing p)).get i) (parryCompanion p)
      (parryCompanion_det_ne_zero p)).symm.continuous.comp ((continuous_apply i).comp continuous_snd)

theorem parryMTDeflate_inflate (p : ParrySourceParam) (z : parryMTTarget p) :
    parryMTDeflate p (parryMTInflate p z) = z := by
  apply Prod.ext
  · show (realGreedyCompanion p.1)⁻¹.mulVec ((realGreedyCompanion p.1).mulVec z.1) = z.1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (parryRealCompanion_det_ne_zero p)), Matrix.one_mulVec]
  · funext i
    show (primHomeo ((betaPrimes (parryRing p)).get i) (parryCompanion p)
      (parryCompanion_det_ne_zero p)).symm
      (primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p) _ (z.2 i)) = z.2 i
    rw [← primHomeo_apply _ _ (parryCompanion_det_ne_zero p)]
    exact Homeomorph.symm_apply_apply _ _

theorem parryMTDeflate_iterate_inflate (p : ParrySourceParam) (k : ℕ) (z : parryMTTarget p) :
    (parryMTDeflate p)^[k] ((parryMTInflate p)^[k] z) = z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', parryMTDeflate_inflate]
    exact ih z

/-- Evaluation at `β` as a linear functional. -/
noncomputable def parryEvalLin (p : ParrySourceParam) : (Fin p.1.length → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin p.1.length, (p.domain.β ^ i.val) • (LinearMap.proj i : (Fin p.1.length → ℝ) →ₗ[ℝ] ℝ)

theorem parryEvalLin_apply (p : ParrySourceParam) (v : Fin p.1.length → ℝ) :
    parryEvalLin p v = realEvaluation p.domain.β v := by
  simp [parryEvalLin, realEvaluation, mul_comm]

theorem parry_realEvaluation_companion (p : ParrySourceParam) (v : Fin p.1.length → ℝ) :
    realEvaluation p.domain.β ((realGreedyCompanion p.1).mulVec v) =
      p.domain.β * realEvaluation p.domain.β v := by
  have h := companion_evaluation_eigen p.1 p.pos (p.domain.embedding p.domain.principal)
    (p.domain.roots _) v
  rw [p.domain.principal_eq, complexPowerEvaluation_real, complexPowerEvaluation_real] at h
  exact_mod_cast h

/-- The stable projection of the multiples `N ℤⁿ` is dense in the stable kernel. -/
theorem parry_stable_multiples_dense (p : ParrySourceParam) (N : ℕ) (hN : 0 < N)
    (v : Fin p.1.length → ℝ) (hv : realEvaluation p.domain.β v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin p.1.length → ℤ, (∀ j, (N : ℤ) ∣ w j) ∧
      ‖powerBasisStableProjection p.domain (fun j => (w j : ℝ)) - v‖ < ε := by
  classical
  set D := p.domain with hD
  set Ar := realGreedyCompanion p.1 with hAr
  let V := LinearMap.ker (parryEvalLin p)
  have hmemV : ∀ x : Fin p.1.length → ℝ, x ∈ V ↔ realEvaluation D.β x = 0 := fun x => by
    rw [LinearMap.mem_ker, parryEvalLin_apply]
  have hpkernel : ∀ x, powerBasisStableProjection D x ∈ V := fun x =>
    (hmemV _).2 (powerBasisStableProjection_kernel D p.law x)
  have hAmem : ∀ x ∈ V, Ar.mulVecLin x ∈ V := by
    intro x hx
    rw [hmemV] at hx ⊢
    rw [Matrix.mulVecLin_apply, parry_realEvaluation_companion, hx, mul_zero]
  let f : V →ₗ[ℝ] V := (Ar.mulVecLin).restrict hAmem
  have hf : ∀ x : V, (f x : Fin p.1.length → ℝ) = Ar.mulVec x := fun x => rfl
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have h1 : Ar.mulVec x = Ar.mulVec y := by
      rw [← hf, ← hf, hxy]
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 (parryRealCompanion_det_ne_zero p))) h1
  have hflim : ∀ x : V, Tendsto (fun k => (⇑f)^[k] x) atTop (𝓝 0) := by
    intro x
    apply (Topology.IsInducing.subtypeVal).tendsto_nhds_iff.2
    have hit : ∀ k, (((⇑f)^[k] x : V) : Fin p.1.length → ℝ) = Ar.mulVec^[k] (x : _) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    simpa [Function.comp_def, hit] using
      real_kernel_iterates_tendsto_zero D p.law x.1 ((hmemV _).1 x.2)
  -- the subgroup `π (N ℤⁿ)`
  let h : (Fin p.1.length → ℤ) →+ V :=
    { toFun := fun w => ⟨powerBasisStableProjection D (fun j => (N : ℝ) * (w j : ℝ)),
        hpkernel _⟩
      map_zero' := by
        apply Subtype.ext
        change powerBasisStableProjection D _ = 0
        convert map_zero (powerBasisStableProjection D) using 2
        funext j
        simp
      map_add' := fun a b => by
        apply Subtype.ext
        change powerBasisStableProjection D _ =
          powerBasisStableProjection D _ + powerBasisStableProjection D _
        rw [← map_add]
        congr 1
        funext j
        simp [mul_add] }
  have hh : ∀ w, ((h w : V) : Fin p.1.length → ℝ) =
      powerBasisStableProjection D (fun j => (N : ℝ) * (w j : ℝ)) := fun w => rfl
  have hcl : closure ((h.range : AddSubgroup V) : Set V) = Set.univ := by
    apply PisotKronecker.closure_eq_univ_of_contracting_invariant f hfinj hflim h.range
    · rintro _ ⟨w, rfl⟩
      refine ⟨(parryCompanion p).mulVec w, ?_⟩
      apply Subtype.ext
      rw [hh, hf, hh, ← powerBasisStableProjection_commutes D p.law]
      congr 1
      funext i
      simp only [Matrix.mulVec, dotProduct, parryRealCompanion_eq, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · refine eq_top_iff.2 fun x _ => ?_
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hx : x = ∑ j : Fin p.1.length, (x.1 j / N) • h (Pi.single j 1) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul, hh]
        have hsum : ∑ j : Fin p.1.length, (x.1 j / N) • powerBasisStableProjection D
            (fun k => (N : ℝ) * ((Pi.single j (1 : ℤ) : Fin p.1.length → ℤ) k : ℝ)) =
            powerBasisStableProjection D x.1 := by
          simp_rw [← map_smul]
          rw [← map_sum]
          congr 1
          funext k
          simp [Finset.sum_apply, Pi.single_apply]
          field_simp
        rw [hsum]
        exact (powerBasisStableProjection_fixes_kernel D x.1 ((hmemV _).1 x.2)).symm
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hv' : (⟨v, (hmemV v).2 hv⟩ : V) ∈ closure ((h.range : AddSubgroup V) : Set V) := by
    rw [hcl]; trivial
  obtain ⟨_, ⟨w', rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hv' ε hε
  refine ⟨fun j => (N : ℤ) * w' j, fun j => dvd_mul_right _ _, ?_⟩
  have : (fun j => (((N : ℤ) * w' j : ℤ) : ℝ)) = fun j => (N : ℝ) * (w' j : ℝ) := by
    funext j; push_cast; ring
  rw [this, ← hh, ← dist_eq_norm]
  rw [dist_comm]
  simpa [Subtype.dist_eq] using hd

theorem parryMTInflate_iterate_fst (p : ParrySourceParam) (k : ℕ) (z : parryMTTarget p) :
    ((parryMTInflate p)^[k] z).1 = (realGreedyCompanion p.1).mulVec^[k] z.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', parryMTInflate, ih]

theorem parryMTInflate_iterate_snd (p : ParrySourceParam) (k : ℕ) (z : parryMTTarget p)
    (i : Fin (betaPrimes (parryRing p)).length) :
    ((parryMTInflate p)^[k] z).2 i =
      (primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p)
        (parryCompanion_det_ne_zero p))^[k] (z.2 i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', parryMTInflate, ih]

theorem parry_realEvaluation_iterate (p : ParrySourceParam) (k : ℕ) (v : Fin p.1.length → ℝ) :
    realEvaluation p.domain.β ((realGreedyCompanion p.1).mulVec^[k] v) =
      p.domain.β ^ k * realEvaluation p.domain.β v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', parry_realEvaluation_companion, ih, pow_succ]; ring

/-- **A-grade upgrade: the arithmetic images are dense in the whole relative carrier.** -/
theorem parryRelativeImagesDense : ParryRelativeImagesDense := by
  classical
  intro p z
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set zv : parryMTTarget p := z.val with hzv
  have hz0 : realEvaluation p.domain.β zv.1 = 0 := z.2
  have hnodup : (betaPrimes (parryRing p)).Nodup := List.nodup_dedup _
  -- local contraction brings every coordinate into the compact open image of `ℤ_p^n`
  have hev : ∀ᶠ k in atTop, ∀ i, (primAct ((betaPrimes (parryRing p)).get i) (parryCompanion p)
      (parryCompanion_det_ne_zero p))^[k] (zv.2 i) ∈
        mk ((betaPrimes (parryRing p)).get i) (parryCompanion p) ''
          lattice ((betaPrimes (parryRing p)).get i) := by
    rw [Filter.eventually_all]
    intro i
    exact (betaLocal_contracting (parryRing p) p.pos (parry_ring_rel0_ne p) i (zv.2 i)).eventually
      (mk_lattice_mem_nhds_zero _ _)
  obtain ⟨k, hk⟩ := hev.exists
  set wk : parryMTTarget p := (parryMTInflate p)^[k] zv with hwk
  have hcont : ContinuousAt ((parryMTDeflate p)^[k]) wk :=
    ((parryMTDeflate_continuous p).iterate k).continuousAt
  have hGwk : (parryMTDeflate p)^[k] wk = zv := parryMTDeflate_iterate_inflate p k zv
  obtain ⟨δ, hδ, hG⟩ := Metric.continuousAt_iff.1 hcont ε hε
  have hx : ∀ i, ∃ x : Fin p.1.length → ℚ_[(betaPrimes (parryRing p)).get i], ‖x‖ ≤ 1 ∧
      mk _ (parryCompanion p) x = wk.2 i := by
    intro i
    obtain ⟨x, hx, hxe⟩ := hk i
    refine ⟨x, mem_closedBall_zero_iff.1 hx, ?_⟩
    rw [hwk, parryMTInflate_iterate_snd]
    exact hxe
  choose x hx1 hx2 using hx
  have hwk1 : realEvaluation p.domain.β wk.1 = 0 := by
    rw [hwk, parryMTInflate_iterate_fst, parry_realEvaluation_iterate, hz0, mul_zero]
  -- the stable map on integer vectors
  let s : (Fin p.1.length → ℤ) →+ (Fin p.1.length → ℝ) :=
    { toFun := fun w => powerBasisStableProjection p.domain (fun j => (w j : ℝ))
      map_zero' := by
        change powerBasisStableProjection p.domain _ = 0
        convert map_zero (powerBasisStableProjection p.domain) using 2
        funext j; simp
      map_add' := fun a b => by
        change powerBasisStableProjection p.domain _ =
          powerBasisStableProjection p.domain _ + powerBasisStableProjection p.domain _
        rw [← map_add]
        congr 1
        funext j; simp }
  have hsP : ∀ w, realEvaluation p.domain.β (s w) = 0 := fun w =>
    powerBasisStableProjection_kernel p.domain p.law _
  have hP : ∀ a b : Fin p.1.length → ℝ, realEvaluation p.domain.β a = 0 →
      realEvaluation p.domain.β b = 0 → realEvaluation p.domain.β (a - b) = 0 := by
    intro a b ha hb
    rw [← parryEvalLin_apply] at ha hb ⊢
    rw [map_sub, ha, hb, sub_zero]
  haveI : ∀ i, Fact ((betaPrimes (parryRing p)).get i).Prime := fun i => betaPrime_fact _ i
  obtain ⟨ZZ, hZ1, hZ2⟩ := joint_approx (fun i => (betaPrimes (parryRing p)).get i)
    (fun a b hab => hnodup.injective_get hab) (parryCompanion p) s
    (fun v => realEvaluation p.domain.β v = 0) hP hsP
    (fun N hN v hv ε hε => parry_stable_multiples_dense p N hN v hv hε) wk.1 hwk1 x hx1 hδ
  -- the integer vector, pulled back along `Aᵏ` into the localized return group
  obtain ⟨q, hq, hqe⟩ := exists_localized_preimage p k (fun i => ((ZZ i : ℤ) : ℚ))
    (parryLocalizedGroup_int_mem p ZZ)
  have hγ : parryGammaTranslation p (fun i => ((ZZ i : ℤ) : ℚ)) =
      (parryMTInflate p)^[k] (parryGammaTranslation p q) := by
    rw [← hqe, parryGammaTranslation_ratAct_iterate]
  have hdist : dist (parryGammaTranslation p (fun i => ((ZZ i : ℤ) : ℚ))) wk < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm]
      simpa [parryGammaTranslation, s] using hZ1
    · rw [dist_pi_lt_iff hδ]
      intro i
      rw [dist_eq_norm, ← hx2 i]
      simpa [parryGammaTranslation, Int.cast_id] using hZ2 i
  have hres := hG hdist
  rw [hγ, parryMTDeflate_iterate_inflate, hGwk] at hres
  refine ⟨parryArithmeticEmbedding p q, ⟨q, hq, rfl⟩, ?_⟩
  rw [Subtype.dist_eq]
  rw [dist_comm]
  exact hres

theorem parryArithmeticAmbientUpgrade : ParryArithmeticAmbientUpgrade := by
  intro p
  rw [eq_top_iff]
  intro z _
  have hd := parryRelativeImagesDense p z
  have hset : parryArithmeticImages p = (parryArithmeticSubgroup p : Set (parryRelativeMTTarget p)) := by
    ext z
    constructor
    · rintro ⟨q, hq, hz⟩
      exact ⟨q, hq, Subtype.ext hz.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [hset] at hd
  exact (parryArithmeticSubgroup p).le_topologicalClosure |> fun _ => by
    change z ∈ closure ((parryArithmeticSubgroup p : Set (parryRelativeMTTarget p)))
    exact hd

/-- **Γ-coverage of the whole relative representation space** (the original MT obligation),
unconditional: no Property (F). -/
theorem parryMTGammaCoverage : ParryMTGammaCoverage :=
  parryMTGammaCoverage_of_arithmeticClosure parryArithmeticGammaCoverage
    parryArithmeticAmbientUpgrade

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
