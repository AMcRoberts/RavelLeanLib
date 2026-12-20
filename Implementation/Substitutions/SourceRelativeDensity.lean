import Implementation.Substitutions.SourceArithmeticDensity
import Foundations.Spectral.ContractingKronecker
import Foundations.Spectral.BetaPrimaryDensity
import Foundations.Spectral.RationalBetaCompanion
import Implementation.Substitutions.SourceFiniteness
import Implementation.Substitutions.SourceUpgradeConjecture
import Implementation.Substitutions.SourceLocalFiniteness

/-!
# A-grade upgrade: the arithmetic images are dense in the whole relative carrier

`SourceRelativeImagesDense`. The unit shifts form a nonsingular integer matrix `W`, so
`det W · ℤⁿ` lies in the localized return group. Joint approximation in the stable real
and β-primary factors, followed by `Φ^{-k}` scaling, gives density in the full relative
carrier. No particular letter weight is assumed to be the power-basis unit.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Filter Topology
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The integer matrix of the unit shifts: column `j` is `Aʲ w`, `w` the weight of the unit
letter. -/
def unitShiftMatrix (p : SourceData) : Matrix (Fin p.rel.length) (Fin p.rel.length) ℤ :=
  fun i j => zcoeff (sourceWeightedBase p (sourceUnitShiftState p j)) i

theorem unitShiftMatrix_cast (p : SourceData) (i j : Fin p.rel.length) :
    ((unitShiftMatrix p i j : ℤ) : ℚ) = sourceUnitShift p j i := rfl

theorem unitShiftMatrix_mulVec_mem (p : SourceData) (c : Fin p.rel.length → ℤ) :
    (fun i => (((unitShiftMatrix p).mulVec c i : ℤ) : ℚ)) ∈ sourceLocalizedGroup p := by
  have h : (fun i => (((unitShiftMatrix p).mulVec c i : ℤ) : ℚ)) =
      ∑ j : Fin p.rel.length, c j • sourceUnitShift p j := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, unitShiftMatrix_cast,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h]
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (sourceUnitShift_mem p j) _

/-- The unit shifts `w, βw, …, β^{n-1}w` are independent: their Perron values are
`ω*(u) β^j` and `1, β, …, β^{n-1}` are `ℚ`-independent. -/
theorem unitShiftMatrix_det_ne_zero (p : SourceData) : (unitShiftMatrix p).det ≠ 0 := by
  classical
  intro h0
  have hq : ((unitShiftMatrix p).map (Int.castRingHom ℚ)).det = 0 := by
    have h := (RingHom.map_det (Int.castRingHom ℚ) (unitShiftMatrix p)).symm
    rw [h0, map_zero] at h
    exact h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsum : ∑ j, v j • sourceUnitShift p j = 0 := by
    funext i
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      unitShiftMatrix_cast, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hval := congrArg p.expanding.value hsum
  rw [map_sum, map_zero] at hval
  simp only [LinearMap.map_smul_of_tower, Rat.smul_def] at hval
  have hω := p.perronData.omega_dual_pos (unitLetter p)
  have hz : (∑ j : Fin p.rel.length, (v j : ℝ) * p.domain.β ^ j.val) *
      p.perronData.omega_dual (unitLetter p) = 0 := by
    rw [Finset.sum_mul, ← hval]
    exact Finset.sum_congr rfl fun j _ => by rw [sourceUnitShift_value, p.lam_eq]; ring
  rcases mul_eq_zero.1 hz with h | h
  · exact hv0 (p.evaluation_rat_injective v h)
  · exact absurd h hω.ne'

/-- `det W · ℤⁿ` lies in the localized return group. -/
theorem sourceLocalizedGroup_int_mem (p : SourceData) (z : Fin p.rel.length → ℤ) :
    (fun i => ((((unitShiftMatrix p).det * z i : ℤ)) : ℚ)) ∈ sourceLocalizedGroup p := by
  have h : (fun i => (unitShiftMatrix p).det * z i) =
      (unitShiftMatrix p).mulVec ((unitShiftMatrix p).adjugate.mulVec z) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hm := unitShiftMatrix_mulVec_mem p ((unitShiftMatrix p).adjugate.mulVec z)
  rw [← h] at hm
  exact hm

/-- The power-basis ring and companion matrix of a source. -/
abbrev relationRing (p : SourceData) : ExactPowerBasisRing :=
  p.ring

abbrev sourceCompanion (p : SourceData) : Matrix (Fin p.rel.length) (Fin p.rel.length) ℤ :=
  betaCompanionMatrix (relationRing p)

theorem sourceCompanion_det_ne_zero (p : SourceData) : (sourceCompanion p).det ≠ 0 :=
  companion_det_ne_zero (relationRing p) p.pos (source_ring_rel0_ne p)

/-- The localized return group is closed under `β`-division. -/
theorem sourceLocalizedGroup_of_iterate_mem (p : SourceData) (k : ℕ)
    (q : QCoordinateState p.rel.length)
    (h : (⇑(ratAct (sourceCompanion p)))^[k] q ∈ sourceLocalizedGroup p) :
    q ∈ sourceLocalizedGroup p := by
  obtain ⟨m, v, hv, hmq⟩ := h
  refine ⟨m + k, v, hv, ?_⟩
  rw [rationalBetaPowMul_eq_iterate, Function.iterate_add_apply]
  rw [rationalBetaPowMul_eq_iterate] at hmq
  exact hmq

theorem exists_localized_preimage (p : SourceData) (k : ℕ)
    (z : QCoordinateState p.rel.length) (hz : z ∈ sourceLocalizedGroup p) :
    ∃ q ∈ sourceLocalizedGroup p, (⇑(ratAct (sourceCompanion p)))^[k] q = z := by
  obtain ⟨q, hq⟩ := ratAct_iterate_surjective (sourceCompanion p) (sourceCompanion_det_ne_zero p) k z
  refine ⟨q, sourceLocalizedGroup_of_iterate_mem p k q (by rw [hq]; exact hz), hq⟩

theorem sourceGammaTranslation_ratAct (p : SourceData)
    (q : QCoordinateState p.rel.length) :
    sourceGammaTranslation p (ratAct (sourceCompanion p) q) =
      sourceMTInflate p (sourceGammaTranslation p q) := by
  apply Prod.ext
  · have hcast : (fun i => ((ratAct (sourceCompanion p) q i : ℚ) : ℝ)) =
        (realGreedyCompanion p.rel).mulVec (fun i => (q i : ℝ)) := by
      funext i
      simp [ratAct, realGreedyCompanion, Foundations.Substitutions.greedyBoundMatrix,
        Matrix.mulVec, dotProduct]
    show powerBasisStableProjection p.domain (fun i => ((ratAct (sourceCompanion p) q i : ℚ) : ℝ)) =
      (realGreedyCompanion p.rel).mulVec (powerBasisStableProjection p.domain (fun i => (q i : ℝ)))
    rw [hcast]
    exact powerBasisStableProjection_commutes p.domain p.law _
  · funext i
    show mk _ _ (fun j => ((ratAct (sourceCompanion p) q j : ℚ) :
        ℚ_[(betaPrimes (relationRing p)).get i])) =
      primAct _ _ _ (mk _ _ (fun j => ((q j : ℚ) : ℚ_[(betaPrimes (relationRing p)).get i])))
    rw [primAct_mk]
    congr 1
    exact (act_cast _ _ q).symm

theorem sourceGammaTranslation_ratAct_iterate (p : SourceData) (k : ℕ)
    (q : QCoordinateState p.rel.length) :
    sourceGammaTranslation p ((⇑(ratAct (sourceCompanion p)))^[k] q) =
      (sourceMTInflate p)^[k] (sourceGammaTranslation p q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sourceGammaTranslation_ratAct, ih]

theorem sourceRealCompanion_eq (p : SourceData) :
    realGreedyCompanion p.rel = (sourceCompanion p).map (Int.castRingHom ℝ) := by
  ext i j
  simp [realGreedyCompanion, Foundations.Substitutions.greedyBoundMatrix]

theorem sourceRealCompanion_det_ne_zero (p : SourceData) :
    (realGreedyCompanion p.rel).det ≠ 0 := by
  rw [sourceRealCompanion_eq]
  have h := RingHom.map_det (Int.castRingHom ℝ) (sourceCompanion p)
  have h2 : ((sourceCompanion p).map (Int.castRingHom ℝ)).det =
      ((sourceCompanion p).det : ℝ) := by
    exact h.symm.trans (by simp)
  rw [h2]
  exact_mod_cast sourceCompanion_det_ne_zero p

/-- The inverse of the inflation on the ambient target. -/
noncomputable def sourceMTDeflate (p : SourceData) : sourceMTTarget p → sourceMTTarget p :=
  fun z => ((realGreedyCompanion p.rel)⁻¹.mulVec z.1,
    fun i => (primHomeo ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
      (sourceCompanion_det_ne_zero p)).symm (z.2 i))

theorem sourceMTDeflate_continuous (p : SourceData) : Continuous (sourceMTDeflate p) := by
  apply Continuous.prodMk
  · exact (LinearMap.continuous_of_finiteDimensional
      (Matrix.mulVecLin (realGreedyCompanion p.rel)⁻¹)).comp continuous_fst
  · apply continuous_pi
    intro i
    exact (primHomeo ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
      (sourceCompanion_det_ne_zero p)).symm.continuous.comp ((continuous_apply i).comp continuous_snd)

theorem sourceMTDeflate_inflate (p : SourceData) (z : sourceMTTarget p) :
    sourceMTDeflate p (sourceMTInflate p z) = z := by
  apply Prod.ext
  · show (realGreedyCompanion p.rel)⁻¹.mulVec ((realGreedyCompanion p.rel).mulVec z.1) = z.1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (sourceRealCompanion_det_ne_zero p)), Matrix.one_mulVec]
  · funext i
    show (primHomeo ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
      (sourceCompanion_det_ne_zero p)).symm
      (primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p) _ (z.2 i)) = z.2 i
    rw [← primHomeo_apply _ _ (sourceCompanion_det_ne_zero p)]
    exact Homeomorph.symm_apply_apply _ _

theorem sourceMTDeflate_iterate_inflate (p : SourceData) (k : ℕ) (z : sourceMTTarget p) :
    (sourceMTDeflate p)^[k] ((sourceMTInflate p)^[k] z) = z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', sourceMTDeflate_inflate]
    exact ih z

/-- Evaluation at `β` as a linear functional. -/
noncomputable def sourceEvalLin (p : SourceData) : (Fin p.rel.length → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin p.rel.length, (p.domain.β ^ i.val) • (LinearMap.proj i : (Fin p.rel.length → ℝ) →ₗ[ℝ] ℝ)

theorem sourceEvalLin_apply (p : SourceData) (v : Fin p.rel.length → ℝ) :
    sourceEvalLin p v = realEvaluation p.domain.β v := by
  simp [sourceEvalLin, realEvaluation, mul_comm]

theorem source_realEvaluation_companion (p : SourceData) (v : Fin p.rel.length → ℝ) :
    realEvaluation p.domain.β ((realGreedyCompanion p.rel).mulVec v) =
      p.domain.β * realEvaluation p.domain.β v := by
  have h := companion_evaluation_eigen p.rel p.pos (p.domain.embedding p.domain.principal)
    (p.domain.roots _) v
  rw [p.domain.principal_eq, complexPowerEvaluation_real, complexPowerEvaluation_real] at h
  exact_mod_cast h

/-- The stable projection of the multiples `N ℤⁿ` is dense in the stable kernel. -/
theorem source_stable_multiples_dense (p : SourceData) (N : ℕ) (hN : 0 < N)
    (v : Fin p.rel.length → ℝ) (hv : realEvaluation p.domain.β v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin p.rel.length → ℤ, (∀ j, (N : ℤ) ∣ w j) ∧
      ‖powerBasisStableProjection p.domain (fun j => (w j : ℝ)) - v‖ < ε := by
  classical
  set D := p.domain with hD
  set Ar := realGreedyCompanion p.rel with hAr
  let V := LinearMap.ker (sourceEvalLin p)
  have hmemV : ∀ x : Fin p.rel.length → ℝ, x ∈ V ↔ realEvaluation D.β x = 0 := fun x => by
    rw [LinearMap.mem_ker, sourceEvalLin_apply]
  have hpkernel : ∀ x, powerBasisStableProjection D x ∈ V := fun x =>
    (hmemV _).2 (powerBasisStableProjection_kernel D p.law x)
  have hAmem : ∀ x ∈ V, Ar.mulVecLin x ∈ V := by
    intro x hx
    rw [hmemV] at hx ⊢
    rw [Matrix.mulVecLin_apply, source_realEvaluation_companion, hx, mul_zero]
  let f : V →ₗ[ℝ] V := (Ar.mulVecLin).restrict hAmem
  have hf : ∀ x : V, (f x : Fin p.rel.length → ℝ) = Ar.mulVec x := fun x => rfl
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have h1 : Ar.mulVec x = Ar.mulVec y := by
      rw [← hf, ← hf, hxy]
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 (sourceRealCompanion_det_ne_zero p))) h1
  have hflim : ∀ x : V, Tendsto (fun k => (⇑f)^[k] x) atTop (𝓝 0) := by
    intro x
    apply (Topology.IsInducing.subtypeVal).tendsto_nhds_iff.2
    have hit : ∀ k, (((⇑f)^[k] x : V) : Fin p.rel.length → ℝ) = Ar.mulVec^[k] (x : _) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    simpa [Function.comp_def, hit] using
      real_kernel_iterates_tendsto_zero D p.law x.1 ((hmemV _).1 x.2)
  -- the subgroup `π (N ℤⁿ)`
  let h : (Fin p.rel.length → ℤ) →+ V :=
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
  have hh : ∀ w, ((h w : V) : Fin p.rel.length → ℝ) =
      powerBasisStableProjection D (fun j => (N : ℝ) * (w j : ℝ)) := fun w => rfl
  have hcl : closure ((h.range : AddSubgroup V) : Set V) = Set.univ := by
    apply ContractingKronecker.closure_eq_univ_of_contracting_invariant f hfinj hflim h.range
    · rintro _ ⟨w, rfl⟩
      refine ⟨(sourceCompanion p).mulVec w, ?_⟩
      apply Subtype.ext
      rw [hh, hf, hh, ← powerBasisStableProjection_commutes D p.law]
      congr 1
      funext i
      simp only [Matrix.mulVec, dotProduct, sourceRealCompanion_eq, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · refine eq_top_iff.2 fun x _ => ?_
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hx : x = ∑ j : Fin p.rel.length, (x.1 j / N) • h (Pi.single j 1) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul, hh]
        have hsum : ∑ j : Fin p.rel.length, (x.1 j / N) • powerBasisStableProjection D
            (fun k => (N : ℝ) * ((Pi.single j (1 : ℤ) : Fin p.rel.length → ℤ) k : ℝ)) =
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

theorem sourceMTInflate_iterate_fst (p : SourceData) (k : ℕ) (z : sourceMTTarget p) :
    ((sourceMTInflate p)^[k] z).1 = (realGreedyCompanion p.rel).mulVec^[k] z.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', sourceMTInflate, ih]

theorem sourceMTInflate_iterate_snd (p : SourceData) (k : ℕ) (z : sourceMTTarget p)
    (i : Fin (betaPrimes (relationRing p)).length) :
    ((sourceMTInflate p)^[k] z).2 i =
      (primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] (z.2 i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', sourceMTInflate, ih]

theorem source_realEvaluation_iterate (p : SourceData) (k : ℕ) (v : Fin p.rel.length → ℝ) :
    realEvaluation p.domain.β ((realGreedyCompanion p.rel).mulVec^[k] v) =
      p.domain.β ^ k * realEvaluation p.domain.β v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', source_realEvaluation_companion, ih, pow_succ]; ring

/-- **A-grade upgrade: the arithmetic images are dense in the whole relative carrier.** -/
theorem sourceRelativeImagesDense : SourceRelativeImagesDense := by
  classical
  intro p z
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set zv : sourceMTTarget p := z.val with hzv
  have hz0 : realEvaluation p.domain.β zv.1 = 0 := z.2
  have hnodup : (betaPrimes (relationRing p)).Nodup := List.nodup_dedup _
  -- `Γ ⊇ d ℤⁿ`, `d = det W ≠ 0`
  set d : ℤ := (unitShiftMatrix p).det with hd
  have hd0 : d ≠ 0 := unitShiftMatrix_det_ne_zero p
  have hdR : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd0
  have hdpos : (0 : ℝ) < |(d : ℝ)| := lt_of_lt_of_le one_pos hdR
  -- local contraction brings every coordinate into `d •` the compact open image of `ℤ_p^n`
  have hev : ∀ᶠ k in atTop, ∀ i, (primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
      (sourceCompanion_det_ne_zero p))^[k] (zv.2 i) ∈
        ((d : ℚ_[(betaPrimes (relationRing p)).get i]) •
          (mk ((betaPrimes (relationRing p)).get i) (sourceCompanion p) ''
            lattice ((betaPrimes (relationRing p)).get i))) := by
    rw [Filter.eventually_all]
    intro i
    haveI := betaPrime_fact (relationRing p) i
    exact (betaLocal_contracting (relationRing p) p.pos (source_ring_rel0_ne p) i (zv.2 i)).eventually
      ((set_smul_mem_nhds_zero_iff (by exact_mod_cast hd0)).2 (mk_lattice_mem_nhds_zero _ _))
  obtain ⟨k, hk⟩ := hev.exists
  set wk : sourceMTTarget p := (sourceMTInflate p)^[k] zv with hwk
  have hcont : ContinuousAt ((sourceMTDeflate p)^[k]) wk :=
    ((sourceMTDeflate_continuous p).iterate k).continuousAt
  have hGwk : (sourceMTDeflate p)^[k] wk = zv := sourceMTDeflate_iterate_inflate p k zv
  obtain ⟨δ, hδ, hG⟩ := Metric.continuousAt_iff.1 hcont ε hε
  have hx : ∀ i, ∃ x : Fin p.rel.length → ℚ_[(betaPrimes (relationRing p)).get i], ‖x‖ ≤ 1 ∧
      (d : ℚ_[(betaPrimes (relationRing p)).get i]) • mk _ (sourceCompanion p) x = wk.2 i := by
    intro i
    obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hk i
    refine ⟨x, mem_closedBall_zero_iff.1 hx, ?_⟩
    rw [hwk, sourceMTInflate_iterate_snd]
    exact hxe
  choose x hx1 hx2 using hx
  have hwk1 : realEvaluation p.domain.β wk.1 = 0 := by
    rw [hwk, sourceMTInflate_iterate_fst, source_realEvaluation_iterate, hz0, mul_zero]
  have hwkd : realEvaluation p.domain.β ((d : ℝ)⁻¹ • wk.1) = 0 := by
    rw [← sourceEvalLin_apply, map_smul, sourceEvalLin_apply, hwk1, smul_zero]
  -- the stable map on integer vectors
  let s : (Fin p.rel.length → ℤ) →+ (Fin p.rel.length → ℝ) :=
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
  have hP : ∀ a b : Fin p.rel.length → ℝ, realEvaluation p.domain.β a = 0 →
      realEvaluation p.domain.β b = 0 → realEvaluation p.domain.β (a - b) = 0 := by
    intro a b ha hb
    rw [← sourceEvalLin_apply] at ha hb ⊢
    rw [map_sub, ha, hb, sub_zero]
  haveI : ∀ i, Fact ((betaPrimes (relationRing p)).get i).Prime := fun i => betaPrime_fact _ i
  have hδd : 0 < δ / |(d : ℝ)| := div_pos hδ hdpos
  obtain ⟨ZZ, hZ1, hZ2⟩ := joint_approx (fun i => (betaPrimes (relationRing p)).get i)
    (fun a b hab => hnodup.injective_get hab) (sourceCompanion p) s
    (fun v => realEvaluation p.domain.β v = 0) hP hsP
    (fun N hN v hv ε hε => source_stable_multiples_dense p N hN v hv hε) _ hwkd x hx1 hδd
  -- the integer vector `d • ZZ ∈ Γ`, pulled back along `Aᵏ` into the localized return group
  set Zd : Fin p.rel.length → ℤ := fun i => d * ZZ i with hZd
  obtain ⟨q, hq, hqe⟩ := exists_localized_preimage p k (fun i => ((Zd i : ℤ) : ℚ))
    (sourceLocalizedGroup_int_mem p ZZ)
  have hγ : sourceGammaTranslation p (fun i => ((Zd i : ℤ) : ℚ)) =
      (sourceMTInflate p)^[k] (sourceGammaTranslation p q) := by
    rw [← hqe, sourceGammaTranslation_ratAct_iterate]
  have hsZd : s Zd = d • s ZZ := by
    rw [← map_zsmul]; rfl
  have hdist : dist (sourceGammaTranslation p (fun i => ((Zd i : ℤ) : ℚ))) wk < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm]
      have h1 : (sourceGammaTranslation p (fun i => ((Zd i : ℤ) : ℚ))).1 = s Zd := by
        simp [sourceGammaTranslation, s]
      rw [h1, hsZd]
      have h2 : d • s ZZ - wk.1 = (d : ℝ) • (s ZZ - (d : ℝ)⁻¹ • wk.1) := by
        rw [smul_sub, smul_inv_smul₀ (by exact_mod_cast hd0), Int.cast_smul_eq_zsmul]
      rw [h2, norm_smul, Real.norm_eq_abs]
      calc |(d : ℝ)| * ‖s ZZ - (d : ℝ)⁻¹ • wk.1‖ < |(d : ℝ)| * (δ / |(d : ℝ)|) :=
            mul_lt_mul_of_pos_left hZ1 hdpos
        _ = δ := by field_simp
    · rw [dist_pi_lt_iff hδ]
      intro i
      rw [dist_eq_norm, ← hx2 i]
      have h1 : (sourceGammaTranslation p (fun i => ((Zd i : ℤ) : ℚ))).2 i =
          (d : ℚ_[(betaPrimes (relationRing p)).get i]) •
            mk _ (sourceCompanion p) (fun j => ((ZZ j : ℤ) : ℚ_[(betaPrimes (relationRing p)).get i])) := by
        rw [← map_smul]
        simp [sourceGammaTranslation, hZd]
        congr 1
      rw [h1, ← smul_sub, norm_smul]
      have hdp : ‖(d : ℚ_[(betaPrimes (relationRing p)).get i])‖ ≤ 1 := Padic.norm_int_le_one d
      calc ‖(d : ℚ_[(betaPrimes (relationRing p)).get i])‖ *
            ‖mk _ (sourceCompanion p) (fun j => ((ZZ j : ℤ) : ℚ_[(betaPrimes (relationRing p)).get i])) -
              mk _ (sourceCompanion p) (x i)‖
          ≤ 1 * ‖mk _ (sourceCompanion p) (fun j => ((ZZ j : ℤ) : ℚ_[(betaPrimes (relationRing p)).get i])) -
              mk _ (sourceCompanion p) (x i)‖ :=
            mul_le_mul_of_nonneg_right hdp (norm_nonneg _)
        _ < δ / |(d : ℝ)| := by rw [one_mul]; exact hZ2 i
        _ ≤ δ := div_le_self hδ.le hdR
  have hres := hG hdist
  rw [hγ, sourceMTDeflate_iterate_inflate, hGwk] at hres
  refine ⟨sourceArithmeticEmbedding p q, ⟨q, hq, rfl⟩, ?_⟩
  rw [Subtype.dist_eq]
  rw [dist_comm]
  exact hres

theorem sourceArithmeticAmbientUpgrade : SourceArithmeticAmbientUpgrade := by
  intro p
  rw [eq_top_iff]
  intro z _
  have hd := sourceRelativeImagesDense p z
  have hset : sourceArithmeticImages p = (sourceArithmeticSubgroup p : Set (sourceRelativeMTTarget p)) := by
    ext z
    constructor
    · rintro ⟨q, hq, hz⟩
      exact ⟨q, hq, Subtype.ext hz.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [hset] at hd
  exact (sourceArithmeticSubgroup p).le_topologicalClosure |> fun _ => by
    change z ∈ closure ((sourceArithmeticSubgroup p : Set (sourceRelativeMTTarget p)))
    exact hd

/-- **Γ-coverage of the whole relative representation space** (the original MT obligation),
unconditional: no Property (F). -/
theorem sourceMTGammaCoverage : SourceMTGammaCoverage :=
  sourceMTGammaCoverage_of_arithmeticClosure sourceArithmeticGammaCoverage
    sourceArithmeticAmbientUpgrade

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
