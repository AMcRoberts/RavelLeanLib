import Implementation.Substitutions.ParryCoverage
import Foundations.Spectral.PowerBasisStableContraction

/-! Positivity density on H by a contracting arithmetic shift. -/
namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.Spectral.RationalLyapunov Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem parryMTInflate_iterates_tendsto_zero (p : ParrySourceParam)
    (z : parryMTTarget p) (hz : realEvaluation p.domain.β z.1 = 0) :
    Tendsto (fun n => (parryMTInflate p)^[n] z) atTop (nhds 0) := by
  have hf (n : ℕ) : ((parryMTInflate p)^[n] z).1 =
      (realGreedyCompanion p.1).mulVec^[n] z.1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',parryMTInflate,ih]
  have hl (n : ℕ) (i : Fin (betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).length) :
      ((parryMTInflate p)^[n] z).2 i =
        (primAct ((betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).get i)
          (betaCompanionMatrix ⟨p.1.length,p.1.map Neg.neg⟩)
          (companion_det_ne_zero _ p.pos (parry_ring_rel0_ne p)))^[n] (z.2 i) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',parryMTInflate,ih]
  have harch : Tendsto (fun n => ((parryMTInflate p)^[n] z).1) atTop (nhds 0) := by
    simpa only [hf] using real_kernel_iterates_tendsto_zero p.domain p.law z.1 hz
  have hlocal : Tendsto (fun n => ((parryMTInflate p)^[n] z).2) atTop (nhds 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [hl,Pi.zero_apply] using betaLocal_contracting
      ⟨p.1.length,p.1.map Neg.neg⟩ p.pos (parry_ring_rel0_ne p) i (z.2 i)
  exact harch.prodMk_nhds hlocal

def parryUnitShiftState (p : ParrySourceParam) (n : ℕ) : StrandLattice (Fin p.scan.N) :=
  (incidenceMatrixInt p.sigma).mulVec^[n] (basisVector ⟨0,p.scan_pos⟩)

def parryUnitShift (p : ParrySourceParam) (n : ℕ) : QCoordinateState p.1.length :=
  rationalizeZVector p.1.length (parryWeightedBase p (parryUnitShiftState p n))

theorem parryUnitShiftState_succ (p : ParrySourceParam) (n : ℕ) :
    parryUnitShiftState p (n+1) =
      (incidenceMatrixInt p.sigma).mulVec (parryUnitShiftState p n) := by
  unfold parryUnitShiftState
  rw [Function.iterate_succ_apply']

theorem parryUnitShift_mem (p : ParrySourceParam) (n : ℕ) :
    parryUnitShift p n ∈ parryLocalizedGroup p := by
  refine ⟨0,parryUnitShiftState p n,?_,rfl⟩
  rw [p.derived_returnLattice () ()]
  trivial

theorem parryUnitShift_point (p : ParrySourceParam) (n : ℕ) :
    (parryArithmeticEmbedding p (parryUnitShift p n)).val =
      (parryMTInflate p)^[n] (parryMTPoint p (basisVector ⟨0,p.scan_pos⟩)) := by
  have he : (parryArithmeticEmbedding p (parryUnitShift p n)).val =
      parryMTPoint p (parryUnitShiftState p n) := by
    rw [parryMTPoint_formula]
    apply Prod.ext
    · change powerBasisStableProjection p.domain _ = _
      congr 1
    · funext i
      change Foundations.Spectral.BetaPrimary.mk _ _ _ = Foundations.Spectral.BetaPrimary.mk _ _ _
      congr 1
  rw [he]
  clear he
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parryUnitShiftState_succ,parryMTPoint_incidence,ih,Function.iterate_succ_apply']

theorem parryUnitShift_contracts (p : ParrySourceParam) :
    Tendsto (fun n => parryArithmeticEmbedding p (parryUnitShift p n)) atTop (nhds 0) := by
  apply (Topology.IsInducing.subtypeVal.tendsto_nhds_iff).mpr
  simpa only [Function.comp_def,parryUnitShift_point,ZeroMemClass.coe_zero] using
    parryMTInflate_iterates_tendsto_zero p (parryMTPoint p (basisVector ⟨0,p.scan_pos⟩))
      (parryMTPoint_stable_kernel p _)

theorem parryUnitShift_beta (p : ParrySourceParam) (n : ℕ) :
    parryUnitShift p (n+1) = rationalBetaMul (parrySchema.basis () () p) (parryUnitShift p n) := by
  have hw : ExactWeightTransportValid ⟨p.1.length,p.1.map Neg.neg⟩ p.sigma p.weight := by
    have h := p.derived_weightTransport () ()
    rw [parrySchema_derivedSubstitution] at h
    exact h
  have ht := latticePowerBasisVector_incidence_of_weightTransport
    ⟨p.1.length,p.1.map Neg.neg⟩ (finAlphabetTable p.scan.N) p.sigma p.weight hw
    (parryUnitShiftState p n)
  simp only [parryUnitShift,parryUnitShiftState_succ,parryWeightedBase]
  change rationalizeZVector p.1.length
    (latticePowerBasisVector p.1.length (finAlphabetTable p.scan.N) p.weight
      ((incidenceMatrixInt p.sigma).mulVec (parryUnitShiftState p n))) = _
  rw [ht]
  exact (rationalBetaMul_rationalizeZVector ⟨p.1.length,p.1.map Neg.neg⟩
    (parryWeightedBase p (parryUnitShiftState p n))).symm

theorem parryUnitShift_value (p : ParrySourceParam) (n : ℕ) :
    (p.expanding () ()).value (parryUnitShift p n) =
      (p.perronData () ()).lam^n*(p.perronData () ()).omega_dual ⟨0,p.scan_pos⟩ := by
  induction n with
  | zero =>
    change (p.expanding () ()).value
      (rationalizeZVector p.1.length
        (latticePowerBasisVector p.1.length (finAlphabetTable p.scan.N) p.weight
          (basisVector ⟨0,p.scan_pos⟩))) = _
    rw [latticePowerBasisVector_basis]
    have he : rationalizeZVector p.1.length (znormalize p.1.length (p.weight ⟨0,p.scan_pos⟩)) =
        rationalizeZVector p.1.length (p.weight ⟨0,p.scan_pos⟩) := by
      funext i
      simp only [rationalizeZVector_apply,zcoeff_znormalize_of_lt _ _ _ i.isLt]
    rw [he]
    have h := (p.expanding () ()).letter ⟨0,p.scan_pos⟩
    change (p.expanding () ()).value
      (rationalizeZVector p.1.length (p.weight ⟨0,p.scan_pos⟩)) = _ at h
    simpa using h
  | succ n ih =>
    rw [parryUnitShift_beta,(p.expanding () ()).beta,ih,pow_succ]
    ring

theorem parryUnitShift_expands (p : ParrySourceParam) :
    Tendsto (fun n => (p.expanding () ()).value (parryUnitShift p n)) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (p.perronData () ()).lam_gt_one).atTop_mul_const
    ((p.perronData () ()).omega_dual_pos ⟨0,p.scan_pos⟩)
  simpa only [parryUnitShift_value] using h

theorem parry_positive_image_closure (p : ParrySourceParam) :
    closure (parryArithmeticEmbedding p ''
      {q | q ∈ parryLocalizedGroup p ∧ 0 ≤ (p.expanding () ()).value q}) =
        (parryArithmeticClosure p : Set (parryRelativeMTTarget p)) := by
  have h := positive_image_closure_of_shifts (parryLocalizedGroup p) (parryArithmeticEmbedding p)
    (p.expanding () ()).value.toAddMonoidHom (parryUnitShift p)
    (parryUnitShift_mem p) (parryUnitShift_contracts p) (parryUnitShift_expands p)
  change closure (parryArithmeticEmbedding p ''
      {q | q ∈ parryLocalizedGroup p ∧ 0 ≤ (p.expanding () ()).value q}) =
    closure (parryArithmeticEmbedding p '' (parryLocalizedGroup p : Set _)) at h
  exact h.trans rfl

theorem parryPositiveLocalizedDensity : ParryPositiveLocalizedDensity := by
  intro p
  have he : Subtype.val '' parryArithmeticPositiveImages p =
      parryArithmeticEmbedding p ''
        {q | q ∈ parryLocalizedGroup p ∧ 0 ≤ (p.expanding () ()).value q} := by
    ext z
    constructor
    · rintro ⟨x,⟨q,hq,hpos,hval⟩,rfl⟩
      exact ⟨q,⟨hq,hpos⟩,Subtype.ext hval.symm⟩
    · rintro ⟨q,⟨hq,hpos⟩,rfl⟩
      exact ⟨⟨parryArithmeticEmbedding p q,parryArithmeticEmbedding_mem p hq⟩,
        ⟨q,hq,hpos,rfl⟩,rfl⟩
  rw [dense_iff_closure_eq]
  ext z
  rw [closure_subtype,he,parry_positive_image_closure]
  simp only [Set.mem_preimage,Set.mem_univ,iff_true]
  exact z.property

#eval (ParrySourceParam.ofClassification [1,1] 24).map fun p =>
  (List.range 4).map fun n => List.ofFn (parryUnitShift p n)
#eval (ParrySourceParam.ofClassification [-1,3] 24).map fun p =>
  (List.range 4).map fun n => List.ofFn (parryUnitShift p n)
#eval (ParrySourceParam.ofClassification [2,3] 24).map fun p =>
  (List.range 4).map fun n => List.ofFn (parryUnitShift p n)

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
