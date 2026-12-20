import Implementation.Substitutions.SourceCoverage
import Foundations.Spectral.PowerBasisStableContraction

/-! Positivity density on H by a contracting arithmetic shift. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.Spectral.RationalLyapunov Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sourceMTInflate_iterates_tendsto_zero (p : SourceData)
    (z : sourceMTTarget p) (hz : realEvaluation p.domain.β z.1 = 0) :
    Tendsto (fun n => (sourceMTInflate p)^[n] z) atTop (nhds 0) := by
  have hf (n : ℕ) : ((sourceMTInflate p)^[n] z).1 =
      (realGreedyCompanion p.1).mulVec^[n] z.1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',sourceMTInflate,ih]
  have hl (n : ℕ) (i : Fin (betaPrimes p.ring).length) :
      ((sourceMTInflate p)^[n] z).2 i =
        (primAct ((betaPrimes p.ring).get i)
          (betaCompanionMatrix p.ring)
          (companion_det_ne_zero _ p.pos (source_ring_rel0_ne p)))^[n] (z.2 i) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',sourceMTInflate,ih]
  have harch : Tendsto (fun n => ((sourceMTInflate p)^[n] z).1) atTop (nhds 0) := by
    simpa only [hf] using real_kernel_iterates_tendsto_zero p.domain p.law z.1 hz
  have hlocal : Tendsto (fun n => ((sourceMTInflate p)^[n] z).2) atTop (nhds 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [hl,Pi.zero_apply] using betaLocal_contracting
      p.ring p.pos (source_ring_rel0_ne p) i (z.2 i)
  exact harch.prodMk_nhds hlocal

/-- The first letter of the image of letter `0`: its basis vector is the prefix vector
`wordVector ((σ 0).take 1)`, hence a legal return. -/
def unitLetter (p : SourceData) : Fin p.N :=
  (p.sigma ⟨0,p.N_pos⟩).head (p.nonErasing.image_ne_nil _)

theorem unitLetter_mem_returnLattice (p : SourceData) :
    basisVector (unitLetter p) ∈ SubstitutionRecurrence.returnLattice p.sigma := by
  have h := p.prefixReturns ⟨0,p.N_pos⟩ 1
  unfold unitLetter
  obtain ⟨a, as, hl⟩ := List.exists_cons_of_ne_nil (p.nonErasing.image_ne_nil ⟨0,p.N_pos⟩)
  simp only [hl, List.take_succ_cons, List.take_zero, List.head_cons] at h ⊢
  simpa [wordVector_singleton] using h

def sourceUnitShiftState (p : SourceData) (n : ℕ) : StrandLattice (Fin p.N) :=
  (incidenceMatrixInt p.sigma).mulVec^[n] (basisVector (unitLetter p))

def sourceUnitShift (p : SourceData) (n : ℕ) : QCoordinateState p.rel.length :=
  rationalizeZVector p.rel.length (sourceWeightedBase p (sourceUnitShiftState p n))

theorem sourceUnitShiftState_succ (p : SourceData) (n : ℕ) :
    sourceUnitShiftState p (n+1) =
      (incidenceMatrixInt p.sigma).mulVec (sourceUnitShiftState p n) := by
  unfold sourceUnitShiftState
  rw [Function.iterate_succ_apply']

theorem sourceUnitShift_mem (p : SourceData) (n : ℕ) :
    sourceUnitShift p n ∈ sourceLocalizedGroup p := by
  refine ⟨0,sourceUnitShiftState p n,?_,rfl⟩
  induction n with
  | zero => exact unitLetter_mem_returnLattice p
  | succ n ih =>
    rw [sourceUnitShiftState_succ]
    exact SubstitutionRecurrence.incidence_mem_returnLattice p.nonErasing ih

theorem sourceUnitShift_point (p : SourceData) (n : ℕ) :
    (sourceArithmeticEmbedding p (sourceUnitShift p n)).val =
      (sourceMTInflate p)^[n] (sourceMTPoint p (basisVector (unitLetter p))) := by
  have he : (sourceArithmeticEmbedding p (sourceUnitShift p n)).val =
      sourceMTPoint p (sourceUnitShiftState p n) := by
    rw [sourceMTPoint_formula]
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
    rw [sourceUnitShiftState_succ,sourceMTPoint_incidence,ih,Function.iterate_succ_apply']

theorem sourceUnitShift_contracts (p : SourceData) :
    Tendsto (fun n => sourceArithmeticEmbedding p (sourceUnitShift p n)) atTop (nhds 0) := by
  apply (Topology.IsInducing.subtypeVal.tendsto_nhds_iff).mpr
  simpa only [Function.comp_def,sourceUnitShift_point,ZeroMemClass.coe_zero] using
    sourceMTInflate_iterates_tendsto_zero p (sourceMTPoint p (basisVector (unitLetter p)))
      (sourceMTPoint_stable_kernel p _)

theorem sourceUnitShift_beta (p : SourceData) (n : ℕ) :
    sourceUnitShift p (n+1) = rationalBetaMul (p.ring) (sourceUnitShift p n) := by
  have hw : ExactWeightTransportValid p.ring p.sigma p.weight := p.weightTransport
  have ht := latticePowerBasisVector_incidence_of_weightTransport
    p.ring (finAlphabetTable p.N) p.sigma p.weight hw
    (sourceUnitShiftState p n)
  simp only [sourceUnitShift,sourceUnitShiftState_succ,sourceWeightedBase]
  change rationalizeZVector p.rel.length
    (latticePowerBasisVector p.rel.length (finAlphabetTable p.N) p.weight
      ((incidenceMatrixInt p.sigma).mulVec (sourceUnitShiftState p n))) = _
  rw [ht]
  exact (rationalBetaMul_rationalizeZVector p.ring
    (sourceWeightedBase p (sourceUnitShiftState p n))).symm

theorem sourceUnitShift_value (p : SourceData) (n : ℕ) :
    p.expanding.value (sourceUnitShift p n) =
      p.perronData.lam^n*p.perronData.omega_dual (unitLetter p) := by
  induction n with
  | zero =>
    change p.expanding.value
      (rationalizeZVector p.rel.length
        (latticePowerBasisVector p.rel.length (finAlphabetTable p.N) p.weight
          (basisVector (unitLetter p)))) = _
    rw [latticePowerBasisVector_basis]
    have he : rationalizeZVector p.rel.length (znormalize p.rel.length (p.weight (unitLetter p))) =
        rationalizeZVector p.rel.length (p.weight (unitLetter p)) := by
      funext i
      simp only [rationalizeZVector_apply,zcoeff_znormalize_of_lt _ _ _ i.isLt]
    rw [he]
    have h := p.expanding.letter (unitLetter p)
    change p.expanding.value
      (rationalizeZVector p.rel.length (p.weight (unitLetter p))) = _ at h
    simpa using h
  | succ n ih =>
    rw [sourceUnitShift_beta,p.expanding.beta,ih,pow_succ]
    ring

theorem sourceUnitShift_expands (p : SourceData) :
    Tendsto (fun n => p.expanding.value (sourceUnitShift p n)) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt p.perronData.lam_gt_one).atTop_mul_const
    (p.perronData.omega_dual_pos (unitLetter p))
  have hv : (fun n => p.expanding.value (sourceUnitShift p n)) =
      fun n => p.perronData.lam ^ n * p.perronData.omega_dual (unitLetter p) :=
    funext (sourceUnitShift_value p)
  rw [hv]; exact h

theorem source_positive_image_closure (p : SourceData) :
    closure (sourceArithmeticEmbedding p ''
      {q | q ∈ sourceLocalizedGroup p ∧ 0 ≤ p.expanding.value q}) =
        (sourceArithmeticClosure p : Set (sourceRelativeMTTarget p)) := by
  have h := positive_image_closure_of_shifts (sourceLocalizedGroup p) (sourceArithmeticEmbedding p)
    p.expanding.value.toAddMonoidHom (sourceUnitShift p)
    (sourceUnitShift_mem p) (sourceUnitShift_contracts p) (sourceUnitShift_expands p)
  change closure (sourceArithmeticEmbedding p ''
      {q | q ∈ sourceLocalizedGroup p ∧ 0 ≤ p.expanding.value q}) =
    closure (sourceArithmeticEmbedding p '' (sourceLocalizedGroup p : Set _)) at h
  exact h.trans rfl

theorem sourcePositiveLocalizedDensity : SourcePositiveLocalizedDensity := by
  intro p
  have he : Subtype.val '' sourceArithmeticPositiveImages p =
      sourceArithmeticEmbedding p ''
        {q | q ∈ sourceLocalizedGroup p ∧ 0 ≤ p.expanding.value q} := by
    ext z
    constructor
    · rintro ⟨x,⟨q,hq,hpos,hval⟩,rfl⟩
      exact ⟨q,⟨hq,hpos⟩,Subtype.ext hval.symm⟩
    · rintro ⟨q,⟨hq,hpos⟩,rfl⟩
      exact ⟨⟨sourceArithmeticEmbedding p q,sourceArithmeticEmbedding_mem p hq⟩,
        ⟨q,hq,hpos,rfl⟩,rfl⟩
  rw [dense_iff_closure_eq]
  ext z
  rw [closure_subtype,he,source_positive_image_closure]
  simp only [Set.mem_preimage,Set.mem_univ,iff_true]
  exact z.property

-- #eval (ParrySourceParam.ofClassification [1,1] 24).map fun p =>
--   (List.range 4).map fun n => List.ofFn (sourceUnitShift p n)
-- #eval (ParrySourceParam.ofClassification [-1,3] 24).map fun p =>
--   (List.range 4).map fun n => List.ofFn (sourceUnitShift p n)
-- #eval (ParrySourceParam.ofClassification [2,3] 24).map fun p =>
--   (List.range 4).map fun n => List.ofFn (sourceUnitShift p n)
-- 
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
