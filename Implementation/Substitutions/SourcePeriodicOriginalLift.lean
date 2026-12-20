import Implementation.Substitutions.SourceCoverFibreCarrier
import Implementation.Substitutions.SourceOriginalHistoryCarrier
import Foundations.Substitutions.Dynamics.LocalizedPeriodicLattice

/-! Periodic ACTUAL contact coordinates lift to the unlocalized original
integer letter-image lattice. This is stronger than power-basis integrality
when the original image lattice has nontrivial index. No unit norm or Parry
digit assumption is made. Integrality alone is not a nonzero length-kernel
carrier and is not claimed to prove LCP. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.Spectral Implementation.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open SourcePairReturn

def sourceIntegerWeightLinear (p : SourceData) :
    (Fin p.N → ℤ) →ₗ[ℤ] QCoordinateState p.rel.length where
  toFun := sourceOriginalWeight p
  map_add' := sourceOriginalWeight_add p
  map_smul' c D := by
    change sourceOriginalWeightHom p (c • D)=c • sourceOriginalWeightHom p D
    exact map_zsmul (sourceOriginalWeightHom p) c D

def sourceOriginalIntegerLattice (p : SourceData) : Submodule ℤ (QCoordinateState p.rel.length) :=
  (sourceIntegerWeightLinear p).range

def sourceBetaIntegerLinear (p : SourceData) :
    QCoordinateState p.rel.length →ₗ[ℤ] QCoordinateState p.rel.length :=
  (ratAct (sourceCompanion p)).restrictScalars ℤ

theorem source_integer_weight_transport (p : SourceData) (D : Fin p.N → ℤ) :
    sourceBetaIntegerLinear p (sourceIntegerWeightLinear p D)=
      sourceIntegerWeightLinear p ((incidenceMatrixInt p.sigma).mulVec D) := by
  change ratAct (sourceCompanion p) (sourceOriginalWeight p D)=_
  rw [← rationalBetaMul_eq_ratAct,← sourceOriginalWeight_incidence]
  rfl

theorem source_original_integer_lattice_invariant (p : SourceData) :
    ∀ q ∈ sourceOriginalIntegerLattice p, sourceBetaIntegerLinear p q ∈ sourceOriginalIntegerLattice p := by
  rintro q ⟨D,rfl⟩
  exact ⟨(incidenceMatrixInt p.sigma).mulVec D,(source_integer_weight_transport p D).symm⟩

theorem source_contact_localized_in_original (p : SourceData) (q : PQ p) :
    ∃ n : ℕ, ((sourceBetaIntegerLinear p)^n) q.val ∈ sourceOriginalIntegerLattice p := by
  obtain ⟨n,D,_,equation⟩ := q.property
  refine ⟨n,D,?_⟩
  change sourceOriginalWeight p D=((sourceBetaIntegerLinear p)^n) q.val
  symm
  rw [Module.End.pow_apply]
  change (ratAct (sourceCompanion p))^[n] q.val=sourceOriginalWeight p D
  rw [← rationalBetaPowMul_eq_iterate]
  exact equation

theorem source_digit_in_original_integer_lattice (p : SourceData) (i : pE p) :
    (pdq p i).val ∈ sourceOriginalIntegerLattice p := by
  refine ⟨wordVector ((pL p).get i).pre,?_⟩
  exact sourceOriginalWeight_word p _

/-- The complete accumulated source charge is integral in the ORIGINAL
letter-image lattice, not merely in an arbitrary power-basis lattice. -/
theorem source_contact_iterate_original_error (p : SourceData) (z : PT p)
    (r : PQ p × Fin p.N) (present : r ∈ (sourceTiling p).cov z) (n : ℕ) :
    ((sourceTiling p).pmap^[n] r).1.val-((sourceBetaIntegerLinear p)^n) r.1.val
      ∈ sourceOriginalIntegerLattice p := by
  induction n with
  | zero => simp
  | succ n ih =>
    let current := (sourceTiling p).pmap^[n] r
    have current_present := (sourceTiling p).pmap_iter_mem_cov z n r present
    let edge := (sourceTiling p).pe current current_present.1
    have update := congrArg (fun q : PQ p => q.val)
      ((sourceTiling p).pmap_fst current current_present.1)
    change ((sourceTiling p).pmap current).1.val=
      sourceBetaIntegerLinear p current.1.val-(pdq p edge).val at update
    rw [Function.iterate_succ_apply']
    change ((sourceTiling p).pmap current).1.val-((sourceBetaIntegerLinear p)^(n+1)) r.1.val ∈ _
    rw [update,pow_succ',Module.End.mul_apply]
    have equal : sourceBetaIntegerLinear p current.1.val-(pdq p edge).val-
        sourceBetaIntegerLinear p (((sourceBetaIntegerLinear p)^n) r.1.val)=
      sourceBetaIntegerLinear p (current.1.val-((sourceBetaIntegerLinear p)^n) r.1.val)-(pdq p edge).val := by
      rw [map_sub]
      abel
    rw [equal]
    exact (sourceOriginalIntegerLattice p).sub_mem
      (source_original_integer_lattice_invariant p _ ih) (source_digit_in_original_integer_lattice p edge)

/-- A genuinely periodic contact has NO localization-only denominator.
This is uniform over nonunit and unit sources; no inverse on the original
integer lattice is assumed. -/
theorem periodic_source_contact_has_original_integer_lift (p : SourceData) (z : PT p)
    (r : PQ p × Fin p.N) (present : r ∈ (sourceTiling p).cov z)
    (period : ℕ) (positive : 0<period) (periodic : (sourceTiling p).pmap^[period] r=r) :
    ∃ D : Fin p.N → ℤ, sourceOriginalWeight p D=r.1.val := by
  have error := source_contact_iterate_original_error p z r present period
  rw [periodic] at error
  have congruence : ((sourceBetaIntegerLinear p)^period) r.1.val-r.1.val∈sourceOriginalIntegerLattice p := by
    simpa only [neg_sub] using (sourceOriginalIntegerLattice p).neg_mem error
  exact LocalizedPeriodicLattice.mem_of_localized_periodic (sourceBetaIntegerLinear p)
    (sourceOriginalIntegerLattice p) (source_original_integer_lattice_invariant p) r.1.val
    (source_contact_localized_in_original p r.1) period positive congruence

theorem source_integer_weight_injective_of_irreducible (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ))) :
    Function.Injective (sourceIntegerWeightLinear p) := by
  intro D E same
  have zero : sourceOriginalWeight p (D-E)=0 := by
    change sourceOriginalWeightHom p (D-E)=0
    rw [map_sub]
    exact sub_eq_zero.mpr same
  exact sub_eq_zero.mp (sourceOriginalWeight_kernel_zero_of_irreducible p irreducible zero)

/-- In the hypothesized one-factor case the integer lift is unique, so
the actual source step descends EXACTLY to original incidence plus its
actual integer prefix. The prefix term remains; it is not discarded. -/
theorem source_original_lift_step (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (z : PT p) (r : PQ p × Fin p.N) (present : r ∈ (sourceTiling p).cov z)
    (D E : Fin p.N → ℤ)
    (left : sourceOriginalWeight p D=r.1.val)
    (right : sourceOriginalWeight p E=((sourceTiling p).pmap r).1.val) :
    E=(incidenceMatrixInt p.sigma).mulVec D-
      wordVector ((pL p).get ((sourceTiling p).pe r present.1)).pre := by
  let edge := (sourceTiling p).pe r present.1
  have update := congrArg (fun q : PQ p => q.val) ((sourceTiling p).pmap_fst r present.1)
  change ((sourceTiling p).pmap r).1.val=
    ratAct (sourceCompanion p) r.1.val-wordQ p ((pL p).get edge).pre at update
  rw [← rationalBetaMul_eq_ratAct] at update
  have candidate : sourceOriginalWeight p ((incidenceMatrixInt p.sigma).mulVec D-
      wordVector ((pL p).get edge).pre)=((sourceTiling p).pmap r).1.val := by
    change sourceOriginalWeightHom p (_-_)=_
    rw [map_sub]
    change sourceOriginalWeight p ((incidenceMatrixInt p.sigma).mulVec D)-
      sourceOriginalWeight p (wordVector ((pL p).get edge).pre)=_
    rw [sourceOriginalWeight_incidence,sourceOriginalWeight_word,left]
    exact update.symm
  apply source_integer_weight_injective_of_irreducible p irreducible
  exact right.trans candidate.symm

/-- Both lifts needed by the exact original step exist automatically on
the periodic core; they are not left as per-instance method assumptions. -/
theorem periodic_source_original_step (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (z : PT p) (r : PQ p × Fin p.N) (present : r ∈ (sourceTiling p).cov z)
    (period : ℕ) (positive : 0<period) (periodic : (sourceTiling p).pmap^[period] r=r) :
    ∃ D E : Fin p.N → ℤ,
      sourceOriginalWeight p D=r.1.val ∧ sourceOriginalWeight p E=((sourceTiling p).pmap r).1.val ∧
      E=(incidenceMatrixInt p.sigma).mulVec D-
        wordVector ((pL p).get ((sourceTiling p).pe r present.1)).pre := by
  obtain ⟨D,hD⟩ := periodic_source_contact_has_original_integer_lift p z r present period positive periodic
  have next_present := (sourceTiling p).pmap_mem_cov z r present
  have next_periodic : (sourceTiling p).pmap^[period] ((sourceTiling p).pmap r)=(sourceTiling p).pmap r := by
    calc
      _ = (sourceTiling p).pmap^[period+1] r := (Function.iterate_succ_apply _ _ _).symm
      _ = (sourceTiling p).pmap ((sourceTiling p).pmap^[period] r) := Function.iterate_succ_apply' _ _ _
      _ = _ := by rw [periodic]
  obtain ⟨E,hE⟩ := periodic_source_contact_has_original_integer_lift p _ _ next_present period positive next_periodic
  exact ⟨D,E,hD,hE,source_original_lift_step p irreducible z r present D E hD hE⟩

theorem multiple_source_has_periodic_original_data (p : SourceData) (multiple : 1<pmult p) :
    ∃ w : PT p, w ∈ (sourceTiling p).Off ∧
      ∃ r ∈ (sourceTiling p).cov w, ∃ s ∈ (sourceTiling p).cov w,
        r≠s ∧ ∃ period : ℕ, 0<period ∧
          (sourceTiling p).pmap^[period] r=r ∧ (sourceTiling p).pmap^[period] s=s ∧
          ∃ D E : Fin p.N → ℤ, sourceOriginalWeight p D=r.1.val ∧ sourceOriginalWeight p E=s.1.val := by
  obtain ⟨w,off,r,hr,s,hs,distinct,period,positive,rperiod,speriod⟩ :=
    multiple_source_has_periodic_contacts p multiple
  obtain ⟨D,hD⟩ := periodic_source_contact_has_original_integer_lift p w r hr period positive rperiod
  obtain ⟨E,hE⟩ := periodic_source_contact_has_original_integer_lift p w s hs period positive speriod
  exact ⟨w,off,r,hr,s,hs,distinct,period,positive,rperiod,speriod,D,E,hD,hE⟩

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
