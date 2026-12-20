import Implementation.Substitutions.SourceTilingConfigurations
import Foundations.Spectral.PowerBasisStableSeries

/-! Relation-parametric, two-sided geometric inflation hierarchies. Parent
addresses are actual occurrences in the computed substitution, not supplied
solenoid coordinates or a presumed measure-conjugacy. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.Geometry Foundations.Spectral
open Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev hierarchySigma (p : ParrySourceParam) := derivedSubstitution (parrySchema.at () ()) p
abbrev hierarchyRing (p : ParrySourceParam) : ExactPowerBasisRing := ⟨p.rel.length,p.rel.map Neg.neg⟩

/-- Each level is a whole legal real-line configuration. A parent address
identifies the actual child occurrence and its physical prefix displacement.
This avoids the empty finite-word-history model. -/
structure InflationHierarchy (p : ParrySourceParam) where
  configuration : ℕ → TilingConfiguration p
  parent : ℕ → ℤ → ℤ
  occurrence : ℕ → ℤ → PrefixSuffixStep (Fin p.scan.N)
  occurrence_valid : ∀ k i, (occurrence k i).Valid (hierarchySigma p)
  child_label : ∀ k i, (occurrence k i).letter = (configuration k).label i
  parent_label : ∀ k i, (occurrence k i).parent = (configuration (k+1)).label (parent k i)
  vertex_refinement : ∀ k i, (configuration k).endpoint i =
    p.domain.β * (configuration (k+1)).endpoint (parent k i) +
      realEvaluation p.domain.β (vectorReal (hierarchyRing p)
        ((occurrence k i).powerBasisDigit p.rel.length p.weight))

def InflationHierarchy.ancestor {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) : ℕ → ℤ
  | 0 => mark
  | k+1 => H.parent k (H.ancestor mark k)

def InflationHierarchy.address {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) := H.occurrence k (H.ancestor mark k)

noncomputable def InflationHierarchy.digit {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) := vectorReal (hierarchyRing p)
      ((H.address mark k).powerBasisDigit p.rel.length p.weight)

noncomputable def InflationHierarchy.vertex {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) := (H.configuration k).endpoint (H.ancestor mark k)

theorem InflationHierarchy.vertex_step {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : H.vertex mark k = p.domain.β*H.vertex mark (k+1) +
      realEvaluation p.domain.β (H.digit mark k) := H.vertex_refinement k _

noncomputable def InflationHierarchy.stableTerm {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k j : ℕ) := powerBasisStableProjection p.domain
      ((realGreedyCompanion p.rel).mulVec^[j] (H.digit mark (k+j)))

theorem InflationHierarchy.stableTerm_summable {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : Summable (H.stableTerm mark k) :=
  stable_prefix_series_summable p.domain p.law (finAlphabetTable p.scan.N)
    (hierarchySigma p) p.weight (fun j => H.address mark (k+j))
    (fun j => H.occurrence_valid _ _)

noncomputable def InflationHierarchy.stableAddress {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) := ∑' j, H.stableTerm mark k j

theorem InflationHierarchy.stableAddress_step {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : H.stableAddress mark k =
      powerBasisStableProjection p.domain (H.digit mark k) +
      (realGreedyCompanion p.rel).mulVec (H.stableAddress mark (k+1)) := by
  let A : (Fin p.rel.length → ℝ) →L[ℝ] (Fin p.rel.length → ℝ) :=
    ⟨(realGreedyCompanion p.rel).mulVecLin,LinearMap.continuous_of_finiteDimensional _⟩
  have he (j : ℕ) : H.stableTerm mark k (j+1) = A (H.stableTerm mark (k+1) j) := by
    unfold stableTerm
    rw [Function.iterate_succ_apply',powerBasisStableProjection_commutes p.domain p.law]
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    rfl
  rw [stableAddress,(H.stableTerm_summable mark k).tsum_eq_zero_add]
  simp only [stableTerm,Function.iterate_zero,Nat.add_zero]
  rw [show (fun j => powerBasisStableProjection p.domain
      ((realGreedyCompanion p.rel).mulVec^[j+1] (H.digit mark (k+(j+1))))) =
      (fun j => A (H.stableTerm mark (k+1) j)) from funext he]
  rw [← A.map_tsum (H.stableTerm_summable mark (k+1))]
  rfl

theorem projection_direction (p : ParrySourceParam) (v : Fin p.rel.length → ℝ) :
    powerBasisStableProjection p.domain v = v-realEvaluation p.domain.β v • (direction p).vector := by
  funext i
  change v i-(realEvaluation p.domain.β v / realEvaluation p.domain.β (principalRight p.domain)) *
    principalRight p.domain i = v i-realEvaluation p.domain.β v *
      ((realEvaluation p.domain.β (principalRight p.domain))⁻¹ * principalRight p.domain i)
  rw [div_eq_mul_inv]
  ring

noncomputable def InflationHierarchy.lift {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) := H.vertex mark k • (direction p).vector + H.stableAddress mark k

/-- The bonding defect is the exact integral prefix, not a guessed phase. -/
theorem InflationHierarchy.lift_bond {p : ParrySourceParam} (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : (realGreedyCompanion p.rel).mulVec (H.lift mark (k+1)) =
      H.lift mark k-H.digit mark k := by
  rw [lift,Matrix.mulVec_add,Matrix.mulVec_smul]
  have hd : (realGreedyCompanion p.rel).mulVec (direction p).vector =
      p.domain.β • (direction p).vector := by
    rw [← companion_real]
    exact (direction p).eigen
  rw [hd]
  have hs := H.stableAddress_step mark k
  rw [projection_direction] at hs
  unfold lift
  rw [H.vertex_step mark k,hs]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A concrete coordinate map of an actual marked geometric hierarchy.
Descent to unmarked configurations is a separate mark-independence proof. -/
noncomputable def hierarchyPhase (p : ParrySourceParam) (H : InflationHierarchy p)
    (mark : ℤ) : PhaseSpace p where
  coord k i := (H.lift mark k i : UnitAddCircle)
  bond k := by
    rw [CompanionSolenoid.torusEnd_real,companion_real,H.lift_bond mark k]
    funext i
    rw [Pi.sub_apply,QuotientAddGroup.mk_sub]
    have hz : ((H.digit mark k i : ℝ) : UnitAddCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
      exact ⟨zcoeff ((H.address mark k).powerBasisDigit p.rel.length p.weight) i.val,
        by simp [InflationHierarchy.digit,vectorReal,zsmul_eq_mul]⟩
    rw [hz,sub_zero]

noncomputable def translateHierarchy (p : ParrySourceParam) (t : ℝ)
    (H : InflationHierarchy p) : InflationHierarchy p where
  configuration k := translateConfiguration p ((p.domain.β^k)⁻¹*t) (H.configuration k)
  parent := H.parent
  occurrence := H.occurrence
  occurrence_valid := H.occurrence_valid
  child_label := H.child_label
  parent_label := H.parent_label
  vertex_refinement := by
    intro k i
    change (H.configuration k).endpoint i+(p.domain.β^k)⁻¹*t =
      p.domain.β*((H.configuration (k+1)).endpoint (H.parent k i)+(p.domain.β^(k+1))⁻¹*t)+_
    rw [H.vertex_refinement k i]
    have hb : p.domain.β ≠ 0 := ne_of_gt (lt_trans zero_lt_one p.domain.one_lt)
    rw [pow_succ,mul_inv_rev]
    field_simp [hb]
    ring

theorem translateHierarchy_ancestor (p : ParrySourceParam) (t : ℝ) (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : (translateHierarchy p t H).ancestor mark k = H.ancestor mark k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [InflationHierarchy.ancestor,translateHierarchy] using congrArg (H.parent k) ih

theorem translateHierarchy_address (p : ParrySourceParam) (t : ℝ) (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : (translateHierarchy p t H).address mark k = H.address mark k := by
  simp only [InflationHierarchy.address,translateHierarchy_ancestor]
  rfl

theorem translateHierarchy_stableAddress (p : ParrySourceParam) (t : ℝ) (H : InflationHierarchy p)
    (mark : ℤ) (k : ℕ) : (translateHierarchy p t H).stableAddress mark k = H.stableAddress mark k := by
  unfold InflationHierarchy.stableAddress
  congr 1
  funext j
  simp only [InflationHierarchy.stableTerm,InflationHierarchy.digit,translateHierarchy_address]

theorem hierarchyPhase_translation (p : ParrySourceParam) (t : ℝ) (H : InflationHierarchy p)
    (mark : ℤ) : hierarchyPhase p (translateHierarchy p t H) mark =
      (flow p).act t (hierarchyPhase p H mark) := by
  apply NaturalExtension.ext_coord
  intro k
  funext i
  change (((translateHierarchy p t H).vertex mark k • (direction p).vector +
      (translateHierarchy p t H).stableAddress mark k) i : UnitAddCircle) = _
  rw [translateHierarchy_stableAddress]
  have hv : (translateHierarchy p t H).vertex mark k =
      H.vertex mark k+(p.domain.β^k)⁻¹*t := by
    unfold InflationHierarchy.vertex
    rw [translateHierarchy_ancestor]
    rfl
  rw [hv]
  change (((H.vertex mark k+(p.domain.β^k)⁻¹*t)*(direction p).vector i+
      H.stableAddress mark k i : ℝ) : UnitAddCircle) =
    ((H.vertex mark k*(direction p).vector i+H.stableAddress mark k i : ℝ) : UnitAddCircle)+_
  rw [← QuotientAddGroup.mk_add]
  congr 1
  dsimp only [direction]
  ring

theorem hierarchy_coordinate_eigenfunction (p : ParrySourceParam) (r : FrequencyRequest)
    (t : ℝ) (H : InflationHierarchy p) (mark : ℤ) :
    character p r (hierarchyPhase p (translateHierarchy p t H) mark) =
      circleCharacter (CompanionSolenoid.frequency (companion p) (direction p)
        r.level (coefficients p r)) t * character p r (hierarchyPhase p H mark) := by
  rw [hierarchyPhase_translation]
  exact character_eigenfunction p r t _

end Implementation.Substitutions.SourceCoordinates
