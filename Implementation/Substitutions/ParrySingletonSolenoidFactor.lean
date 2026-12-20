import Implementation.Substitutions.ParrySingletonHierarchy
import Foundations.Substitutions.Geometry.StableIntegerSeparation

/-! Concrete factor on the inflation hierarchy of singleton Parry tilings.
Every coordinate is a genuine unindexed labelled interval configuration.
The seed includes all inflation levels, rather than only its periodic
level-zero configuration. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Spectral.RationalLyapunov Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem singleton_degree_one (p : ParrySourceParam) (hN : p.scan.N = 1) : p.rel.length = 1 := by
  by_contra h
  have hdeg : 2 ≤ p.rel.length := by have := p.pos; omega
  have hirr := greedyDomain_beta_irrational p.domain p.law.1 hdeg
  apply hirr
  refine ⟨(p.scan.digits.getD 0 0 : ℚ),?_⟩
  simpa using (singleton_beta p hN).symm

def singletonBasisIndex (p : ParrySourceParam) : Fin p.rel.length := ⟨0,p.pos⟩

theorem singleton_basis_eq (p : ParrySourceParam) (hN : p.scan.N = 1)
    (i : Fin p.rel.length) : i = singletonBasisIndex p := by
  apply Fin.ext
  have := i.isLt
  have := singleton_degree_one p hN
  simp only [singletonBasisIndex]
  omega

theorem singleton_basis_univ (p : ParrySourceParam) (hN : p.scan.N = 1) :
    (Finset.univ : Finset (Fin p.rel.length)) = {singletonBasisIndex p} := by
  ext i
  simp [singleton_basis_eq p hN i]

theorem singleton_direction_one (p : ParrySourceParam) (hN : p.scan.N = 1)
    (i : Fin p.rel.length) : (direction p).vector i = 1 := by
  have h := direction_height_one p
  unfold realEvaluation at h
  rw [singleton_basis_univ p hN] at h
  simp only [Finset.sum_singleton,singletonBasisIndex,pow_zero,mul_one] at h
  rw [singleton_basis_eq p hN i]
  exact h

theorem singleton_companion_entry (p : ParrySourceParam) (hN : p.scan.N = 1)
    (i j : Fin p.rel.length) :
    (companion p) i j = (p.scan.digits.getD 0 0 : ℤ) := by
  have h := congrFun (direction p).eigen i
  change (∑ j, ((companion p) i j : ℝ)*(direction p).vector j) =
    p.domain.β*(direction p).vector i at h
  rw [singleton_basis_univ p hN,Finset.sum_singleton] at h
  simp only [singleton_direction_one p hN,mul_one] at h
  rw [singleton_beta p hN] at h
  rw [singleton_basis_eq p hN j]
  exact_mod_cast h

noncomputable def singletonInflation (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C : PhysicalTiling p) : PhysicalTiling p :=
  (singletonCircleEquiv p hN).symm
    ((p.scan.digits.getD 0 0 : ℤ) • singletonOrigin p hN C)

theorem singleton_inflation_origin (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C : PhysicalTiling p) : singletonOrigin p hN (singletonInflation p hN C) =
    (p.scan.digits.getD 0 0 : ℤ) • singletonOrigin p hN C :=
  (singletonCircleEquiv p hN).apply_symm_apply _

/-- This map is the actual tile substitution: a vertex a becomes beta*a,
and `singleton_refinement_tiles` verifies all M child vertices in between. -/
theorem singletonInflation_periodic (p : ParrySourceParam) (hN : p.scan.N = 1) (a : ℝ) :
    singletonInflation p hN (Quotient.mk _ (periodicConfiguration p hN a)) =
      Quotient.mk _ (periodicConfiguration p hN (p.domain.β*a)) := by
  apply (singletonCircleEquiv p hN).injective
  change singletonOrigin p hN (singletonInflation p hN (Quotient.mk _ (periodicConfiguration p hN a))) = _
  rw [singleton_inflation_origin]
  have ho : ∀ b : ℝ, singletonOrigin p hN (Quotient.mk _ (periodicConfiguration p hN b)) =
      (b : UnitAddCircle) := by
    intro b
    change ((b + (0 : ℤ) : ℝ) : UnitAddCircle) = (b : UnitAddCircle)
    simp
  change (p.scan.digits.getD 0 0 : ℤ) • singletonOrigin p hN (Quotient.mk _ (periodicConfiguration p hN a)) =
    singletonOrigin p hN (Quotient.mk _ (periodicConfiguration p hN (p.domain.β*a)))
  rw [ho,ho]
  change (p.scan.digits.getD 0 0 : ℤ) • (a : UnitAddCircle) = ((p.domain.β*a : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_zsmul]
  congr 1
  simp [zsmul_eq_mul,singleton_beta p hN]

abbrev SingletonTilingHierarchy (p : ParrySourceParam) (hN : p.scan.N = 1) :=
  NaturalExtension (singletonInflation p hN)

theorem singleton_torus_end (p : ParrySourceParam) (hN : p.scan.N = 1)
    (z : UnitAddCircle) (i : Fin p.rel.length) :
    CompanionSolenoid.torusEnd (companion p) (fun _ => z) i =
      (p.scan.digits.getD 0 0 : ℤ) • z := by
  simp only [CompanionSolenoid.torusEnd]
  rw [singleton_basis_univ p hN,Finset.sum_singleton,singleton_companion_entry p hN]

noncomputable def singletonHierarchyFactor (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C : SingletonTilingHierarchy p hN) : PhaseSpace p where
  coord k _ := singletonOrigin p hN (C.coord k)
  bond k := by
    funext i
    rw [singleton_torus_end p hN]
    exact (singleton_inflation_origin p hN (C.coord (k+1))).symm.trans
      (congrArg (singletonOrigin p hN) (C.bond k))

noncomputable def singletonHierarchyInverse (p : ParrySourceParam) (hN : p.scan.N = 1)
    (z : PhaseSpace p) : SingletonTilingHierarchy p hN where
  coord k := singletonTiling p hN (z.coord k (singletonBasisIndex p))
  bond k := by
    apply (singletonCircleEquiv p hN).injective
    change singletonOrigin p hN (singletonInflation p hN (singletonTiling p hN
      (z.coord (k+1) (singletonBasisIndex p)))) =
      singletonOrigin p hN (singletonTiling p hN (z.coord k (singletonBasisIndex p)))
    rw [singleton_inflation_origin]
    have ho : ∀ a, singletonOrigin p hN (singletonTiling p hN a) = a :=
      (singletonCircleEquiv p hN).apply_symm_apply
    rw [ho,ho]
    have h := congrFun (z.bond k) (singletonBasisIndex p)
    have he : z.coord (k+1) = fun _ => z.coord (k+1) (singletonBasisIndex p) := by
      funext i
      rw [singleton_basis_eq p hN i]
    rw [he,singleton_torus_end p hN] at h
    exact h

noncomputable def singletonHierarchyEquiv (p : ParrySourceParam) (hN : p.scan.N = 1) :
    SingletonTilingHierarchy p hN ≃ PhaseSpace p where
  toFun := singletonHierarchyFactor p hN
  invFun := singletonHierarchyInverse p hN
  left_inv C := by
    apply NaturalExtension.ext_coord
    intro k
    exact (singletonCircleEquiv p hN).symm_apply_apply _
  right_inv z := by
    apply NaturalExtension.ext_coord
    intro k
    funext i
    change singletonOrigin p hN (singletonTiling p hN (z.coord k (singletonBasisIndex p))) = _
    rw [show singletonOrigin p hN (singletonTiling p hN (z.coord k (singletonBasisIndex p))) =
      z.coord k (singletonBasisIndex p) from (singletonCircleEquiv p hN).apply_symm_apply _]
    rw [singleton_basis_eq p hN i]

noncomputable def singletonHierarchyFlow (p : ParrySourceParam) (hN : p.scan.N = 1) :
    RealFlow (SingletonTilingHierarchy p hN) where
  act t C := (singletonHierarchyEquiv p hN).symm ((flow p).act t (singletonHierarchyFactor p hN C))
  zero_act := by intro C; rw [(flow p).zero_act]; exact (singletonHierarchyEquiv p hN).symm_apply_apply C
  add_act := by
    intro s t C
    simp only [(flow p).add_act]
    congr 1
    change (flow p).act s ((flow p).act t (singletonHierarchyFactor p hN C)) =
      (flow p).act s ((singletonHierarchyEquiv p hN)
        ((singletonHierarchyEquiv p hN).symm ((flow p).act t (singletonHierarchyFactor p hN C))))
    rw [(singletonHierarchyEquiv p hN).apply_symm_apply]

theorem singleton_factor_translation (p : ParrySourceParam) (hN : p.scan.N = 1)
    (t : ℝ) (C : SingletonTilingHierarchy p hN) :
    singletonHierarchyFactor p hN ((singletonHierarchyFlow p hN).act t C) =
      (flow p).act t (singletonHierarchyFactor p hN C) :=
  (singletonHierarchyEquiv p hN).apply_symm_apply _

theorem singleton_level_translation (p : ParrySourceParam) (hN : p.scan.N = 1)
    (t : ℝ) (C : SingletonTilingHierarchy p hN) (k : ℕ) :
    ((singletonHierarchyFlow p hN).act t C).coord k =
      (physicalTilingFlow p).act ((p.domain.β^k)⁻¹*t) (C.coord k) := by
  apply (singletonCircleEquiv p hN).injective
  change singletonOrigin p hN (((singletonHierarchyFlow p hN).act t C).coord k) =
    singletonOrigin p hN ((physicalTilingFlow p).act ((p.domain.β^k)⁻¹*t) (C.coord k))
  rw [singleton_origin_translation]
  change singletonOrigin p hN (singletonTiling p hN
    (((flow p).act t (singletonHierarchyFactor p hN C)).coord k (singletonBasisIndex p))) = _
  rw [show singletonOrigin p hN (singletonTiling p hN _) = _ from
    (singletonCircleEquiv p hN).apply_symm_apply _]
  simp only [flow,CompanionSolenoid.translationFlow,CompanionSolenoid.shift,
    singletonHierarchyFactor,Pi.add_apply]
  rw [singleton_direction_one p hN]
  simp only [mul_one]
  rfl

instance singletonHierarchyTopology (p : ParrySourceParam) (hN : p.scan.N = 1) :
    TopologicalSpace (SingletonTilingHierarchy p hN) :=
  TopologicalSpace.induced (fun C => C.coord) inferInstance

theorem singleton_hierarchy_coord_continuous (p : ParrySourceParam) (hN : p.scan.N = 1)
    (k : ℕ) : Continuous (fun C : SingletonTilingHierarchy p hN => C.coord k) :=
  (continuous_apply k).comp continuous_induced_dom

theorem singletonHierarchyFactor_continuous (p : ParrySourceParam) (hN : p.scan.N = 1) :
    Continuous (singletonHierarchyFactor p hN) := by
  apply continuous_induced_rng.mpr
  apply Continuous.subtype_mk
  exact continuous_pi fun k => continuous_pi fun _ =>
    (singletonOrigin_continuous p hN).comp (singleton_hierarchy_coord_continuous p hN k)

theorem singletonHierarchyInverse_continuous (p : ParrySourceParam) (hN : p.scan.N = 1) :
    Continuous (singletonHierarchyInverse p hN) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun k => (singletonTiling_continuous p hN).comp
    ((continuous_apply (singletonBasisIndex p)).comp (CompanionSolenoid.coord_continuous (companion p) k))

noncomputable def singletonHierarchyHomeomorph (p : ParrySourceParam) (hN : p.scan.N = 1) :
    SingletonTilingHierarchy p hN ≃ₜ PhaseSpace p where
  toEquiv := singletonHierarchyEquiv p hN
  continuous_toFun := singletonHierarchyFactor_continuous p hN
  continuous_invFun := singletonHierarchyInverse_continuous p hN

instance singletonHierarchyMeasurable (p : ParrySourceParam) (hN : p.scan.N = 1) :
    MeasurableSpace (SingletonTilingHierarchy p hN) := borel _

instance singletonHierarchyBorel (p : ParrySourceParam) (hN : p.scan.N = 1) :
    BorelSpace (SingletonTilingHierarchy p hN) := ⟨rfl⟩

noncomputable def singletonHierarchyMeasurableEquiv (p : ParrySourceParam) (hN : p.scan.N = 1) :
    SingletonTilingHierarchy p hN ≃ᵐ PhaseSpace p :=
  (singletonHierarchyHomeomorph p hN).toMeasurableEquiv

open MeasureTheory

/-- The configuration measure is determined by the actual inverse address
map. No assumption of measure preservation is added to the Parry source. -/
noncomputable def singletonHierarchyMeasure (p : ParrySourceParam) (hN : p.scan.N = 1)
    (ν : Measure (PhaseSpace p)) : Measure (SingletonTilingHierarchy p hN) :=
  ν.map (singletonHierarchyMeasurableEquiv p hN).symm

theorem singleton_factor_measurePreserving (p : ParrySourceParam) (hN : p.scan.N = 1)
    (ν : Measure (PhaseSpace p)) :
    MeasurePreserving (singletonHierarchyFactor p hN) (singletonHierarchyMeasure p hN ν) ν :=
  MeasurableEquiv.measurePreserving_symm ν (singletonHierarchyMeasurableEquiv p hN).symm

theorem singleton_inverse_measurePreserving (p : ParrySourceParam) (hN : p.scan.N = 1)
    (ν : Measure (PhaseSpace p)) :
    MeasurePreserving (singletonHierarchyInverse p hN) ν (singletonHierarchyMeasure p hN ν) :=
  (singletonHierarchyMeasurableEquiv p hN).symm.measurable.measurePreserving ν

theorem singleton_coordinate_eigenfunction (p : ParrySourceParam) (hN : p.scan.N = 1)
    (r : FrequencyRequest) :
    IsFlowEigenfunction (singletonHierarchyFlow p hN)
      (CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r))
      (character p r ∘ singletonHierarchyFactor p hN) :=
  IsFlowEigenfunction.comp_equivariant _ _ _ (singleton_factor_translation p hN)
    (character_eigenfunction p r)

theorem singleton_frequency (p : ParrySourceParam) (hN : p.scan.N = 1) (r : FrequencyRequest) :
    CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r) =
      (r.integerCoefficients.getD 0 0 : ℝ)*(p.domain.β^r.level)⁻¹ := by
  unfold CompanionSolenoid.frequency
  rw [singleton_basis_univ p hN,Finset.sum_singleton,singleton_direction_one p hN,mul_one]
  rfl

/-- An exact phase/carry seed produces an actual compatible family of
physical configurations, not just a label or an arbitrary spectral vector. -/
noncomputable def singletonUniverse (p : ParrySourceParam) (hN : p.scan.N = 1)
    (s : PhaseSeedCode) : SingletonTilingHierarchy p hN :=
  singletonHierarchyInverse p hN (seedPhase p s)

theorem singleton_seed_level (p : ParrySourceParam) (hN : p.scan.N = 1)
    (s : PhaseSeedCode) (k : ℕ) :
    (singletonUniverse p hN s).coord k = Quotient.mk _
      (periodicConfiguration p hN (seedState p s k (singletonBasisIndex p) : ℝ)) := rfl

theorem singleton_seed_character (p : ParrySourceParam) (hN : p.scan.N = 1)
    (s : PhaseSeedCode) (r : FrequencyRequest) :
    character p r (singletonHierarchyFactor p hN (singletonUniverse p hN s)) =
      Complex.exp (2 * Real.pi * Complex.I * (seedCharacterAngle p s r : ℂ)) := by
  change character p r ((singletonHierarchyEquiv p hN)
    ((singletonHierarchyEquiv p hN).symm (seedPhase p s))) = _
  rw [(singletonHierarchyEquiv p hN).apply_symm_apply]
  exact seed_character_value p s r

end Implementation.Substitutions.SourceCoordinates
