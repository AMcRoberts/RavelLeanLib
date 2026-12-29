import research.WilsonStableObserver
import research.WilsonCyclicModule
import Foundations.Logic.FiniteSurvival
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalNormalizer
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicOrbits
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicAmbientMeasure
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelQuotientKernel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AnalyticCuspidality
import Foundations.NumberTheory.AbelianSurfaces.ATG.Coherent
import Foundations.Substitutions.SpectralBridge.SpectralIdentification

/-! Hecke stability of central covariance and square integrability,
unconditional canonical adelic ambient and unipotent-orbit measures
(discharged via `AdelicOrbits` and `AdelicAmbientMeasure`), Section 94
higher-weight `QuotientKernel` recovery of all classical weight-2 forms
(discharged via `SiegelQuotientKernel`), and cuspidal realization on the
same simultaneous system built directly on `Foundations.Logic.Survival`
and `Foundations.NumberTheory.AbelianSurfaces.ATG`. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective

open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic AlgebraicGeometry CategoryTheory MeasureTheory Filter Matrix
open scoped Classical CategoryTheory.MonObj Matrix

noncomputable section

attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer

/-! ### 0. Canonical Proved Instances for `Ambient ℚ` and `Orbit ℚ r` -/

local instance : MeasurableSpace (Ambient ℚ) := Cusp.ambientMeasurableSpace
local instance : BorelSpace (Ambient ℚ) := Cusp.ambientBorelSpace
local instance : MeasurableConstSMul (Global ℚ) (Ambient ℚ) := Cusp.ambientMeasurableConstSMul
local instance : SMulInvariantMeasure (Global ℚ) (Ambient ℚ) Cusp.canonicalAmbientMeasure :=
  Cusp.canonicalAmbientMeasure_smulInvariant
local instance : Cusp.canonicalAmbientMeasure.IsOpenPosMeasure :=
  Cusp.canonicalAmbientMeasure_isOpenPosMeasure

local instance (r : Parabolic) : MeasurableSpace (Orbit ℚ r) := Cusp.orbitMeasurableSpace r
local instance (r : Parabolic) : BorelSpace (Orbit ℚ r) := Cusp.orbitBorelSpace r
local instance (r : Parabolic) : CompactSpace (Orbit ℚ r) := Cusp.orbit_compactSpace r
local instance (r : Parabolic) : MeasurableConstSMul (radical ℚ r) (Orbit ℚ r) :=
  Cusp.orbitMeasurableConstSMul r
local instance (r : Parabolic) : IsProbabilityMeasure (Cusp.canonicalOrbitMeasure r) :=
  Cusp.canonicalOrbitMeasure_isProbabilityMeasure r
local instance (r : Parabolic) :
    SMulInvariantMeasure (radical ℚ r) (Orbit ℚ r) (Cusp.canonicalOrbitMeasure r) :=
  Cusp.canonicalOrbitMeasure_smulInvariant r

/-! ### 1. Canonical Properties of `level t N` and `multiplierNorm ℚ` -/

theorem level_open (t : ℕ → GroupAt) (N : ℕ) :
    IsOpen (level t N : Set GroupAt) :=
  (simultaneous t N).1

theorem level_le_principalFour (t : ℕ → GroupAt) (N : ℕ) :
    level t N ≤ principalFour :=
  inf_le_left

theorem level_le_integral (t : ℕ → GroupAt) (N : ℕ) :
    level t N ≤ integralLevel ℚ :=
  (level_le_principalFour t N).trans (congruenceLevel_le_integral ℚ fourSupport fourDepth)

theorem level_triv (t : ℕ → GroupAt) (N : ℕ) (k : level t N) :
    multiplierNorm ℚ ((1 : Arch ℚ), k.val) = 1 :=
  multiplierNorm_triv_of_le ℚ (level_le_integral t N) k

private theorem sheets_bijective (L : Subgroup GroupAt) (u : GroupAt) :
    Function.Bijective (fun j : Sheets L u =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L u)) := by
  rw [show (fun j : Sheets L u => (QuotientGroup.mk (Quotient.out j) : Sheets L u)) = id from
    funext fun _ => Quotient.out_eq' _]
  exact Function.bijective_id

/-! ### 2. Central Covariance & `L²` Integrability Preserved Across `heckeHull` -/

section HullInvariance

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (N : ℕ)

/-- Central covariance of `f : MultiPrime.Lift t N` under the canonical character `multiplierNorm ℚ`. -/
def CentralCovariant (f : MultiPrime.Lift t N) : Prop :=
  ∀ z ∈ Subgroup.center (Global ℚ), ∀ g : Global ℚ,
    adelic (level t N) f.val (z * g) = multiplierNorm ℚ z * adelic (level t N) f.val g

/-- Submodule of centrally covariant analytic sections at `level t N`. -/
def centralSubmodule : Submodule ℂ (MultiPrime.Lift t N) where
  carrier := { f | CentralCovariant t N f }
  zero_mem' := by
    intro z _ g
    simp
  add_mem' := by
    intro f₁ f₂ h₁ h₂ z hz g
    change adelic (level t N) (f₁.val + f₂.val) (z * g) = _
    rw [map_add, Pi.add_apply, h₁ z hz g, h₂ z hz g, ← mul_add]
    rfl
  smul_mem' := by
    intro c f hf z hz g
    change adelic (level t N) (c • f.val) (z * g) =
      multiplierNorm ℚ z * adelic (level t N) (c • f.val) g
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hf z hz g]
    ring

theorem centralSubmodule_stable : HeckeStable A bad t N (centralSubmodule t N) := by
  intro a f hf z hz g
  change adelic (level t N) (sectionHecke (level t N) a.op f.val) (z * g) =
    multiplierNorm ℚ z * adelic (level t N) (sectionHecke (level t N) a.op f.val) g
  rw [section_translation (level t N) a.op _ (sheets_bijective _ _)]
  simp only [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change adelic (level t N) f.val ((z * g) * (1, (Quotient.out j).val * a.op)) =
    multiplierNorm ℚ z * adelic (level t N) f.val (g * (1, (Quotient.out j).val * a.op))
  rw [mul_assoc, hf z hz]

theorem heckeHull_central {I : Type} (B : I → MultiPrime.Lift t N)
    (hcen : ∀ i, CentralCovariant t N (B i)) {f : MultiPrime.Lift t N}
    (hf : f ∈ heckeHull A bad t N B) :
    CentralCovariant t N f := by
  have hle : heckeHull A bad t N B ≤ centralSubmodule t N :=
    (hull_le A bad t N B (centralSubmodule_stable A bad t N)).mpr
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hcen i))
  exact hle hf

/-- Normalized function on `Ambient ℚ` attached to a centrally covariant section. -/
def normalizedSection (f : MultiPrime.Lift t N) (hcen : CentralCovariant t N f) : Ambient ℚ → ℂ :=
  Discrete.normalized (rationalCenter ℚ) (adelic (level t N) f.val) (multiplierNorm ℚ)
    (fun _ h => Discrete.descends (level t N) f.val (multiplierNorm ℚ) (multiplierNorm_rat ℚ) hcen h)

/-- Centrally covariant and `L²(Ambient ℚ, canonicalAmbientMeasure)`-integrable sections at `level t N`. -/
def SquareIntegrable (f : MultiPrime.Lift t N) : Prop :=
  ∃ hcen : CentralCovariant t N f, MemLp (normalizedSection t N f hcen) 2 Cusp.canonicalAmbientMeasure

/-- Submodule of centrally covariant `L²`-integrable analytic sections at `level t N`. -/
def l2Submodule : Submodule ℂ (MultiPrime.Lift t N) where
  carrier := { f | SquareIntegrable t N f }
  zero_mem' := by
    refine ⟨(centralSubmodule t N).zero_mem, ?_⟩
    have h0 : normalizedSection t N 0 (centralSubmodule t N).zero_mem = 0 := by
      funext x
      induction x using QuotientGroup.induction_on with
      | _ g =>
        change adelic (level t N) (0 : sections (level t N)) g⁻¹ / multiplierNorm ℚ g⁻¹ = 0
        simp
    rw [h0]
    exact MemLp.zero
  add_mem' := by
    rintro f₁ f₂ ⟨hc₁, hm₁⟩ ⟨hc₂, hm₂⟩
    refine ⟨(centralSubmodule t N).add_mem hc₁ hc₂, ?_⟩
    have heq : normalizedSection t N (f₁ + f₂) ((centralSubmodule t N).add_mem hc₁ hc₂) =
        normalizedSection t N f₁ hc₁ + normalizedSection t N f₂ hc₂ := by
      funext x
      induction x using QuotientGroup.induction_on with
      | _ g =>
        change adelic (level t N) (f₁.val + f₂.val) g⁻¹ / multiplierNorm ℚ g⁻¹ =
          adelic (level t N) f₁.val g⁻¹ / multiplierNorm ℚ g⁻¹ +
          adelic (level t N) f₂.val g⁻¹ / multiplierNorm ℚ g⁻¹
        rw [map_add, Pi.add_apply, add_div]
    rw [heq]
    exact hm₁.add hm₂
  smul_mem' := by
    rintro c f ⟨hc, hm⟩
    refine ⟨(centralSubmodule t N).smul_mem c hc, ?_⟩
    have heq : normalizedSection t N (c • f) ((centralSubmodule t N).smul_mem c hc) =
        c • normalizedSection t N f hc := by
      funext x
      induction x using QuotientGroup.induction_on with
      | _ g =>
        change adelic (level t N) (c • f.val) g⁻¹ / multiplierNorm ℚ g⁻¹ =
          c * (adelic (level t N) f.val g⁻¹ / multiplierNorm ℚ g⁻¹)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [heq]
    exact hm.const_smul c

/-- **Every Hecke operator `Op t N a` preserves `L²(Ambient ℚ, canonicalAmbientMeasure)` integrability**
because `canonicalAmbientMeasure` is proved left `Global ℚ`-invariant (`AdelicAmbientMeasure`) and
right translation by `(1, h)` on `Global ℚ` acts on `normalizedSection` as scalar multiplication
by `multiplierNorm ℚ (1, h)` composed with the measure-preserving left shift `(1, h)⁻¹ • x`! -/
theorem l2Submodule_stable : HeckeStable A bad t N (l2Submodule t N) := by
  intro a f ⟨hc, hm⟩
  have hc' : CentralCovariant t N (Op t N a f) := centralSubmodule_stable A bad t N a f hc
  refine ⟨hc', ?_⟩
  let shift (j : Sheets (level t N) a.op) : Global ℚ :=
    ((1 : Arch ℚ), (Quotient.out j).val * a.op)
  let term (j : Sheets (level t N) a.op) : Ambient ℚ → ℂ :=
    fun x => multiplierNorm ℚ (shift j) * normalizedSection t N f hc ((shift j)⁻¹ • x)
  have heq : normalizedSection t N (Op t N a f) hc' = fun x => ∑ j, term j x := by
    funext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change adelic (level t N) (sectionHecke (level t N) a.op f.val) g⁻¹ /
          multiplierNorm ℚ g⁻¹ =
        ∑ j, multiplierNorm ℚ (shift j) *
          normalizedSection t N f hc ((shift j)⁻¹ • QuotientGroup.mk g)
      rw [section_translation (level t N) a.op _ (sheets_bijective _ _),
        Finset.sum_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsmul : ((shift j)⁻¹ • (QuotientGroup.mk g : Ambient ℚ)) =
          QuotientGroup.mk ((shift j)⁻¹ * g) := rfl
      rw [hsmul]
      change adelic (level t N) f.val (g⁻¹ * shift j) / multiplierNorm ℚ g⁻¹ =
        multiplierNorm ℚ (shift j) *
          (adelic (level t N) f.val (((shift j)⁻¹ * g)⁻¹) /
            multiplierNorm ℚ (((shift j)⁻¹ * g)⁻¹))
      rw [_root_.mul_inv_rev, inv_inv, map_mul]
      have hne : multiplierNorm ℚ (shift j) ≠ 0 :=
        ((Group.isUnit (shift j)).map (multiplierNorm ℚ)).ne_zero
      field_simp [hne]
  rw [heq]
  refine memLp_finsetSum Finset.univ fun j _ => ?_
  have hmp : MeasurePreserving (fun x : Ambient ℚ => (shift j)⁻¹ • x)
      Cusp.canonicalAmbientMeasure Cusp.canonicalAmbientMeasure :=
    measurePreserving_smul (shift j)⁻¹ Cusp.canonicalAmbientMeasure
  exact (hm.comp_measurePreserving hmp).const_smul (multiplierNorm ℚ (shift j))

theorem heckeHull_squareIntegrable {I : Type} (B : I → MultiPrime.Lift t N)
    (hl2 : ∀ i, SquareIntegrable t N (B i)) {f : MultiPrime.Lift t N}
    (hf : f ∈ heckeHull A bad t N B) :
    SquareIntegrable t N f := by
  have hle : heckeHull A bad t N B ≤ l2Submodule t N :=
    (hull_le A bad t N B (l2Submodule_stable A bad t N)).mpr
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hl2 i))
  exact hle hf

end HullInvariance

/-! ### 3. Cuspidal vectors and the simultaneous Hecke equations (Zero Measure Hypotheses!) -/

/-- Intersect a finite family with a subspace without discarding
linear combinations whose individual summands are outside it. -/
private theorem exact_intersection {I : Type} [Fintype I] {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : I → V) (U : Submodule ℂ V) :
    ∃ R : I → V, space R = space B ⊓ U ∧
      ∀ i, ∃ w : I → ℂ, ∑ j, w j • B j = R i := by
  let row : ↥U.dualAnnihilator → V →ₗ[ℂ] ℂ := fun a => a.val
  obtain ⟨plan,_,_,image,_⟩ := SheetSelection.select row Finset.univ B
    (fun i h => (h (Finset.mem_univ _)).elim)
  let R := SheetSelection.run row plan ∘ B
  have eq : space R = space B ⊓ U := by
    apply Submodule.ext
    intro x
    rw [Submodule.mem_inf,← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x]
    exact (image x).trans (and_congr_right fun _ =>
      ⟨fun h a ha => h ⟨a,ha⟩,fun h a => h a.val a.property⟩)
  refine ⟨R,eq,?_⟩
  intro i
  have mem : R i ∈ space R := Submodule.subset_span (Set.mem_range_self i)
  rw [eq] at mem
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem.1

section CuspidalClosure

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (N : ℕ)

/-- The tests for one coefficient prime and one integral basis, on the canonical `L²` space. -/
def chartSystem (C : Chart A) : Submodule ℂ (Lp ℂ 2 Cusp.canonicalAmbientMeasure) :=
  Cusp.system (level t N) (heckeElement ℚ C.p.val bad)
    (sheetCount (level t N) (heckeElement ℚ C.p.val bad))
    (sheetRep (level t N) (heckeElement ℚ C.p.val bad))
    (Surface.readback bad (Radial.system (Surface.spinFactor A C.basis bad)))
    (multiplierNorm ℚ) Cusp.canonicalAmbientMeasure

def commonSystem (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] : Submodule ℂ (Lp ℂ 2 Cusp.canonicalAmbientMeasure) :=
  ⨅ C : Chart A, chartSystem bad t N C

theorem common_projection (V : Submodule ℂ (Lp ℂ 2 Cusp.canonicalAmbientMeasure))
    [V.HasOrthogonalProjection]
    (inv : Discrete.stable (regular Cusp.canonicalAmbientMeasure (Global ℚ)) V)
    (x : Lp ℂ 2 Cusp.canonicalAmbientMeasure) (hx : x ∈ commonSystem bad t N A) :
    V.starProjection x ∈ commonSystem bad t N A := by
  apply (Submodule.mem_iInf (fun C : Chart A => chartSystem bad t N C)).mpr
  intro C
  have eq : x ∈ chartSystem bad t N C :=
    (Submodule.mem_iInf (fun C : Chart A => chartSystem bad t N C)).mp hx C
  intro u
  have h := congrArg V.starProjection (eq u)
  rw [map_sum,map_smul] at h
  simpa only [Discrete.projection_commutes (regular Cusp.canonicalAmbientMeasure (Global ℚ))
    (regular_inner Cusp.canonicalAmbientMeasure) V inv] using h

/- Keep the original normalized function as a common eigenvector.
No dimension, irreducibility, or measure/orbit hypothesis is used to place it in the period kernel! -/
set_option maxHeartbeats 1200000 in
theorem normalized_common {f : MultiPrime.Lift t N}
    (hc : CentralCovariant t N f)
    (hm : MemLp (normalizedSection t N f hc) 2 Cusp.canonicalAmbientMeasure)
    (nz : adelic (level t N) f.val ≠ 0) (hit : refinedMatch A bad t N f) :
    let z := hm.toLp (normalizedSection t N f hc)
    z ≠ 0 ∧ z ∈ commonSystem bad t N A ∧
    (∀ r g, constantTerm Cusp.canonicalOrbitMeasure (normalizedSection t N f hc) r g = 0) ∧
    Discrete.cyclic (regular Cusp.canonicalAmbientMeasure (Global ℚ)) z ≤
      periodKernel Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure (embed ℚ) (Global ℚ) := by
  intro z
  let L := level t N
  let normalizer := multiplierNorm ℚ
  let φ := normalizedSection t N f hc
  let law : ∀ a ∈ rationalCenter ℚ, ∀ g, adelic L f.val (a*g) = normalizer a * adelic L f.val g :=
    fun _ h => Discrete.descends L f.val normalizer (multiplierNorm_rat ℚ) hc h
  have cf := adelic_cont L f (level_open t N)
  have cn : Continuous φ := normalized_continuous _ _ _ law cf (multiplierNorm_continuous ℚ)
  have live := normalized_live _ _ _ law Cusp.canonicalAmbientMeasure cf (multiplierNorm_continuous ℚ) nz
  have zero (r g) : constantTerm Cusp.canonicalOrbitMeasure φ r g = 0 :=
    analytic_cuspidal (rat_infinitePlace_isReal (default : NumberField.InfinitePlace ℚ))
      Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure r f (level_open t N) φ hm
      normalizer (multiplierNorm_continuous ℚ) (fun _ => rfl) g
  refine ⟨fun h => live ((MemLp.toLp_eq_toLp_iff hm
    (MemLp.zero : MemLp (0 : Ambient ℚ → ℂ) 2 Cusp.canonicalAmbientMeasure)).mp h),?_,zero,?_⟩
  · apply (Submodule.mem_iInf (fun C : Chart A => chartSystem bad t N C)).mpr
    intro C
    let u := heckeElement ℚ C.p.val bad
    let d := sheetCount L u
    let rep := sheetRep L u
    let c := Surface.readback bad (Radial.system (Surface.spinFactor A C.basis bad))
    have eig : ∀ i, sectionHecke L (u i) f.val = c i • f.val :=
      fun i => hit C.p C.basis i.1 i.2
    intro a
    have scale := Cusp.shift_scale L u d rep normalizer (level_triv t N) a
    have sums := Cusp.shift_sum L u d rep c f.val (sheet_full L u) eig a
    exact hecke_l2 Cusp.canonicalAmbientMeasure _ φ hm _ (normalized_sum _ _ _ law _ _ _ scale sums)
  apply orbit_in_kernel Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure (embed ℚ) (Global ℚ) φ hm
  intro r g
  exact ⟨compact_integrable (cn.comp ((embed_continuous ℚ r).const_smul g)),zero r g⟩

/-- The first vector is the actual normalized section on the canonical `L²` space (with zero
measure, orbit, or dimension hypotheses). The irreducible summand also lies in the common
eigenspace for every chart whenever `Cusp.system` is finite-dimensional. -/
abbrev CuspidalPacket (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (f : MultiPrime.Lift t N) : Prop :=
    ∃ (hcen : CentralCovariant t N f),
      adelic (level t N) f.val ≠ 0 ∧
      (∃ J, realizes (level t N) f.val J ∧ constituentReadings A bad t N J) ∧
      (∀ r g, constantTerm Cusp.canonicalOrbitMeasure (normalizedSection t N f hcen) r g = 0) ∧
      (∃ hm : MemLp (normalizedSection t N f hcen) 2 Cusp.canonicalAmbientMeasure,
        let z := hm.toLp (normalizedSection t N f hcen)
        z ≠ 0 ∧ z ∈ commonSystem bad t N A ∧
        Discrete.cyclic (regular Cusp.canonicalAmbientMeasure (Global ℚ)) z ≤
          periodKernel Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure (embed ℚ) (Global ℚ)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (torsion : Surface.FirstLevel A p)
        [FiniteDimensional ℂ (Cusp.system (level t N) (heckeElement ℚ p bad)
          (sheetCount (level t N) (heckeElement ℚ p bad))
          (sheetRep (level t N) (heckeElement ℚ p bad))
          (Surface.readback bad (Radial.system (Surface.spinFactor A torsion.basis bad)))
          (multiplierNorm ℚ) Cusp.canonicalAmbientMeasure)],
        ∃ z ∈ Cusp.system (level t N) (heckeElement ℚ p bad)
            (sheetCount (level t N) (heckeElement ℚ p bad))
            (sheetRep (level t N) (heckeElement ℚ p bad))
            (Surface.readback bad (Radial.system (Surface.spinFactor A torsion.basis bad)))
            (multiplierNorm ℚ) Cusp.canonicalAmbientMeasure,
          z ≠ 0 ∧ z ∈ commonSystem bad t N A ∧
          irreducible (regular Cusp.canonicalAmbientMeasure (Global ℚ))
            (Discrete.cyclic (regular Cusp.canonicalAmbientMeasure (Global ℚ)) z) ∧
          Discrete.cyclic (regular Cusp.canonicalAmbientMeasure (Global ℚ)) z ≤
            periodKernel Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure (embed ℚ) (Global ℚ)

set_option maxHeartbeats 1200000 in
theorem matched_to_cuspidal_occurs {I : Type} (B : I → MultiPrime.Lift t N)
    (hl2 : ∀ i, SquareIntegrable t N (B i))
    {f : MultiPrime.Lift t N} (hf : f ∈ heckeHull A bad t N B)
    (hne : f ≠ 0) (hmatch : refinedMatch A bad t N f) :
    CuspidalPacket bad t N A f := by
  obtain ⟨hcen, hmem⟩ := heckeHull_squareIntegrable A bad t N B hl2 hf
  have hf_val_ne : f.val ≠ 0 := fun h => hne (Subtype.ext h)
  have had_ne : adelic (level t N) f.val ≠ 0 :=
    fun h => hf_val_ne (adelic_injective _ (h.trans (map_zero _).symm))
  obtain ⟨live,member,hcusp,sub⟩ := normalized_common bad t N hcen hmem had_ne hmatch
  obtain ⟨J,rep⟩ := section_constituent (level t N) f.val hf_val_ne
  refine ⟨hcen, had_ne, ⟨J,rep,on_generator bad t N f hmatch J rep⟩, hcusp,
    ⟨hmem,live,member,sub⟩, ?_⟩
  intro p hp torsion finite
  let C : Chart A := ⟨⟨p,hp.out⟩,torsion.basis⟩
  have le : commonSystem bad t N A ≤ chartSystem bad t N C :=
    iInf_le (fun u : Chart A => chartSystem bad t N u) C
  let : FiniteDimensional ℂ (chartSystem bad t N C) := finite
  let : FiniteDimensional ℂ (commonSystem bad t N A) := Submodule.finiteDimensional_of_le le
  obtain ⟨z,hz,nz,inc,irr⟩ := Discrete.occurs
    (regular Cusp.canonicalAmbientMeasure (Global ℚ))
    (regular_inner Cusp.canonicalAmbientMeasure)
    (regular_cont Cusp.canonicalAmbientMeasure) (commonSystem bad t N A)
    (fun V _ inv => common_projection bad t N V inv) _ member live
  exact ⟨z,le hz,nz,hz,irr,inc.trans sub⟩

section Population

open Foundations.Logic.Survival (Thread)
variable {I : Type} [Fintype I]

/- The construction takes the original finite rows. It determines the
full space of square-integrable combinations and runs the integral
carrier on those combinations. Every original integrable joint mode
has a thread, and the same section realizes all equations at the cut. -/
set_option maxHeartbeats 1200000 in
theorem finite_cuspidal_image.{v} (seed : Chart A) (B : I → MultiPrime.Lift t N) :
    let S := schedule (frames seed) bad
    ∃ R : I → MultiPrime.Lift t N,
      space R = space B ⊓ l2Submodule t N ∧
      (∀ i, ∃ w : I → ℂ, ∑ j, w j • B j = R i) ∧
      Spectrum.{v} seed bad t N R ∧
      (∀ f ∈ space B, SquareIntegrable t N f → f ≠ 0 → refinedMatch A bad t N f →
        ∃! h : Thread (Carrier.down t N R S), ∀ q (j : Fin q),
          Carrier.eigen t N (S j.val) f (((h.val q).val j).val)) ∧
      ∃ M : ℕ, ∀ q ≥ M, ∀ z : Carrier.Level t N R S q,
        ∃ f ∈ space B, refinedMatch A bad t N f ∧ CuspidalPacket bad t N A f ∧
          ∀ j : Fin q, Carrier.eigen t N (S j.val) f (z.val j).val := by
  intro S
  obtain ⟨R,eq,w⟩ := exact_intersection (V := MultiPrime.Lift t N) B (l2Submodule t N)
  have integrable (i : I) : SquareIntegrable t N (R i) := by
    have mem : R i ∈ space R := Submodule.subset_span (Set.mem_range_self i)
    rw [eq] at mem
    exact mem.2
  refine ⟨R,eq,w,spectral_lift seed bad t N R,?_,?_⟩
  · intro f hf l2 nz hit
    have inside : f ∈ space R := eq.symm ▸ (show f ∈ space B ⊓ l2Submodule t N from ⟨hf,l2⟩)
    have all := (refined_eq seed bad t N f).mpr hit
    exact ⟨⟨Carrier.pack t N R S f inside nz all,fun _ => rfl⟩,
      fun q j => Subtype.ext (all j.val),fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨M,cut⟩ := Carrier.decisive_cut t N R S
  refine ⟨M,?_⟩
  intro q hq z
  obtain ⟨f,hf,nz,readings⟩ := z.property.1
  have hit := (refined_eq seed bad t N f).mp (cut q hq z f hf readings)
  have hull := extend_rows A bad t N R hf
  have original : space R ≤ space B := eq.trans_le inf_le_left
  exact ⟨f,original hf,hit,matched_to_cuspidal_occurs bad t N R integrable hull nz hit,
    readings⟩

end Population

open Foundations.Logic.Survival (Thread)

/- A single arithmetic cutoff and a single nonzero section work at all
later observation horizons. The cutoff is chosen for the supplied word
window before the observer clock is read. -/
set_option maxHeartbeats 1200000 in
theorem observer_cuspidal_image.{v} (seed : Chart A)
    {F : Family 4} (O : Observer F) (s : F.ι) (ν : History.Law)
    (i : ℕ) (bs : Finset ℕ) (start : O.seed ∈ O.domain)
    (B : Slots ν i bs → MultiPrime.Lift t N) (W : Finset (List (Datum A bad))) :
    let S := schedule (frames seed) bad
    let X := windowRows A bad t N B W
    ∃ R : Slots ν i bs × ↥W → MultiPrime.Lift t N,
      space R = space X ⊓ l2Submodule t N ∧
      (∀ u, ∃ w : Slots ν i bs × ↥W → ℂ, ∑ j, w j • X j = R u) ∧
      Spectrum.{v} seed bad t N R ∧
      ∃ M : ℕ, ∀ᶠ k in atTop, ∀ q ≥ M, ∀ z : Carrier.Level t N R S q,
        ∃ f ∈ space X, f ≠ 0 ∧ refinedMatch A bad t N f ∧ jointScalars A bad ∧
          CuspidalPacket bad t N A f ∧
          ∀ h : ℕ,
            let Y := windowRows A bad t N (receiverRows seed bad t N O s ν i bs B start k h) W
            f ∈ space Y ∧ ∃! a : Thread (Carrier.down t N Y S),
              (∀ j : Fin q, ((a.val q).val j).val = (z.val j).val) ∧
              ∀ d (j : Fin d), Carrier.eigen t N (S j.val) f (((a.val d).val j).val) := by
  intro S X
  obtain ⟨R,eq,w,spec,_,M,cut⟩ := finite_cuspidal_image.{v} bad t N seed X
  refine ⟨R,eq,w,spec,M,?_⟩
  refine (observer_hull seed bad t N O s ν i bs B start).mono ?_
  intro k seen q hq z
  obtain ⟨f,hf,hit,packet,labels⟩ := cut q hq z
  have live : adelic (level t N) f.val ≠ 0 := packet.choose_spec.1
  have nz : f ≠ 0 := fun e => live (by rw [e,Submodule.coe_zero,map_zero])
  have all := (refined_eq seed bad t N f).mpr hit
  refine ⟨f,hf,nz,hit,joint_scalars bad t N f live hit,packet,?_⟩
  intro h Y
  have mem : f ∈ space Y := (seen h).2 W hf
  refine ⟨mem,⟨Carrier.pack t N Y S f mem nz all,fun _ => rfl⟩,
    ⟨?_,fun d j => Subtype.ext (all j.val)⟩,fun _ _ => Subsingleton.elim _ _⟩
  intro j
  exact Carrier.identify t N (S j.val) f nz (Subtype.ext (all j.val)) (labels j)

set_option maxHeartbeats 1200000 in
/-- Pure finite-survival observer cuspidal equivalence, built strictly on
`Foundations.Logic.Survival` (`Spectrum` / `Thread` / `Carrier.down`) with
canonical adelic ambient and unipotent-orbit measures. -/
theorem observer_cuspidal_survival.{v}
    (seed : Chart A)
    {F_fam : Family 4} (O : Observer F_fam) (s : F_fam.ι) (ν : History.Law)
    (i : ℕ) (bs : Finset ℕ) (start : O.seed ∈ O.domain)
    (B : Slots ν i bs → MultiPrime.Lift t N)
    (hl2 : ∀ x, SquareIntegrable t N (B x)) :
    ∀ᶠ k in atTop, ∀ f : MultiPrime.Lift t N,
      ((f ∈ heckeHull A bad t N B ∧ f ≠ 0 ∧ refinedMatch A bad t N f) ↔
        ∃ W : Finset (List (Datum A bad)), ∀ m_h : ℕ,
          let R := windowRows A bad t N (receiverRows seed bad t N O s ν i bs B start k m_h) W
          Spectrum.{v} seed bad t N R ∧ f ∈ space R ∧ f ≠ 0 ∧
          ∃! h : Thread (Carrier.down t N R (schedule (frames seed) bad)),
            ∀ q (j : Fin q),
              Carrier.eigen t N (schedule (frames seed) bad j.val) f (((h.val q).val j).val)) ∧
      ((∃ W : Finset (List (Datum A bad)), ∀ m_h : ℕ,
          let R := windowRows A bad t N (receiverRows seed bad t N O s ν i bs B start k m_h) W
          Spectrum.{v} seed bad t N R ∧ f ∈ space R ∧ f ≠ 0 ∧
          ∃! h : Thread (Carrier.down t N R (schedule (frames seed) bad)),
            ∀ q (j : Fin q),
              Carrier.eigen t N (schedule (frames seed) bad j.val) f (((h.val q).val j).val)) →
        f ∈ heckeHull A bad t N B ∧ refinedMatch A bad t N f ∧
          CuspidalPacket bad t N A f) := by
  refine (observer_mode.{v} seed bad t N O s ν i bs B start).mono ?_
  intro k hiff f
  refine ⟨hiff f, fun hwin => ?_⟩
  obtain ⟨hf_hull, hne, hmatch⟩ := (hiff f).mpr hwin
  exact ⟨hf_hull,hmatch,matched_to_cuspidal_occurs bad t N B hl2 hf_hull hne hmatch⟩

/-! ### 3b. Section 94 Higher-Weight `QuotientKernel` Recovery into `MultiPrime.Lift t N` -/

/-- Lift ANY Section 94 higher-weight `(2 + 2m)` Koszul `QuotientKernel` tuple at `level t N`
canonically into `MultiPrime.Lift t N`, bypassing the single-generator `thetaBase` (`O(4)`)
cyclic module! -/
def quotientKernelLift {m : ℕ} (G : QuotientKernel (level t N) m) : MultiPrime.Lift t N :=
  G.toAdelicSection (level_le_principalFour t N)

/-- Every classical holomorphic weight-2 Siegel modular form `F` at `level t N ≤ principalFour`
(including all weight-2 cusp forms `S_2(level t N)`) canonically lifts into `MultiPrime.Lift t N`
via its Section 94 higher-weight `(2 + 2m)` `QuotientKernel` tuple! -/
def classicalWeightTwoLift (m : ℕ) (F : ClassicalSiegelForm (level t N) 2) : MultiPrime.Lift t N :=
  quotientKernelLift t N (F.toQuotientKernel (level_le_principalFour t N) m)

theorem classicalWeightTwoLift_apply_one (m : ℕ) (F : ClassicalSiegelForm (level t N) 2) :
    adelic (level t N) (classicalWeightTwoLift t N m F).val (1, 1) =
      F.toFun (Complex.I • (1 : Plane)) :=
  (QuotientKernel.recovers_classical_weight_two (level_le_principalFour t N) m F).2

/-- Feed ANY finite family of Section 94 higher-weight `QuotientKernel` tuples (and hence any
finite family of classical weight-2 Siegel modular forms) directly into the canonical
unconditional `finite_cuspidal_image` pipeline with ZERO measure/orbit hypotheses! -/
theorem quotientKernel_cuspidal_image.{v} {I : Type} [Fintype I] {m : ℕ}
    (seed : Chart A) (G : I → QuotientKernel (level t N) m) :
    let B : I → MultiPrime.Lift t N := fun i => quotientKernelLift t N (G i)
    let S := schedule (frames seed) bad
    ∃ R : I → MultiPrime.Lift t N,
      space R = space B ⊓ l2Submodule t N ∧
      (∀ i, ∃ w : I → ℂ, ∑ j, w j • B j = R i) ∧
      Spectrum.{v} seed bad t N R ∧
      (∀ f ∈ space B, SquareIntegrable t N f → f ≠ 0 → refinedMatch A bad t N f →
        ∃! h : Thread (Carrier.down t N R S), ∀ q (j : Fin q),
          Carrier.eigen t N (S j.val) f (((h.val q).val j).val)) ∧
      ∃ M : ℕ, ∀ q ≥ M, ∀ z : Carrier.Level t N R S q,
        ∃ f ∈ space B, refinedMatch A bad t N f ∧ CuspidalPacket bad t N A f ∧
          ∀ j : Fin q, Carrier.eigen t N (S j.val) f (z.val j).val :=
  finite_cuspidal_image.{v} bad t N seed (fun i => quotientKernelLift t N (G i))

/-! ### 3c. ATG Exact Non-Analytic Reflection + Finite-Survival Bridge -/

/-- Direct ATG + Finite-Survival bridge at the common observer level `level t N`:
1. Unconditionally realizes all powers and ordered interleavings of the surface's
   eigenvalues at `level t N` via `ATG.surface_reflection`;
2. Pairs directly with `ATG.surface_pigeonhole` on any finite-dimensional analytic subspace
   and with `finite_cuspidal_image` / `observer_cuspidal_survival` on `Carrier.down`. -/
theorem atg_surface_reflection_at_level {p : ℕ} [Fact p.Prime] (d : Surface.FirstLevel A p)
    (ord : Foundations.NumberTheory.AbelianSurfaces.ATG.Ordering p bad)
    {x y : ℝ} (indep : Foundations.NumberTheory.AbelianSurfaces.ATG.IndependentPair x y) :
    let H := level t N ⊓ Foundations.NumberTheory.AbelianSurfaces.ATG.integralLevel
    let _ : ∀ g, Fintype (Sheets H g) :=
      Foundations.NumberTheory.AbelianSurfaces.ATG.localSheets H
        (Foundations.NumberTheory.AbelianSurfaces.ATG.integral_refinement
          (level t N) (simultaneous t N).2.1 (level_open t N)).1
        (Foundations.NumberTheory.AbelianSurfaces.ATG.integral_refinement
          (level t N) (simultaneous t N).2.1 (level_open t N)).2
    let z₀ := point (Foundations.NumberTheory.AbelianSurfaces.ATG.origin x y)
    let a := Foundations.NumberTheory.AbelianSurfaces.ATG.eigenvalues A d bad
    ∃ F : sections H,
      Foundations.NumberTheory.AbelianSurfaces.ATG.MarkedLaws H a ord z₀ F ∧
      Foundations.NumberTheory.AbelianSurfaces.ATG.value H bad F z₀ 1 = a ∧
      (∀ i m, ∑ r, F.val z₀ (Foundations.NumberTheory.AbelianSurfaces.ATG.path H
        (heckeElement ℚ p bad) i m r) = a i ^ m) ∧
      (∀ w, Foundations.NumberTheory.AbelianSurfaces.ATG.Follows ord w →
        ∑ r, F.val z₀ (Foundations.NumberTheory.AbelianSurfaces.ATG.endAt H w r) = (w.map a).prod) ∧
      (∀ w, Foundations.NumberTheory.AbelianSurfaces.ATG.OnePerPlace w →
        ∑ r, F.val z₀ (Foundations.NumberTheory.AbelianSurfaces.ATG.endAt H w r) = (w.map a).prod) :=
  Foundations.NumberTheory.AbelianSurfaces.ATG.surface_reflection
    A d bad (level t N) (simultaneous t N).2.1 (level_open t N) ord indep

/-- Direct ATG finite-table pigeonhole + `L²` cuspidal bridge on any finite-dimensional
subspace `W ≤ l2Submodule t N`: every finite-place match on `W` upgrades via
`Ravel.History.joint_cut` to a nonzero global analytic eigenform with vanishing Siegel
and Klingen constant terms in `periodKernel` on the canonical adelic measures. -/
theorem atg_pigeonhole_cuspidal {p : ℕ} [Fact p.Prime] (d : Surface.FirstLevel A p)
    (W : Submodule ℂ (sections (level t N))) [FiniteDimensional ℂ W]
    (hW_an : W ≤ analyticSections (level t N))
    (hl2 : ∀ f : MultiPrime.Lift t N, f.val ∈ W → SquareIntegrable t N f)
    (pass : ∀ s : Finset (Foundations.NumberTheory.AbelianSurfaces.ATG.Label p bad),
      ∃ f ∈ W, f ≠ 0 ∧ ∀ i ∈ s,
        sectionHecke (level t N) (heckeElement ℚ p bad i) f =
          Foundations.NumberTheory.AbelianSurfaces.ATG.eigenvalues A d bad i • f) :
    ∃ (f : MultiPrime.Lift t N) (hcen : CentralCovariant t N f),
      f.val ∈ W ∧ adelic (level t N) f.val ≠ 0 ∧
      (∀ i, sectionHecke (level t N) (heckeElement ℚ p bad i) f.val =
        Foundations.NumberTheory.AbelianSurfaces.ATG.eigenvalues A d bad i • f.val) ∧
      (∃ J, realizes (level t N) f.val J) ∧
      (∀ r g, constantTerm Cusp.canonicalOrbitMeasure (normalizedSection t N f hcen) r g = 0) ∧
      (∃ hm : MemLp (normalizedSection t N f hcen) 2 Cusp.canonicalAmbientMeasure,
        let z := hm.toLp (normalizedSection t N f hcen)
        z ≠ 0 ∧
        Discrete.cyclic (regular Cusp.canonicalAmbientMeasure (Global ℚ)) z ≤
          periodKernel Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure (embed ℚ) (Global ℚ)) := by
  obtain ⟨s, hs⟩ := Ravel.History.joint_cut W
    (fun i => sectionHecke (level t N) (heckeElement ℚ p bad i))
    (Foundations.NumberTheory.AbelianSurfaces.ATG.eigenvalues A d bad)
  obtain ⟨g, hgW, hne, heig_s⟩ := pass s
  have heig := (hs g hgW).mp heig_s
  let f₀ : MultiPrime.Lift t N := ⟨g, hW_an hgW⟩
  have had_ne : adelic (level t N) f₀.val ≠ 0 :=
    fun h => hne (adelic_injective _ (h.trans (map_zero _).symm))
  have hreal : ∃ J, realizes (level t N) f₀.val J := section_constituent (level t N) f₀.val hne
  obtain ⟨hcen, hmem⟩ := hl2 f₀ hgW
  let L := level t N
  let normalizer := multiplierNorm ℚ
  let φ := normalizedSection t N f₀ hcen
  let law : ∀ a ∈ rationalCenter ℚ, ∀ g, adelic L f₀.val (a*g) = normalizer a * adelic L f₀.val g :=
    fun _ h => Discrete.descends L f₀.val normalizer (multiplierNorm_rat ℚ) hcen h
  have cf := adelic_cont L f₀ (level_open t N)
  have cn : Continuous φ := normalized_continuous _ _ _ law cf (multiplierNorm_continuous ℚ)
  have live := normalized_live _ _ _ law Cusp.canonicalAmbientMeasure cf (multiplierNorm_continuous ℚ) had_ne
  have hzero (r g) : constantTerm Cusp.canonicalOrbitMeasure φ r g = 0 :=
    analytic_cuspidal (rat_infinitePlace_isReal (default : NumberField.InfinitePlace ℚ))
      Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure r f₀ (level_open t N) φ hmem
      normalizer (multiplierNorm_continuous ℚ) (fun _ => rfl) g
  refine ⟨f₀, hcen, hgW, had_ne, heig, hreal, hzero, hmem,
    fun h => live ((MemLp.toLp_eq_toLp_iff hmem
      (MemLp.zero : MemLp (0 : Ambient ℚ → ℂ) 2 Cusp.canonicalAmbientMeasure)).mp h), ?_⟩
  apply orbit_in_kernel Cusp.canonicalAmbientMeasure Cusp.canonicalOrbitMeasure (embed ℚ) (Global ℚ) φ hmem
  intro r g
  exact ⟨compact_integrable (cn.comp ((embed_continuous ℚ r).const_smul g)), hzero r g⟩

end CuspidalClosure

/-! ### 4. Necessary condition for the single-generator population -/

section ThetaObstruction

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (bad : Finset (Surface.Place ℚ))

/-- **Exact `thetaBase` Obstruction**:
If `¬ OccursIn A bad (shiftSeq S ν i bs n) (n + m) (adelic principalFour thetaBase.val)`,
then NO nonzero section in the entire Hecke hull of the `thetaBase` observer population
`sectionsAt` can realize `refinedMatch A bad` (so every finite window `W` on `sectionsAt`
has no surviving match). -/
theorem theta_hull_no_match
    (seed : Chart A) {F_fam : Family 4} (O : Observer F_fam) (s : F_fam.ι)
    (k : ℕ) (y : Event 3) (ν : History.Law) (i : ℕ) (bs : Finset ℕ) (n m_h : ℕ)
    (hno : ¬ OccursIn A bad (shiftSeq (schedule (frames seed) bad) ν i bs n) (n + m_h)
      (adelic principalFour thetaBase.val)) :
    ¬ ∃ f ∈ heckeHull A bad (shiftSeq (schedule (frames seed) bad) ν i bs n) (n + m_h)
        (sectionsAt (schedule (frames seed) bad) O s k y ν i bs n m_h),
      f ≠ 0 ∧ refinedMatch A bad (shiftSeq (schedule (frames seed) bad) ν i bs n) (n + m_h) f := by
  rintro ⟨f, hf, hne, hmatch⟩
  apply hno
  have hmem : f ∈ inModule (shiftSeq (schedule (frames seed) bad) ν i bs n) (n + m_h)
      (adelic principalFour thetaBase.val) :=
    theta_hull A bad seed O s k y ν i bs n m_h hf
  have had_ne : adelic (level (shiftSeq (schedule (frames seed) bad) ν i bs n) (n + m_h)) f.val ≠ 0 :=
    fun h => hne (Subtype.ext (adelic_injective _ (h.trans (map_zero _).symm)))
  exact occurs_in A bad _ _ hmem had_ne hmatch

end ThetaObstruction

/-! ### 5. Observer Level `level t N` → Wilson Reserve & Calibration Bridge -/

section WilsonReserveLink

open _root_.YangMills Foundations.NumberTheory.AbelianSurfaces.ATG
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open Waiting.Horizon Waiting.ReCut UV.Recut

/-- Connects the refined observer level `level t N ≤ integralLevel ℚ` directly into
`ExactWilson.sheetTower_to_wilson_reserve`, discharging Wilson reserve oscillation and
triviality via recurrent `Betti.Sheets (level t N) u` layers! -/
theorem observer_level_wilson_reserve (t : ℕ → GroupAt) (N : ℕ)
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F_mesh : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F_mesh} {A_fam : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : CloverNative.Assembly.Record (allWords (grid g s) A_fam) W S row base rows)
    {i T L D : ℕ} (fit : radius i ≤ traceRadius)
    (hrep : ∀ a ≥ T, ∃ b ∈ Finset.Icc a (a + L), ∃ (u : GroupAt),
      Fintype.card (Sheets (level t N) u) ≤ D ∧
      ∃ labels : ℕ → Sheets (level t N) u,
        ∀ r s', column (level t N) u (labels r) = column (level t N) u (labels s') →
          Horizon.SameColumn K.law i b r s')
    (hsep : ∀ a, ∃ b ≥ a, ¬ Horizon.SameColumn K.law i b 0 1) :
    SurvivalReserveClosure.{0} hg hs K ∧
    CauchySeq (relativeReserve K.law) ∧
    (∃! c, S.Calibrated c) := by
  refine sheetTower_to_wilson_reserve (level t N) hg hs K (T := T) (L := L) (D := D) fit ?_ hsep
  intro a ha
  obtain ⟨b, hb, u, hcard, labels, hdesc⟩ := hrep a ha
  exact ⟨b, hb, u, inferInstance, hcard, labels, hdesc⟩

end WilsonReserveLink

#print axioms atg_surface_reflection_at_level
#print axioms atg_pigeonhole_cuspidal
#print axioms observer_cuspidal_image
#print axioms observer_cuspidal_survival
#print axioms finite_cuspidal_image
#print axioms quotientKernel_cuspidal_image
#print axioms classicalWeightTwoLift_apply_one
#print axioms common_projection
#print axioms normalized_common
#print axioms level_open
#print axioms level_le_integral
#print axioms centralSubmodule_stable
#print axioms heckeHull_central
#print axioms l2Submodule_stable
#print axioms heckeHull_squareIntegrable
#print axioms matched_to_cuspidal_occurs
#print axioms theta_hull_no_match
#print axioms observer_level_wilson_reserve

end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
