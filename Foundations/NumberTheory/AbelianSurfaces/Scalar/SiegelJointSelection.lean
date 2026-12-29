import Foundations.NumberTheory.AbelianSurfaces.Scalar.JointSheetSelection

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatch
open Betti Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram FiniteSurvivalModularity
open CategoryTheory AlgebraicGeometry SheetSelection
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {bad : Finset (Surface.Place ℚ)}
    (v : Surface.Away ℚ p bad) (d : ℕ)

local instance sourceSheets : Fintype (Sheets principalFour (tower v d)) :=
  @Fintype.ofFinite _ (four_sheets _)

local instance operatorSheets (t : FinitePart ℚ) : Fintype (Sheets (commonLevel v d) t) :=
  @Fintype.ofFinite _ (sheets_finite_at v d t)

abbrev BasisIndex := Sheets principalFour (tower v d)
abbrev Forms := ↥(analyticSections (commonLevel v d))
def family (j : BasisIndex v d) : Forms v d := thetaTranslate (moves (tower v d)) j

abbrev Test (p : ℕ) (bad : Finset (Surface.Place ℚ)) :=
  Surface.Away ℚ p bad × Bool × Global ℚ

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (basis : Module.Basis Index ℤ_[p] (Surface.Integral A p))

def target (i : Surface.Away ℚ p bad × Fin 3) :=
  Surface.complexRead p (integralReading A basis bad i)

def errorAt (a : Test p bad) : Forms v d →ₗ[ℂ] ℂ :=
  let L := commonLevel v d
  let op := analyticHecke L (symbol a.1 a.2.1)
  let c := target A basis (a.1,if a.2.1 then 2 else 1)
  let read : Forms v d →ₗ[ℂ] ℂ := (LinearMap.proj a.2.2).comp ((adelic L).comp (analyticSections L).subtype)
  read.comp op - c • read

def jointMatch (f : Forms v d) : Prop :=
  ∀ i : Surface.Away ℚ p bad × Fin 3,
    sectionHecke (commonLevel v d) (heckeElement ℚ p bad i) f.val =
      target A basis i • f.val

theorem central_span (f : Forms v d) (hf : f ∈ space (family v d))
    (w : Surface.Away ℚ p bad) :
    sectionHecke (commonLevel v d) (heckeElement ℚ p bad (w,0)) f.val =
      target A basis (w,0) • f.val := by
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨j,rfl⟩ := hm
    exact translated_central A basis bad (moves (tower v d)) j w
  | zero => rw [Submodule.coe_zero,map_zero,smul_zero]
  | add a b _ _ ha hb => rw [Submodule.coe_add,map_add,ha,hb,smul_add]
  | smul t a _ ha => rw [Submodule.coe_smul_of_tower,map_smul,ha,smul_comm]

theorem test_value (a : Test p bad) (f : Forms v d) :
    errorAt v d A basis a f =
      adelic (commonLevel v d) (sectionHecke (commonLevel v d) (symbol a.1 a.2.1) f.val) a.2.2 -
        target A basis (a.1,if a.2.1 then 2 else 1) * adelic (commonLevel v d) f.val a.2.2 := by
  rfl

theorem all_tests (f : Forms v d) (hf : f ∈ space (family v d)) :
    (∀ a, errorAt v d A basis a f = 0) ↔ jointMatch v d A basis f := by
  constructor
  · intro ok
    have both (w : Surface.Away ℚ p bad) (m : Bool) :
        sectionHecke (commonLevel v d) (symbol w m) f.val =
          target A basis (w,if m then 2 else 1) • f.val := by
      apply adelic_injective
      rw [map_smul]
      funext g
      have e := ok (w,m,g)
      rw [test_value] at e
      exact sub_eq_zero.mp e
    rintro ⟨w,i⟩
    fin_cases i
    · exact central_span v d A basis f hf w
    · exact both w false
    · exact both w true
  intro ok a
  rw [test_value,symbol,ok,map_smul,Pi.smul_apply,smul_eq_mul,sub_self]


/-- Select inside the original analytic span. Only actual evaluations of
the noncentral Hecke operators are used. The same finite list tests every
linear combination, including combinations with nonunique coordinates. -/
theorem joint_selection :
    let B := family v d
    let L := commonLevel v d
    let R := errorAt v d A basis
    ∃ plan : List (Test p bad × Forms v d),
      plan.length ≤ Fintype.card (BasisIndex v d) ∧
      (∀ z ∈ plan, z.2 ∈ space B ∧ R z.1 z.2 = 1) ∧
      (∀ f ∈ space B, (∀ z ∈ plan, R z.1 f = 0) ↔ jointMatch v d A basis f) ∧
      (∀ j, (∃ c : BasisIndex v d → ℂ, ∑ k, c k • B k = run R plan (B j)) ∧
        jointMatch v d A basis (run R plan (B j))) ∧
      ((∃ c : BasisIndex v d → ℂ, let f := ∑ j, c j • B j
        adelic L f.val ≠ 0 ∧ (∃ J, realizes L f.val J) ∧
        ∀ i : Surface.Away ℚ p bad × Fin 3,
          sectionHecke L (heckeElement ℚ p bad i) f.val =
          Surface.readback bad (Radial.system (Surface.spinFactor A basis bad)) i • f.val) ∨
        (∀ f ∈ space B, f ≠ 0 → ∃ z ∈ plan, R z.1 f ≠ 0)) := by
  intro B L R
  obtain ⟨plan,size,pivots,candidates,tests,split⟩ := SheetSelection.complete R B
  have result (j) : jointMatch v d A basis (run R plan (B j)) := by
    have mem : run R plan (B j) ∈ space B :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mpr (candidates j).1
    exact (all_tests v d A basis _ mem).mp (candidates j).2
  refine ⟨plan,size,pivots,fun f hf =>
    (tests f hf).trans (all_tests v d A basis f hf),fun j => ⟨(candidates j).1,result j⟩,?_⟩
  rcases split with ⟨j,nz⟩|absent
  · obtain ⟨c,eq⟩ := (candidates j).1
    left
    refine ⟨c,?_⟩
    intro f
    have same : f = run R plan (B j) := eq
    have live : f.val ≠ 0 := fun zero => nz (same.symm.trans (Subtype.ext zero))
    refine ⟨fun zero => live (adelic_injective L (zero.trans (map_zero _).symm)),
      section_constituent L _ live,?_⟩
    intro i
    have value : target A basis i =
        Surface.readback bad (Radial.system (Surface.spinFactor A basis bad)) i := by
      rw [Surface.readings_recovered]
      exact integralReading_eq_readings A basis bad i
    rw [← value,same]
    exact result j i
  exact Or.inr absent

#print axioms central_span
#print axioms all_tests
#print axioms joint_selection
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatch
