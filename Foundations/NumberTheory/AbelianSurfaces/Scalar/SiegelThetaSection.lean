import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaDescent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelRationalLevel

/-! The fourth power of the genus-two theta series, as an actual nonzero
analytic section at principal level four and every finer level. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix NumberField Places
open scoped Matrix.Norms.Elementwise
noncomputable section

theorem principalFour_action {γ : Rational ℚ} (h : finiteMap ℚ γ ∈ principalFour)
    (v : InfinitePlace ℚ) :
    atPlace (infiniteRead v) (archMap ℚ γ) ∈ thetaActions := by
  obtain ⟨X,sym,_,atInfinity⟩ := principalFour_symplectic h
  rw [← atInfinity v]
  apply ThetaDescent.principal_two _ sym
  ext i j
  simp only [ThetaDescent.binary,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,eq_intCast,Int.cast_add,Int.cast_mul]
  by_cases eq : i = j <;> simp [Matrix.one_apply,eq,show (4 : ZMod 2) = 0 by decide]

theorem principalFour_theta {γ : Rational ℚ} (h : finiteMap ℚ γ ∈ principalFour)
    (Z : Plane) (hz : Z ∈ SiegelHalf) :
    let M := atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)
    siegelTheta4 (siegelAct M Z) =
      (blockC M * Z + blockD M).det ^ 2 * siegelTheta4 Z :=
  (thetaAction_formula (principalFour_action h _) hz).2.2

def thetaSection {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) :
    analyticSections K :=
  classicalToAdelic K
    (fun _ h => principalFour_multiplier (hk h)) siegelTheta4
    (fun _ hz => siegelTheta4_analyticAt hz)
    (fun _ h => principalFour_theta (hk h))

theorem thetaSection_one {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) :
    adelic K (thetaSection hk).val (1,1) = siegelTheta4 (Complex.I • (1 : Plane)) :=
  classicalToAdelic_apply_one K _ _ _ _

theorem thetaSection_nonzero {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) :
    adelic K (thetaSection hk).val ≠ 0 := by
  intro silent
  have eq := thetaSection_one hk
  rw [silent] at eq
  exact siegelTheta4_I_ne_zero eq.symm

theorem thetaSection_constituent {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) :
    ∃ J, realizes K (thetaSection hk).val J := by
  apply section_constituent
  intro eq
  apply thetaSection_nonzero hk
  rw [eq,map_zero]

/-- The level and the section are fixed independently of the Hecke operator. -/
theorem principalFour_section :
    IsOpen (principalFour : Set (FinitePart ℚ)) ∧
    IsCompact (principalFour : Set (FinitePart ℚ)) ∧
    (∀ t, Finite (Sheets principalFour t)) ∧
    ∃ f : analyticSections principalFour,
      adelic principalFour f.val (1,1) = siegelTheta4 (Complex.I • (1 : Plane)) ∧
      adelic principalFour f.val ≠ 0 ∧
      (∃ J, realizes principalFour f.val J) ∧
      ∀ t : FinitePart ℚ, ∀ _inst : Fintype (Sheets principalFour t),
        sectionHecke principalFour t f.val ∈ analyticSections principalFour := by
  refine ⟨four_open,four_compact,four_sheets,thetaSection le_rfl,
    thetaSection_one le_rfl,thetaSection_nonzero le_rfl,thetaSection_constituent le_rfl,?_⟩
  intro t inst
  exact hecke_analytic principalFour t _ (thetaSection le_rfl).property

#print axioms principalFour_action
#print axioms principalFour_theta
#print axioms thetaSection
#print axioms thetaSection_nonzero
#print axioms thetaSection_constituent
#print axioms principalFour_section

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
