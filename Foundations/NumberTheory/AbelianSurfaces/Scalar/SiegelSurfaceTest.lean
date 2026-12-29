import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSheetAction

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open NumberField IsDedekindDomain Places ArithmeticDiagram SpinSheets Rat.HeightOneSpectrum
open AlgebraicGeometry CategoryTheory FiniteSurvivalModularity
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem good_place (p : ℕ) [Fact p.Prime] (bad : Finset (Surface.Place ℚ)) (B : ℕ) :
    ∃ v : Surface.Away ℚ p bad, 2 < prime v ∧ B < prime v := by
  let f := fun u : Surface.Place ℚ => natGenerator (placeSpectrum ℚ u)
  let M := max (max 2 p) (max B (bad.sup f))
  obtain ⟨r,lt,pr⟩ := Nat.exists_infinite_primes (M+1)
  have bound : M < r := lt
  let w : RatPlace := primesEquiv.symm ⟨r,pr⟩
  let a : Surface.Place ℚ := ⟨w.asIdeal,w.isMaximal⟩
  have gen : natGenerator w = r :=
    congrArg Subtype.val (primesEquiv.apply_symm_apply ⟨r,pr⟩)
  have eq : f a = r := gen
  have out : a ∉ bad := by
    intro mem
    have small : f a ≤ M := (Finset.le_sup (f := f) mem).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact bound.not_ge (eq ▸ small)
  have away : (p : 𝓞 ℚ) ∉ a.val := by
    intro mem
    have dv := (Central.member w (p : ℤ)).mp (by simpa using mem)
    rw [gen] at dv
    have le := Nat.le_of_dvd (Fact.out : p.Prime).pos (Int.ofNat_dvd.mp dv)
    exact bound.not_ge (le.trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨⟨a,away,out⟩,?_⟩
  change 2 < f a ∧ B < f a
  rw [eq]
  exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) bound,
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) bound⟩

variable {p : ℕ} [Fact p.Prime] {bad : Finset (Surface.Place ℚ)}
    (v : Surface.Away ℚ p bad)

omit [Fact p.Prime] in
theorem sheets_finite_at (d : ℕ) (t : FinitePart ℚ) : Finite (Sheets (commonLevel v d) t) := by
  let : Fintype (Sheets principalFour (tower v d)) := @Fintype.ofFinite _ (four_sheets _)
  have le : commonLevel v d ≤ principalFour := inf_le_left
  exact open_sub_integralLevel_sheets_finite ℚ
    (le.trans (congruenceLevel_le_integral ℚ fourSupport fourDepth))
    (translationLevel_open _) t

local instance finiteAt (d : ℕ) (t : FinitePart ℚ) : Fintype (Sheets (commonLevel v d) t) :=
  @Fintype.ofFinite _ (sheets_finite_at v d t)

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Surface.Integral A p))

/-- At the same good place used for the sheet lift, a single nonzero
section satisfies the central reading but neither noncentral reading. -/
theorem same_sheet (hp : 2 < prime v) (d : ℕ) (hd : 0 < d) :
    ∃ j : Sheets principalFour (tower v d),
      let f := (thetaTranslate (moves (tower v d)) j).val
      let L := commonLevel v d
      let H := fun r => sectionHecke L (heckeElement ℚ p bad (v,r)) f
      let c := fun r => Surface.complexRead p (integralReading A b bad (v,r))
      adelic L f ≠ 0 ∧ H 0 = c 0 • f ∧ H 1 ≠ c 1 • f ∧ H 2 ≠ c 2 • f := by
  have pos : 0 < depth v.val d := hd.trans_le (Nat.le_add_left _ _)
  refine ⟨oppositeSheet v hp d,?_⟩
  intro f L H c
  refine ⟨thetaTranslate_nonzero _ _,?_,?_,?_⟩
  · exact SurfaceMatch.translated_central A b bad (moves (tower v d)) (oppositeSheet v hp d) v
  · exact no_scalar v hp d pos false (c 1)
  · exact no_scalar v hp d pos true (c 2)

#print axioms good_place
#print axioms same_sheet
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
