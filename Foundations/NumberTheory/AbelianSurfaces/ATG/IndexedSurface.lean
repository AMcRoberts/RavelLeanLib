import Foundations.NumberTheory.AbelianSurfaces.ATG.Correction
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (K : Subgroup FiniteG) [∀ a, Fintype (Sheets K a)]
    (compact : IsCompact (K : Set FiniteG)) (c : Label p bad → ℂ)

theorem even_unchanged (U : Good p bad → ℝ → ℂ)
    (v : Good p bad) (m : ℕ) (even : m % 2 = 0) (i : Fin (spinRow K v m).length) :
    corrected K compact c U (spinPath K v m i) = amplitude K c (spinPath K v m i) := by
  apply clean_read
  intro u
  obtain ⟨_,ord,off⟩ := path_data K compact v m i
  by_cases same : u = v
  · subst u
    have ne : orderAt (placeOf v) (spinPath K v m i) % 2 ≠ 1 := by omega
    rw [impulse,mode,if_neg ne]
    split <;> simp
  · simp [impulse,off u same]

theorem center_profile (central : CentralData K c) (U : Good p bad → ℝ → ℂ) :
    FiniteProfile K (fun v => heckeElement ℚ p bad (v,0)) (fun v => c (v,0))
      (corrected K compact c U) := by
  refine ⟨corrected_rat K compact c U,corrected_level K compact c U,fun v b => ?_⟩
  rw [← step_eq_move]
  have step (s : Sheets K (heckeElement ℚ p bad (v,0))) :
      corrected K compact c U (b * stepAt K _ s) =
        part K c (v,0) * corrected K compact c U b := by
    rw [stepAt,← mul_assoc,corrected_center K compact c U central,
      corrected_level K compact c U _ _ s.out.property]
  have nz := sheet_nonzero K (heckeElement ℚ p bad (v,0))
  simp only [step,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,part,← mul_assoc,mul_div_cancel₀ _ nz]

theorem corrected_first (central : CentralData K c) (U : Good p bad → ℝ → ℂ)
    (init : InitialZero K compact U) (i : Label p bad) :
    ∑ j, corrected K compact c U (1 * move K (heckeElement ℚ p bad) i j) = c i := by
  obtain ⟨v,j⟩ := i
  rw [← step_eq_move K (heckeElement ℚ p bad)]
  have eq := fresh_sum K compact c central 1 (finite_one K) v j (unused_one K v)
  rw [amplitude_one K c central,mul_one] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro s _
  exact clean_read K compact c U (clean_child K compact U init _ (clean_one K compact U)
    v j s.out (unused_one K v))

section Surface
variable (L : Subgroup FiniteG) (lc : IsCompact (L : Set FiniteG)) (lo : IsOpen (L : Set FiniteG))
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] [Fact p.Prime]
    (d : Surface.FirstLevel A p) (badPlaces : Finset (Surface.Place ℚ))

/-- Simultaneous interpolation on one weight-two algebraic section.
The last equality records the exact remaining even row total. -/
theorem indexed_surface {x y : ℝ} (indep : IndependentPair x y) :
    let _ : ∀ g, Fintype (Sheets L g) := localSheets L lc lo
    let t := heckeElement ℚ p badPlaces
    let a := eigenvalues A d badPlaces
    let z := point (origin x y)
    ∃ f : sections L, f.val z 1 = 1 ∧ adelic L f ≠ 0 ∧ (∃ J, realizes L f J) ∧
      value L badPlaces f z 1 = a ∧
      (∀ v : Good p badPlaces, sectionHecke L (t (v,0)) f = a (v,0) • f) ∧
      (∀ w : List (Label p badPlaces), DistinctPlaces w →
        ∑ u, f.val z (endpoint L (w.map t) u) = (w.map a).prod) ∧
      (∀ v : Good p badPlaces, ∀ m : ℕ, m % 2 = 1 →
        ∑ i, f.val z (spinPath L v m i) = a (v,1) ^ m) ∧
      (∀ v : Good p badPlaces, ∀ m : ℕ, m % 2 = 0 →
        ∑ i, f.val z (spinPath L v m i) =
          scale ℚ (t (v,1)) ^ m * ((sheetCount L t (v,1) : ℂ)^m +
            (middleCount L v m : ℂ) * (relative L a (v,2) - 1))) := by
  intro inst t a z
  have central : CentralData L a := surface_central L A d badPlaces
  obtain ⟨U,init,odd⟩ := all_odd L lc a central
  obtain ⟨f,read,eig⟩ := marked_extension L _ _ indep (center_profile L lc a central U)
  have val : f.val z = corrected L lc a U := read
  have one : f.val z 1 = 1 := by
    rw [val,clean_read L lc a U (clean_one L lc U),amplitude_one L a central]
  have live : adelic L f ≠ 0 := by
    intro e
    have zero : f.val z 1 = 0 := congrFun e (origin x y,1)
    exact one_ne_zero (one.symm.trans zero)
  have hit : ∀ i, (sectionHecke L (t i) f).val z 1 = a i := by
    intro i
    rw [single_action L t,val]
    exact corrected_first L lc a central U init i
  refine ⟨f,one,live,section_constituent L f (fun e => live (by rw [e,map_zero])),
    readings_at_mark L A d badPlaces f z one hit,eig,?_,?_,?_⟩
  · intro w nd
    rw [val]
    exact corrected_word L lc a U central init w nd
  · intro v m h
    rw [val]
    exact odd v m h
  · intro v m h
    rw [val]
    simp only [even_unchanged L lc a U v m h]
    exact even_sum L lc a v central m h
end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

