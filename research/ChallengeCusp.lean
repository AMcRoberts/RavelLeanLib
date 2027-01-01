import research.ChallengeSatake
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicOrbits

namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.Challenge
open Scalar Scalar.Places ATG LocalHecke
open NumberField Matrix RamanujanBound.Statement MeasureTheory Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option maxHeartbeats 2400000
set_option autoImplicit false

variable {n : ℕ} {bad : Finset Place} (P : LocalPolyFamily n bad)

theorem unipotent_value (k : ℕ) (x : Fin n → Fin n → 𝔸[ℚ]) :
    full P (unipotent k x) = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro w
  let g := projGLAt n w (finite n (unipotent k x))
  have entry (i j : Fin n) : g.val i j =
      (((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) +
        (Matrix.of fun i j => if i.val < k ∧ k ≤ j.val then x i j else 0)) i j).2 w := by
    rfl
  have low : g ∈ glB w n := by
    intro i j h
    have no : ¬(i.val < k ∧ k ≤ j.val) := fun t =>
      (not_lt_of_ge (le_trans t.2 h.le)) t.1
    rw [entry,Matrix.add_apply,Matrix.one_apply_ne (ne_of_gt h),Matrix.of_apply,if_neg no,zero_add]
    rfl
  have diag (i : Fin n) : g.val i i = 1 := by
    have no : ¬(i.val < k ∧ k ≤ i.val) := fun t => t.1.not_ge t.2
    rw [entry,Matrix.add_apply,Matrix.one_apply_eq,Matrix.of_apply,if_neg no,add_zero]
    rfl
  have eq := phiGL_eq_of_decomp w (glPlaceParams P w) (⟨g,low⟩ : glB w n) 1
  rw [Subgroup.coe_one,mul_one] at eq
  refine eq.trans ?_
  change ∏ i : Fin n, (glPlaceParams P w i : ℂ) ^ ord w (g.val i i) = 1
  simp only [diag,ord_one,zpow_zero,Finset.prod_const_one]

private instance : CompactSpace (AdeleClass ℚ) := by
  let box := Set.Icc (0:ℝ) 1 × ↥(intSubring ℚ)
  let : CompactSpace (intSubring ℚ) := isCompact_iff_compactSpace.mp (intSubring_isCompact ℚ)
  let : CompactSpace box := inferInstanceAs (CompactSpace (Set.Icc (0:ℝ) 1 × ↥(intSubring ℚ)))
  let project : box → AdeleClass ℚ := fun b =>
    QuotientAddGroup.mk ((Cusp.ratInfRingEquiv.symm b.1.val,b.2.val) : 𝔸[ℚ])
  have cont : Continuous project := continuous_quot_mk.comp
    ((Cusp.ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have onto : Function.Surjective project := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | _ x =>
      obtain ⟨⟨a,b⟩,eq,_⟩ := Cusp.ratAdele_decomp x
      refine ⟨(⟨b.1.val,Set.Ico_subset_Icc_self b.1.property⟩,b.2),?_⟩
      change QuotientAddGroup.mk (Cusp.boxVal b) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq,eq]
      refine ⟨a,?_⟩
      change Cusp.ratDiag a = -Cusp.boxVal b + (Cusp.ratDiag a + Cusp.boxVal b)
      abel
  rw [← isCompact_univ_iff,← onto.range_eq]
  exact isCompact_range cont

private instance : SecondCountableTopology (AdeleClass ℚ) := by
  let : SecondCountableTopology 𝔸ᶠ[ℚ] := finite_countable ℚ
  let : SecondCountableTopology (InfiniteAdeleRing ℚ) := infinite_countable ℚ
  let : SecondCountableTopology 𝔸[ℚ] :=
    inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing ℚ × 𝔸ᶠ[ℚ]))
  unfold AdeleClass
  infer_instance

theorem constant_term (hn : 1 < n) : ¬ IsCuspidal (full P) := by
  let X := Fin n → Fin n → AdeleClass ℚ
  let : MeasurableSpace (AdeleClass ℚ) := borel _
  let : BorelSpace (AdeleClass ℚ) := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  intro cusp
  have vanishes := cusp μ 1 zero_lt_one hn 1
  simp only [mul_one,unipotent_value,integral_const] at vanishes
  have pos : 0 < μ.real Set.univ := measureReal_univ_pos
  exact (smul_ne_zero pos.ne' (one_ne_zero : (1:ℂ) ≠ 0)) vanishes

theorem surface_test {A : Surface.Variety} (M : Model A) (bad : Finset Place) :
    ¬ IsCuspForm (full (twist (surfacePolyFamily M bad))) :=
  fun e => constant_term _ (by decide : 1 < 4) e.cuspidal

#print axioms constant_term
#print axioms surface_test
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.Challenge
