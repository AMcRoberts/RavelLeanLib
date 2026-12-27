import Foundations.NumberTheory.AbelianSurfaces.ATG.Ordering
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
    [∀ g, Fintype (Sheets K g)]

def actWord (w : List (Label p bad)) : Module.End ℂ (sections K) :=
  (w.map fun i => sectionHecke K (heckeElement ℚ p bad i)).prod

theorem act_cons (i : Label p bad) (w : List (Label p bad)) (f : sections K) :
    actWord K (i::w) f = sectionHecke K (heckeElement ℚ p bad i) (actWord K w f) := by
  rw [actWord,List.map_cons,List.prod_cons,Module.End.mul_apply]
  rfl

theorem act_expansion (w : List (Label p bad)) (f : sections K) (z : FrameOrbit ℚ) (b : FiniteG) :
    (actWord K w f).val z b = ∑ r, f.val z (b * endAt K w r) := by
  induction w generalizing b with
  | nil =>
    change f.val z b = ∑ _ : Unit, f.val z (b*1)
    simp
  | cons i w ih =>
    rw [act_cons,single_action K (heckeElement ℚ p bad),← step_eq_move K (heckeElement ℚ p bad)]
    change _ = ∑ r : Sheets K (heckeElement ℚ p bad i) × Paths K w,
      f.val z (b * (stepAt K _ r.1 * endAt K w r.2))
    rw [Fintype.sum_prod_type]
    simp only [ih,mul_assoc]

theorem act_power (i : Label p bad) (m : ℕ) :
    actWord K (List.replicate m i) = sectionHecke K (heckeElement ℚ p bad i) ^ m := by
  simp [actWord]

theorem act_center (v : Good p bad) (w : List (Label p bad)) (f : sections K) :
    sectionHecke K (heckeElement ℚ p bad (v,0)) (actWord K w f) =
      actWord K w (sectionHecke K (heckeElement ℚ p bad (v,0)) f) := by
  apply Subtype.ext
  funext z b
  have cent := central_commutes p bad v
  rw [central_translate K _ cent,act_expansion,act_expansion]
  apply Finset.sum_congr rfl
  intro i _
  rw [central_translate K _ cent,mul_assoc,mul_assoc,Subgroup.mem_center_iff.mp cent]

def noncentral (w : List (Label p bad)) := w.filter (fun i => decide (i.2 ≠ 0))
def centers (w : List (Label p bad)) := w.filter (fun i => decide (i.2 = 0))

theorem filtered_ordinary (w : List (Label p bad)) : Ordinary (noncentral w) := by
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

theorem filtered_distinct (w : List (Label p bad)) (nd : DistinctPlaces w) :
    DistinctPlaces (noncentral w) :=
  nd.sublist ((List.filter_sublist (p := fun i : Label p bad => decide (i.2 ≠ 0))).map _)

theorem split_center (c : Label p bad → ℂ) (w : List (Label p bad)) :
    (w.map c).prod = ((centers w).map c).prod * ((noncentral w).map c).prod := by
  induction w with
  | nil => simp [centers,noncentral]
  | cons i w ih =>
    by_cases e : i.2 = 0 <;>
      simp [centers,noncentral,e] at ih ⊢ <;>
      rw [ih] <;> ring

theorem remove_center (c : Label p bad → ℂ) (f : sections K)
    (law : ∀ v : Good p bad,
      sectionHecke K (heckeElement ℚ p bad (v,0)) f = c (v,0) • f) (w : List (Label p bad)) :
    actWord K w f = ((centers w).map c).prod • actWord K (noncentral w) f := by
  induction w with
  | nil => simp [centers,noncentral]
  | cons i w ih =>
    obtain ⟨v,j⟩ := i
    by_cases e : j = 0
    · subst j
      rw [act_cons,act_center,law,map_smul,ih,smul_smul]
      simp [centers,noncentral]
    · have cc : centers ((v,j)::w) = centers w := by simp [centers,e]
      have nn : noncentral ((v,j)::w) = (v,j)::noncentral w := by
        simp [noncentral,e]
      rw [cc,nn,act_cons,act_cons,ih,map_smul]

/-- Center invariance allows every scalar step to be removed, including
ones interlaced with noncentral moves. -/
theorem restore (c : Label p bad → ℂ) (f : sections K)
    (law : ∀ v : Good p bad,
      sectionHecke K (heckeElement ℚ p bad (v,0)) f = c (v,0) • f)
    (w : List (Label p bad)) (z : FrameOrbit ℚ)
    (pass : (actWord K (noncentral w) f).val z 1 = ((noncentral w).map c).prod) :
    (actWord K w f).val z 1 = (w.map c).prod := by
  rw [remove_center K c f law,split_center c w]
  change _ * (actWord K (noncentral w) f).val z 1 = _
  rw [pass]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

