import Foundations.Substitutions.WilsonTick.RavelCloverJoint

/-! # The corner average is an orthogonal projection for every axial reflection pair -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

theorem clover_turn (hl : l.val = 2*h) (hh : 2 ≤ h) (i : Axis) (x : Site l)
    (U : Configuration g l) : cloverEnergy x (turnConf i U) = cloverEnergy (turnSite i x) U := by
  unfold cloverEnergy
  simp_rw [cornerAction_turn hl hh]
  exact congrArg (· / 16) (Equiv.sum_comp (turnBit_invol i).toPerm
    (fun b => cornerAction (turnSite i x) b U))

def cloverObs (μ : Measure (Configuration g l)) (t : ℕ) (X : PosLink (l := l) h → g.image) :=
  cloverEnergy (tsite l t) (recon X 1 1) - sliceMean μ

theorem cloverObs_cont (μ : Measure (Configuration g l)) (t : ℕ) :
    Continuous (cloverObs (h := h) μ t) :=
  ((clover_cont _).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

theorem clover_pos (hl : l.val = 2*h) {x : Site l}
    (lo : 1 ≤ siteTime x) (fit : siteTime x+2 ≤ h) (U : Configuration g l) :
    cloverEnergy x (recon (posPart (h := h) U) 1 1) = cloverEnergy x U := by
  simp only [clover_as_slices,signedSlice_pos hl lo fit]

theorem clover_mir (hl : l.val = 2*h) {x : Site l}
    (lo : 1 ≤ siteTime x) (fit : siteTime x+2 ≤ h) (U : Configuration g l) :
    cloverEnergy x (recon (mirPart (h := h) U) 1 1) = cloverEnergy (reflSite x) U := by
  simp only [clover_as_slices,signedSlice_mir hl lo fit]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h)

include hl hh in
theorem axial_projection (x y : Site l) (ax : ∀ i, i ≠ timeAxis → x i = 0)
    (ay : ∀ i, i ≠ timeAxis → y i = 0) :
    let μ := wilsonLaw g l β haar
    (∫ U, (symE x U - sliceMean μ)*(cloverEnergy y U - sliceMean μ) ∂μ) =
      cloverPair μ x y := by
  intro μ
  let Y := fun U : Configuration g l => cloverEnergy y U - sliceMean μ
  let A := ∫ U, (symE x U - sliceMean μ) * Y U ∂μ
  have inv (b : AxisBits) : (∫ U, (signedSlice b x U - sliceMean μ) * Y U ∂μ) = A := by
    induction b using all_bits with
    | a => simp only [signedSlice_front,A]
    | step i b ih =>
      by_cases e : i = timeAxis
      · subst i
        have flip (U : Configuration g l) :
            signedSlice (turnBit timeAxis b) x U = signedSlice b x U := by
          unfold signedSlice
          rw [turnBit_invol timeAxis b,add_comm]
        simp_rw [flip]
        exact ih
      · have tx : turnSite i x = x := by
          unfold turnSite
          rw [show -x i = x i by rw [ax i e,neg_zero],Function.update_eq_self]
        have ty : turnSite i y = y := by
          unfold turnSite
          rw [show -y i = y i by rw [ay i e,neg_zero],Function.update_eq_self]
        have eq := turn_integral (β := β) hl hh haar i
          (fun U => (signedSlice b x U - sliceMean μ)*Y U)
        simp only [Y,clover_turn hl hh,signedSlice_turn hl hh,tx,ty] at eq
        exact eq.trans ih
  have hi (b : AxisBits) : Integrable (fun U => (signedSlice b x U - sliceMean μ)*Y U) μ :=
    (((signedSlice_cont _ _).sub continuous_const).mul
      ((clover_cont _).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e (U : Configuration g l) :
      (cloverEnergy x U - sliceMean μ)*Y U =
      (∑ b : AxisBits, (signedSlice b x U - sliceMean μ)*Y U)/16 := by
    rw [clover_as_slices,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      show Fintype.card AxisBits = 16 by decide,nsmul_eq_mul]
    push_cast
    ring
  change A = ∫ U, (cloverEnergy x U - sliceMean μ)*Y U ∂μ
  simp_rw [e]
  rw [integral_div,integral_finsetSum _ fun b _ => hi b]
  simp_rw [inv]
  simp [show Fintype.card AxisBits = 16 by decide]

include hl hh in
theorem clover_projected {t s : ℕ} (ht : 1 ≤ t) (ht' : t+2 ≤ h)
    (hs : 1 ≤ s) (hs' : s+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (sliceObs (h := h) μ t) (cloverObs μ s) =
      reflForm μ (cloverObs (h := h) μ t) (cloverObs μ s) := by
  intro μ
  have tx : siteTime (tsite l t) = t := siteTime_tsite (by omega)
  have ty : siteTime (tsite l s) = s := siteTime_tsite (by omega)
  have lo : 1 ≤ siteTime (tsite l t) := tx.symm ▸ ht
  have fit : siteTime (tsite l t)+2 ≤ h := by omega
  have los : 1 ≤ siteTime (tsite l s) := by omega
  have fits : siteTime (tsite l s)+2 ≤ h := by omega
  simp only [reflForm,sliceObs,cloverObs,symE_posPart hl (by omega) lo fit,
    clover_pos hl lo fit,clover_mir hl los fits]
  exact axial_projection (β := β) haar hl hh _ _ (fun _ i => by simp [tsite,i])
    (fun _ i => by simp [reflSite,tsite,i])

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_projected
