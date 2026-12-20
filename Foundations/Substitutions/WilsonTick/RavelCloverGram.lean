import Foundations.Substitutions.WilsonTick.RavelCloverProjection

/-! # Orthogonal splitting of the entire finite reflection Gram matrix -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h)

def cloverF (μ : Measure (Configuration g l)) (n : ℕ) :=
  cloverPair μ 0 (tsite l n)

omit [haar.IsHaarMeasure] in
include hl in
theorem clover_entry {t s : ℕ} (ht : 1 ≤ t) (ht' : t+2 ≤ h)
    (hs : 1 ≤ s) (hs' : s+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (cloverObs (h := h) μ t) (cloverObs μ s) = cloverF μ (t+s+1) := by
  intro μ
  have tx : siteTime (tsite l t) = t := siteTime_tsite (by omega)
  have ty : siteTime (tsite l s) = s := siteTime_tsite (by omega)
  have eq : tsite l (t+s+1) + reflSite (tsite l s) = tsite l t := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [reflSite_tsite,tsite,Pi.add_apply,Pi.single_eq_same]
      push_cast
      ring
    · simp [reflSite_tsite,tsite,hi]
  have lo : 1 ≤ siteTime (tsite l t) := by omega
  have fit : siteTime (tsite l t)+2 ≤ h := by omega
  have los : 1 ≤ siteTime (tsite l s) := by omega
  have fits : siteTime (tsite l s)+2 ≤ h := by omega
  simp only [reflForm,cloverObs,clover_pos hl lo fit,clover_mir hl los fits]
  change cloverPair μ _ _ = _
  rw [clover_comm]
  simpa only [eq,zero_add,cloverF] using clover_pair_shift (β := β) haar 0
    (tsite l (t+s+1)) (reflSite (tsite l s))

def rejectedObs (μ : Measure (Configuration g l)) (t : ℕ) :=
  sliceObs (h := h) μ t - cloverObs μ t

theorem rejected_cont (μ : Measure (Configuration g l)) (t : ℕ) :
    Continuous (rejectedObs (h := h) μ t) :=
  (sliceObs_continuous _ _).sub (cloverObs_cont _ _)

include hl hh in
theorem rejected_entry {t s : ℕ} (ht : 1 ≤ t) (ht' : t+2 ≤ h)
    (hs : 1 ≤ s) (hs' : s+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (rejectedObs (h := h) μ t) (rejectedObs μ s) =
      sliceF μ (t+s+1) - cloverF μ (t+s+1) := by
  intro μ
  let X := sliceObs (h := h) μ
  let Y := cloverObs (h := h) μ
  have cx (j) : Continuous (X j) := sliceObs_continuous _ _
  have cy (j) : Continuous (Y j) := cloverObs_cont _ _
  have e : reflForm μ (X t - Y t) (X s - Y s) =
      (reflForm μ (X t) (X s) - reflForm μ (X t) (Y s)) -
      (reflForm μ (Y t) (X s) - reflForm μ (Y t) (Y s)) := by
    have a := reflForm_integrable μ (cx t) (cx s)
    have b := reflForm_integrable μ (cx t) (cy s)
    have c := reflForm_integrable μ (cy t) (cx s)
    have d := reflForm_integrable μ (cy t) (cy s)
    unfold reflForm
    rw [← integral_sub a b,← integral_sub c d]
    refine Eq.trans ?_ (integral_sub (a.sub b) (c.sub d))
    exact integral_congr_ae (Eventually.of_forall fun U => by simp only [Pi.sub_apply]; ring)
  have p : reflForm μ (Y t) (X s) = reflForm μ (Y t) (Y s) := by
    rw [wilson_reflForm_symm (β := β) hl hh haar (cy t) (cx s),
        wilson_reflForm_symm (β := β) hl hh haar (cy t) (cy s)]
    exact clover_projected haar hl hh hs hs' ht ht'
  have q : reflForm μ (X t) (Y s) = reflForm μ (Y t) (Y s) :=
    clover_projected haar hl hh ht ht' hs hs'
  rw [p,q,sub_self,sub_zero] at e
  exact e.trans (congrArg₂ (· - ·) (reflForm_slices hl hh haar ht ht' hs hs')
    (clover_entry haar hl ht ht' hs hs'))

def reflectedSum {ι : Type*} [Fintype ι] (A : ℕ → ℝ) (t : ι → ℕ) (v : ι → ℝ) :=
  ∑ i, ∑ j, v i * v j * A (t i+t j+1)

include hl hh in
theorem clover_gram_order (hb : 0 ≤ β) {ι : Type*} [Fintype ι] (t : ι → ℕ) (v : ι → ℝ)
    (lo : ∀ i, 1 ≤ t i) (fit : ∀ i, t i+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    0 ≤ reflectedSum (cloverF μ) t v ∧
    reflectedSum (cloverF μ) t v ≤ reflectedSum (sliceF μ) t v := by
  intro μ
  have pos (X : ι → (PosLink (l := l) h → g.image) → ℝ) (cx : ∀ i, Continuous (X i)) :
      0 ≤ ∑ i, ∑ j, v i * v j * reflForm μ (X i) (X j) := by
    rw [← SlicePacket.weighted_form μ X X cx cx v]
    exact reflForm_self_nonneg hl hh hb haar
      (continuous_finsetSum _ fun i _ => (cx i).const_mul _)
  constructor
  · have a := pos (fun i => cloverObs μ (t i)) (fun i => cloverObs_cont _ _)
    have e (i j) : reflForm μ (cloverObs (h := h) μ (t i)) (cloverObs μ (t j)) =
        cloverF μ (t i+t j+1) := clover_entry (β := β) haar hl (lo i) (fit i) (lo j) (fit j)
    simp_rw [e] at a
    exact a
  · have a := pos (fun i => rejectedObs μ (t i)) (fun i => rejected_cont _ _)
    have e (i j) : reflForm μ (rejectedObs (h := h) μ (t i)) (rejectedObs μ (t j)) =
        sliceF μ (t i+t j+1) - cloverF μ (t i+t j+1) :=
      rejected_entry (β := β) haar hl hh (lo i) (fit i) (lo j) (fit j)
    simp_rw [e,mul_sub,Finset.sum_sub_distrib] at a
    exact sub_nonneg.mp a

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_gram_order
