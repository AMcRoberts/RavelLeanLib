import Foundations.Substitutions.WilsonTick.RavelSpatialTransmission
import Foundations.Substitutions.WilsonTick.RavelTraceSpatial

/-! # A nonzero time-symmetric slice correlation at separation three -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 3 ≤ h)

include hl hh in
private theorem cap_time (i : Fin 3) : siteTime (capSite l i + eT l) = 1 := by
  have z : siteTime (capSite l i) = 0 := by
    fin_cases i <;> simp [capSite,siteTime,timeAxis]
  rw [siteTime_add_time,z,Nat.mod_eq_of_lt (by omega)]

include hl hh in
private theorem cap_invariant (i : Fin 3) (μ : Measure (Configuration g l))
    (W : CrossLink (l := l) h → g.image) (X : PosLink (l := l) h → g.image) :
    placedRead μ (capSite l i + eT l) (gam W X) = placedRead μ (capSite l i + eT l) X := by
  let x := capSite l i + eT l
  have ht : siteTime x = 1 := cap_time hl hh i
  have eq (A Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image) :
      symE x (recon A 1 1) = symE x (recon A Y V) := by
    have e : posPart (h := h) (recon A Y V) = A := funext fun j => recon_posLink j.property
    have a := symE_posPart hl (by omega) (x := x) (by omega) (by omega) (recon A Y V)
    rwa [e] at a
  unfold placedRead
  rw [eq _ (gam 1 1) (W * 1⁻¹),recon_gauge hl (by omega) W 1 X 1]
  simp only [symE,spatialE,temporalE,plaqEnergy_gauge,x]

include hl hh in
theorem strict_slice_three (hb : 0 < β) (u : g.image)
    (small : 75 * sliceMean (wilsonLaw g l β haar) < holonomyEnergy u) :
    0 < sliceF (wilsonLaw g l β haar) 3 := by
  let μ := wilsonLaw g l β haar
  let A (i : Fin 3) := placedRead (h := h) μ (capSite l i + eT l)
  let F (X : PosLink (l := l) h → g.image) := ∑ i, A i X
  have ca (i) : Continuous (A i) := placedRead_continuous _ _
  have cf : Continuous F := continuous_finsetSum _ fun i _ => ca i
  have inv (W X) : F (gam W X) = F X :=
    Finset.sum_congr rfl fun i _ => cap_invariant hl hh i μ W X
  obtain ⟨z,hz⟩ := peak_config_price hl (by omega) u
  have pos (X) (he : feat X = feat z) : 0 < F X := by
    have b := (hz X he).trans_le (cube_pays_boundary _)
    unfold F A placedRead
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    change 75 * sliceMean μ < _ at small
    linarith
  have hp : 0 < reflForm μ F F := strict_reflection hl (by omega) hb haar F cf inv z pos
  have diagonal (i) : reflForm μ (A i) (A i) = sliceF μ 3 := by
    have ht := cap_time hl hh i
    unfold A μ
    rw [reflect_placed (β := β) hl (by omega) haar (x := capSite l i + eT l) (y := capSite l i + eT l) (by omega) (by omega) (by omega) (by omega),
      diagonal_placed haar,ht]
  by_contra! hn
  have h0 : sliceF μ 3 = 0 :=
    le_antisymm hn ((reflForm_self_nonneg hl (by omega) hb.le haar (ca 0)).trans_eq (diagonal 0))
  have zero (i j) : reflForm μ (A i) (A j) = 0 := by
    have a := reflForm_cs hl (by omega) hb.le haar (ca i) (ca j)
    rw [wilson_reflForm_symm hl (by omega) haar (ca j) (ca i)] at a
    change (reflForm μ (A i) (A j) + reflForm μ (A i) (A j))^2 ≤
      4 * reflForm μ (A j) (A j) * reflForm μ (A i) (A i) at a
    rw [diagonal,diagonal,h0] at a
    nlinarith
  have hi (i j) := reflForm_integrable μ (ca i) (ca j)
  have eq : reflForm μ F F = ∑ i, ∑ j, reflForm μ (A i) (A j) := by
    unfold reflForm F
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  simp only [eq,zero,Finset.sum_const_zero,lt_self_iff_false] at hp

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.strict_slice_three
