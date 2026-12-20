import Foundations.Substitutions.WilsonTick.RavelTraceQuadrature
import Foundations.Substitutions.WilsonTick.RavelTraceSignal

/-! # The two finite Hankel forms of the Wilson slice -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

private theorem form_of_pair {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {m d : ℕ} {a : ℕ → ℝ} (F H : Fin m → X → ℝ)
    (cf : ∀ i, Continuous (F i)) (ch : ∀ i, Continuous (H i))
    (eq : ∀ i j, (∫ U, F i U * H j U ∂μ) = a (i.val+j.val+d))
    (pos : ∀ x : Fin m → ℝ, 0 ≤ ∫ U, (∑ i, x i * F i U) * (∑ j, x j * H j U) ∂μ) :
    cutForm a d m := by
  intro x
  apply (pos x).trans_eq
  have hi (i j) : Integrable (fun U => x i * F i U * (x j * H j U)) μ :=
    (((cf i).const_mul _).mul ((ch j).const_mul _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eq,← integral_mul_const,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U => by ring)

variable {g : GaugeGroup} {l : ℕ+} {h m : ℕ} {β : ℝ} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
theorem wilson_link_form (fit : m+2 ≤ h) :
    cutForm (sliceF (wilsonLaw g l β haar)) 3 m := by
  let μ := wilsonLaw g l β haar
  let R (i : Fin m) := sliceObs (h := h) μ (i.val+1)
  have hc (i) : Continuous (R i) := sliceObs_continuous _ _
  refine form_of_pair μ (fun i U => R i (posPart U)) (fun i U => R i (mirPart U))
    (fun i => (hc i).comp posPart_continuous) (fun i => (hc i).comp mirPart_continuous) ?_ ?_
  · intro i j
    have e := reflForm_slices hl hh (β := β) haar (t := i.val+1) (s := j.val+1)
      (by omega) (by omega) (by omega) (by omega)
    rw [show i.val+1+(j.val+1)+1 = i.val+j.val+3 by omega] at e
    exact e
  · intro x
    exact reflForm_self_nonneg hl hh hb haar (φ := fun X => ∑ i, x i * R i X)
      (continuous_finsetSum _ fun i _ => (hc i).const_mul _)

include hl hh hb in
theorem wilson_site_form (fit : m+1 ≤ h) :
    cutForm (sliceF (wilsonLaw g l β haar)) 2 m := by
  let μ := wilsonLaw g l β haar
  let R (i : Fin m) (U : Configuration g l) := symE (tsite l (i.val+1)) U - sliceMean μ
  have hc (i) : Continuous (R i) := (symE_continuous _).sub continuous_const
  have t (i : Fin m) : siteTime (tsite l (i.val+1)) = i.val+1 := siteTime_tsite (by omega)
  refine form_of_pair μ R (fun j U => R j (reflConf U)) hc
    (fun j => (hc j).comp reflConf_continuous) ?_ ?_
  · intro i j
    have z := t j
    have eq : reflS (tsite l (j.val+1)) = Pi.single timeAxis (-((j.val+1:ℕ) : ZMod l.val)) := by
      funext k
      by_cases e : k = timeAxis <;> simp [tsite,reflS,e]
    have r (U : Configuration g l) := (sym_site hl hh (x := tsite l (j.val+1))
      (by omega) (by omega) U).2
    simp only [R,r,eq]
    change sliceTwo μ (Pi.single timeAxis ((i.val+1:ℕ) : ZMod l.val))
      (Pi.single timeAxis (-((j.val+1:ℕ):ZMod l.val))) = _
    rw [sliceTwo_time,show -((j.val+1:ℕ):ZMod l.val)-((i.val+1:ℕ):ZMod l.val) =
      -((i.val+j.val+2:ℕ) : ZMod l.val) by push_cast; ring,sliceCorr_neg]
    rfl
  · intro x
    let A (U : Configuration g l) := ∑ i, x i * R i U
    have ca : Continuous A := continuous_finsetSum _ fun i _ => (hc i).const_mul _
    have la : PZLocal h (fun U => (A U : ℂ)) := by
      intro U V same
      apply congrArg Complex.ofReal
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht := t i
      unfold R
      rw [(sym_site hl hh (x := tsite l (i.val+1)) (by omega) (by omega) U).1 V same]
    have pos := wilson_site_rp_conf hl (by omega) hb haar (Complex.continuous_ofReal.comp ca) la
    simp only [Function.comp_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
      integral_complex_ofReal,Complex.ofReal_re] at pos
    exact pos

include hl hh hb in
theorem wilson_quadrature (hh3 : 3 ≤ h) :
    let C := sliceF (wilsonLaw g l β haar)
    ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, k+6 ≤ l.val → C (k+3) = ∑ i, w i * r i^(k+1) := by
  obtain ⟨d,r,w,hr,hw,hq⟩ := cut_quadrature (m := h-2) (by omega)
    (wilson_site_form haar hl hh hb (by omega)) (wilson_link_form haar hl hh hb (by omega))
  exact ⟨d,r,w,hr,hw,fun k hk => hq k (by omega)⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_quadrature
