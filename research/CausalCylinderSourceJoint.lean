import research.CausalCylinderSourceTrace

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o r : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)

open SpaceTime.Source

export Orbit (Matched assembled)

def ScalarData (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) {c : ℝ} (cal : S.Calibrated c) : Prop :=
  ∃ labels : FieldLabels, ∃ J : Words.Labels labels,
    ∃ F : Source.Scalar (traceProbe B Q hg hs cal) J,
    ∃ D : Words.Channels (model g slope (m ∘ r) (hm.comp L.order)) labels,
      let M := fromScalar B Q hg hs cal F
      D.toLabel 4 D.centeredTrace = F.trace ∧ D.Laws M ∧ PhaseEstimates (D.build M) ∧
      Matched (D.build M) (centeredAnswers (scaledAnswers S.answers L.value.val)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, (D.build M).traceTwo t = ((c^2 * S.timeRead t : ℝ) : ℂ)

theorem joint_from_scalar
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ slope : ℝ, ∃ hs : 0 < slope,
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        PaidSheets K.law ∧ ∀ c, ∀ cal : S.Calibrated c, ScalarData B Q hg hs L cal) :
    JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := input g hg
  obtain ⟨m,hm,r,hr,F,row,base,rows,reg,_,pick⟩ := joint_selection hg hs A W
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,⟨L⟩,_⟩ := pick p hp
  obtain ⟨pay,paid,build⟩ := inputs K B Q L
  have control := fun failure => ordered_control hg hs hm S.order (pay failure)
  obtain ⟨c,cal⟩ := sheet_calibration K hg hs paid
  obtain ⟨labels,J,F₀,D,tagged,laws,phase,words,pair⟩ := build c cal
  have recov := word_reconstruction B Q hs (fromScalar B Q hg hs cal F₀) F₀.vacuum D laws
  have trace := calibrated_trace B Q hg hs cal F₀ D tagged pair
  exact ⟨q,hq,Orbit.transport (D.build (fromScalar B Q hg hs cal F₀)),assembled (S := S) hg hs L (S.words.imp_right control) recov phase trace words⟩

#print axioms joint_from_scalar
end
end NativePisotInterface.Singular.Past.Wilson
