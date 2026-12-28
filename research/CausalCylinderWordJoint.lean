import research.CausalCylinderWordHierarchy
import research.CausalCylinderGroupHistory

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

local notation "R" => SpaceTime.translations (native B Q)

theorem word_reconstruction (hs : 0 < slope) {L : FieldLabels} {J : Words.Labels L}
    (M : Words.Moments (dynamics R) J) (vac : M.v [] = unitWord R)
    {C : WilsonFamily g} (D : Words.Channels C L) (h : D.Laws M) :
    (D.build M).Reconstructed := by
  refine D.reconstruct h ((congrArg norm vac).trans (unit_norm R)) (Frequency.no_negative B Q hs) ?_
  rw [vac]
  exact Connected.unique R

def PaidSheets (ν : History.Law) : Prop :=
  ∃ i, radius i ≤ traceRadius ∧ Summable (fun b => sheetCost i b (Nat.card (sheetType ν i b)))

theorem payment (ν : History.Law) : PaidSheets ν ↔ Funded ν := by
  unfold PaidSheets Funded
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [← joint_sheet_price ν i,Waiting.ReturnPair.price_exact]

#print axioms payment

theorem recurring_payment (hg : g.IsSimple) (hs : 0 < slope)
    {i T L D : ℕ} (fit : radius i ≤ traceRadius)
    (repeats : ∀ a ≥ T, ∃ b ∈ Finset.Icc a (a+L), FitsLayer K.law i b D)
    (separates : ∀ a, ∃ b ≥ a, ¬ SameColumn K.law i b 0 1) :
    PaidSheets K.law :=
  (payment K.law).mpr (recurrent_trace K hg hs fit repeats separates).1

def WordData (L : RatioLimit g slope m o r) (c : ℝ) : Prop :=
  ∃ labels : FieldLabels, ∃ J : Words.Labels labels,
    ∃ M : Words.Moments (dynamics R) J,
    M.v [] = unitWord R ∧
    ∃ D : Words.Channels (model g slope (m ∘ r) (hm.comp L.order)) labels,
      D.Laws M ∧ PhaseEstimates (D.build M) ∧
      Identifies (D.build M) (centeredAnswers (scaledAnswers S.answers L.value.val)) S.spectrum c

theorem joint_from_words
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        PaidSheets K.law ∧ ∀ c, S.Calibrated c → WordData B Q L c) :
    JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := input g hg
  obtain ⟨m,hm,r,hr,F,row,base,rows,reg,_,pick⟩ := joint_selection hg hs A W
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,⟨L⟩,_⟩ := pick p hp
  obtain ⟨pay,⟨i,fit,total⟩,build⟩ := inputs K B Q L
  have control := ordered_control hg hs hm S.order pay
  obtain ⟨c,cal⟩ := scale_from_atg hg hs K fit ((joint_sheet_price K.law i).mpr total)
  obtain ⟨labels,J,M,vac,D,laws,phase,ident⟩ := build c cal
  have recov := word_reconstruction B Q hs M vac D laws
  exact ⟨q,hq,Orbit.transport (D.build M),refined_finish S hg hs L control cal recov phase ident⟩

#print axioms word_reconstruction
#print axioms joint_from_words
end
end NativePisotInterface.Singular.Past.Wilson

