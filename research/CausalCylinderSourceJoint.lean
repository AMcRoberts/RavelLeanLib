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

def Matched {N : ℕ → ℕ} {mono : StrictMono N} (T : Hierarchy (model g slope N mono))
    (D : Answers) :=
  ∀ n (v : Fin n → Bands.Token), ∀ᵐ x : Points n, x ∈ WilsonFamily.separated n →
    (∫ i, T.correlation (some i) (T.project ∘ v) x ∂T.phaseMeasure) = Bands.Wordwise.extend D v x

theorem assembled (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) (control : MobileFailure g slope m o → CoreControl g slope m o)
    {T : Hierarchy (model g slope (m ∘ r) (hm.comp L.order))}
    (recon : T.Reconstructed) (phase : PhaseEstimates T)
    (trace : T.TraceTest)
    (matchWords : Matched T (centeredAnswers (scaledAnswers S.answers L.value.val))) :
    (Orbit.transport T).Properties o := by
  refine ⟨?_,transport_reconstruction recon,
    transport_ope (CloverNative.Assembly.expansion T recon phase),transport_nonfree trace⟩
  intro n v t
  have orders : (meshModel g slope (m ∘ r) (hm.comp L.order)).Converges o
      (fun a => Bands.Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) a) := by
    by_cases ready : S.Wilson
    · exact selected_convergence S hg hs L ready
    have failure := S.words.resolve_left ready
    exact fun _ a test => (channel_read S hg hs L (control failure) a test).2
  obtain ⟨fit,row,mesh,vol⟩ := orders n v t
  refine ⟨fit,row,mesh,?_⟩
  have eq : (∫ x, t x * T.correlation none (T.project ∘ v) x) =
      ∫ x, t x * Bands.Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) v x := by
    apply integral_congr_ae
    filter_upwards [matchWords n v] with x h
    by_cases z : t x = 0
    · simp only [z,zero_mul]
    have sep := t.tsupport_subset (subset_tsupport _ z)
    rw [← recon.mixture (T.project ∘ v) x sep,h sep]
  rw [← eq] at vol
  exact vol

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
  obtain ⟨pay,⟨i,fit,total⟩,build⟩ := inputs K B Q L
  have control := fun failure => ordered_control hg hs hm S.order (pay failure)
  obtain ⟨c,cal⟩ := scale_from_atg hg hs K fit ((joint_sheet_price K.law i).mpr total)
  obtain ⟨labels,J,F₀,D,tagged,laws,phase,words,pair⟩ := build c cal
  have recov := word_reconstruction B Q hs (fromScalar B Q hg hs cal F₀) F₀.vacuum D laws
  have trace := calibrated_trace B Q hg hs cal F₀ D tagged pair
  exact ⟨q,hq,Orbit.transport (D.build (fromScalar B Q hg hs cal F₀)),assembled (S := S) hg hs L control recov phase trace words⟩

#print axioms joint_from_scalar
end
end NativePisotInterface.Singular.Past.Wilson
