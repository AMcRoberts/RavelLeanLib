import research.CausalCylinderMixtureRead

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o r : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)

open SpaceTime.Source

local notation "R" => SpaceTime.translations (native B Q)
open LocalHull

def pairMoments (hg : g.IsSimple) (hs : 0 < slope) {c : ℝ} (pos : 0 < c)
    {labels : FieldLabels} {J : Words.Labels labels}
    (X : Source.Scalar (calibrated (probeData B Q hg hs) c pos) J) :
    Words.Moments (dynamics R) J :=
  X.data (calibrated_cont _ c pos (continuous_letter B Q hg hs))

private theorem empty_single {H : HilbertSpace} {T : TranslationAction H} {P : Probe T}
    {labels : FieldLabels} {J : Words.Labels labels} (X : Source.Scalar P J)
    (zero : X.trace = 0) (f : TestFunction) : P.single f = 0 := by
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [← X.single, X.pair, X.atSlot, zero, map_zero]
  rfl

private theorem scalar_zero {H : HilbertSpace} {T : TranslationAction H} {P : Probe T}
    {labels : FieldLabels} {J : Words.Labels labels} (X : Source.Scalar P J)
    (zero : X.trace = 0) (v : H.carrier) (off : ⟪v,P.vacuum⟫_ℂ = 0) : v = 0 := by
  apply P.total v off
  intro f
  rw [empty_single X zero,inner_zero_right]

private theorem empty_law {H : HilbertSpace} (T : TranslationAction H) (v : H.carrier)
    (zero : v = 0) : Frequency.law T v = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [Frequency.total,zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]

private theorem off_vacuum {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier) :
    ⟪SpaceTime.insert T x 0,unitWord T⟫_ℂ = 0 := by
  change ⟪(0:ℂ),(1:ℂ)⟫_ℂ + ⟪fluctuation T x,(0:↥(constants T)ᗮ)⟫_ℂ = 0
  rw [inner_zero_left,inner_zero_right,add_zero]

/-- A zero trace label would annihilate the entire one-letter family.
Totality then kills the native excitation, contradicting the measured
short-distance coefficient on this same record. -/
theorem trace_label_ne (hg : g.IsSimple) (hs : 0 < slope) {c : ℝ} (pos : 0 < c)
    (uv : UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g))
    {labels : FieldLabels} {J : Words.Labels labels}
    (X : Source.Scalar (calibrated (probeData B Q hg hs) c pos) J) :
    X.trace ≠ 0 := by
  intro zero
  let v := Source.vector B Q hg hs
  have null : v = 0 := scalar_zero X zero v (off_vacuum R _)
  have empty := empty_law (dynamics R) v null
  have no (t : ℝ) : Source.observed B Q hg hs t = 0 := by
    unfold Source.observed Source.marginal
    rw [empty]
    simp [restore,energyRead]
  simp only [no,mul_zero] at uv
  exact (Wick.amplitude_positive hg).ne (tendsto_nhds_unique (Source.constant_limit 0) uv)

#print axioms trace_label_ne

def ReadingsAt (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) {c : ℝ} (pos : 0 < c) : Prop :=
  ∃ labels : FieldLabels, ∃ J : Words.Labels labels,
    ∃ X : Source.Scalar (calibrated (probeData B Q hg hs) c pos) J,
    ∃ D : Words.Channels (model g slope (m ∘ r) (hm.comp L.order)) labels,
      let M := pairMoments B Q hg hs pos X
      D.toLabel 4 D.centeredTrace = X.trace ∧ D.Compatibility M ∧ PhaseEstimates (D.build M) ∧
      Matched (D.build M) (centeredAnswers (scaledAnswers S.answers L.value.val)) ∧
      ∃ b, PhaseLink (D.build M) c b

theorem joint_from_pairs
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
        (∃ a : ℝ, 0 < a ∧ Tendsto (LocalHull.price S) atTop (𝓝 a)) ∧
        ∀ c, ∀ pos : 0 < c, UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) →
          ReadingsAt B Q hg hs L pos) :
    JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := input g hg
  obtain ⟨m,hm,r,hr,F,row,base,rows,reg,_,pick⟩ := joint_selection hg hs A W
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,⟨L⟩,_⟩ := pick p hp
  obtain ⟨pay,⟨a,ap,lim⟩,build⟩ := inputs K B Q L
  have control := fun failure => ordered_control hg hs hm S.order (pay failure)
  obtain ⟨c,pos,uv⟩ := direct_limit B Q hs hg lim ap
  obtain ⟨labels,J,X,D,tagged,laws,phase,words,b,link⟩ := build c pos uv
  let M := pairMoments B Q hg hs pos X
  have live := trace_label_ne B Q hg hs pos uv X
  have recov := word_reconstruction B Q hs M X.vacuum D ⟨laws,X.trace,live⟩
  have sel := LocalHull.select (S := S) (D.build M) recov words link
  have center : Wick.Centered (D.build M) := centered_trace X _ D tagged
  have trace := trace_from_pairs B Q hs hg (D.build M) c b sel recov center uv
  exact ⟨q,hq,Orbit.transport (D.build M),assembled (S := S) hg hs L (S.words.imp_right control) recov phase trace words⟩

#print axioms joint_from_pairs
end
end NativePisotInterface.Singular.Past.Wilson
