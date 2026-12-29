import research.CausalCylinderMatrixJoint
import research.CausalCylinderSharedRows
import research.CausalCylinderRankOrbit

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

local notation "R" => SpaceTime.translations (native B Q)
open LocalHull

open LocalHull.Tangent

variable (hg : g.IsSimple) (hs : 0 < slope)

include B Q hs hg in
theorem retained (paid : PaidSheets K.law)
    (collapse : Fades g slope m o) :
    ∃ c : ℝ, S.Calibrated c ∧
      Tendsto (reading g slope m o) atTop (𝓝 (target g / c^2)) ∧
      Tendsto (census (visible B Q hg hs)) atTop (𝓝 (target g / c^2 / 40320)) ∧
      ∀ V : Ultrafilter ℝ, (V : Filter ℝ) ≤ 𝓝[>] 0 →
        CloverNative.UV.Physical (Source.observed B Q hg hs) V (Tangent.profile (target g / c^2)) ∧
        CloverNative.UV.Physical (Source.omitted B Q hg hs) V 0 := by
  obtain ⟨c,cal⟩ := sheet_calibration K hg hs paid
  have lim := matrix_calibration B Q hg hs cal ((collapse_iff B Q hs hg).mpr collapse)
  refine ⟨c,cal,lim,(spectral_calibration B Q hg hs cal.1).mp lim,?_⟩
  rw [exact_value B Q hs] at lim
  have vis := (direct B Q hs hg).mp lim
  have gone := (fades_iff B Q hs hg).mp collapse
  intro V fine
  obtain ⟨μ,ν,obs,miss,_⟩ := shared B Q hg hs fine
  have same : μ = Tangent.profile (target g / c^2) :=
    (Tangent.limit_iff (div_pos (Wick.amplitude_positive hg) (pow_pos cal.1 2)) obs).mpr
      (fun t tp => tendsto_nhds_unique (obs.2.2.2.2 t tp) ((uv_dilate vis tp).mono_left fine))
  have nil : ν = 0 := by
    by_contra ne
    have pos := (UV.limit_nonzero (show UV.LimitMeasure _ ν from ⟨V,fine,miss⟩)).mp ne
    have z := tendsto_nhds_unique (miss.2.2.2.2 1 one_pos) ((uv_dilate gone one_pos).mono_left fine)
    rw [zero_div] at z
    exact pos.ne' z
  exact ⟨same ▸ obs,nil ▸ miss⟩

theorem joint_from_levels : JointExistence := by
  intro g simple
  let s := target g
  have positive : 0 < s := Wick.amplitude_positive simple
  let tracks : History.Family g s := fun n =>
    ⟨n,fun j => probes j.val,fun _ _ _ => 0⟩
  let tables : Recut.Tables := fun N p i j k =>
    (Repoint.cross (tracks (i+j)) (tracks (i+k)) N p).re
  obtain ⟨m,hm,r,hr,F,row,base,rows,reg,mesh,pick⟩ :=
    joint_selection simple positive tracks tables
  refine ⟨_,reg,?_⟩
  intro p hp
  obtain ⟨q,hq,S,K,B,Q,⟨L⟩,fourth,placed⟩ := pick p hp
  refine ⟨q,hq,?_⟩
  obtain ⟨i,fit⟩ := (radius_small.eventually (gt_mem_nhds radius_pos)).exists
  have paid : PaidSheets K.law := by
    rcases group_alternatives K simple positive fit.le with
      ⟨⟨first,single⟩,vanish,uncalibrated⟩ | accepted | ⟨runs,unpaid⟩
    · exfalso
      have trapped := (singleton_iff.mp (single first le_rfl))
      apply trapped
      refine (Waiting.ATG.clears K.law i).mp ?_ first
      refine Waiting.ATG.exit_of_signal K positive ?_ fit.le
    · exact (funded_iff_paid K).mp accepted.1
    · exfalso
      apply unpaid
      rw [← joint_sheet_price,Waiting.ReturnPair.price_exact,Waiting.RankOrbit.pairs_iff]
      obtain ⟨near,account⟩ := Waiting.RankOrbit.near_sum K.law i fit.le
      have split : (fun n => ((Waiting.RankOrbit.active K.law i n).card : ℝ)^2 *
          Waiting.RankOrbit.area K.law i n) =
          (fun n => Waiting.RankOrbit.nearCost K.law i n + Waiting.RankOrbit.crossCost K.law i n) :=
        funext fun _ => (sub_add_cancel _ _).symm
      rw [split]
      apply near.add
  obtain ⟨c,cal⟩ := sheet_calibration K simple positive paid
  have fade : Fades g s m (p ∘ q) := by
    apply (fades_iff B Q positive simple).mpr
    rcases all_or_none B Q positive with agree | jumps
    · rw [no_loss B Q positive simple (agree 0)]
      exact Source.constant_limit 0
    rw [← size_limit B Q positive simple]
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le (size_nonneg B Q j),?_⟩
    intro b hb
  have uv := (preserves B Q positive simple cal).mp fade
  have control : S.Wilson ∨ CoreControl g s m (p ∘ q) := by
    by_cases ready : S.Wilson
    · exact Or.inl ready
    have failure := S.words.resolve_left ready
    right
    apply ordered_control simple positive hm S.order
    intro k v t active persistent dense tensor order
    have point := active_point simple positive hm S.order active
    have joint := active_joint simple positive hm S.order active
    by_cases tight : Bands.Wordwise.Tight g s m (p ∘ q) v t
    · exact tight_bands tight
    constructor
  have data : ReadingsAt B Q simple positive L cal.1 := by
    unfold ReadingsAt
  obtain ⟨labels,J,X,D,tagged,laws,phase,words,b,link⟩ := data
  let M := pairMoments B Q simple positive cal.1 X
  have live := trace_label_ne B Q simple positive cal.1 uv X
  have recov := word_reconstruction B Q positive M X.vacuum D ⟨laws,X.trace,live⟩
  have sel := LocalHull.select (S := S) (D.build M) recov words link
  have center : Wick.Centered (D.build M) := centered_trace X _ D tagged
  have trace := trace_from_pairs B Q positive simple (D.build M) c b sel recov center uv
  exact ⟨Orbit.transport (D.build M),assembled S simple positive L control recov phase trace words⟩

#print axioms retained
end
end NativePisotInterface.Singular.Past.Wilson
