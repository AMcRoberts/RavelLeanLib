import Foundations.Substitutions.WilsonTick.RavelCloverNativeSampling

/-! # Common-source assembly of the Wilson construction

The word measures, energy comparisons and sampled continuation are
on the row chosen before testing any of the three remaining obligations.
The integrated selection and failure alternative are unconditional.
The final existence implication lists the open inputs explicitly.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut.SpectralBalance
variable {S : Row g slope m o hm F}
  {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

namespace Coupled
variable (C : Coupled probes A W S row base rows)

/-- The term contributed by the singular boundary of the original law
is part of this identity, including at each reciprocal radius. -/
theorem physical_radius (n : ℕ) :
    S.timeRead (UV.Recut.radius n) =
      (∫ x, History.ratio C.law (2*n+1) x * History.ratio C.law (2*n+1) x
        ∂(C.physical : Measure History.Cube)) + History.boundary C.law (2*n+1) (2*n+1) := by
  simpa only [probes,add_halves] using C.split n n

include C in
theorem diagonal_limit (n : ℕ) :
    Tendsto (fun a : ℕ × ℕ => History.readWord (mixed probes A)
      (m a.2) (o a.1) (2*n) (2*n)) nested (𝓝 ((S.timeRead (UV.Recut.radius n) : ℝ) : ℂ)) := by
  have single := C.built.singles (2*n) (by rw [even])
  have q := C.built.recoverable (2*n) (2*n) single single
  rw [← History.decode_eq,C.gram] at q
  simpa only [probes,add_halves] using q

/-- All earlier observations and placements live on the same row,
even when a cost witness changes with the horizon. -/
def Prefix (i K R : ℕ) (ε : ℝ) (a : ℕ × ℕ) :=
  ∀ k ∈ Finset.range K,
    orderedPair (m a.2) (o a.1) (i+k) R ∧
    dist (History.readWord (mixed probes A) (m a.2) (o a.1) (2*(i+k)) (2*(i+k)))
      (History.decode C.law (2*(i+k)+1) (2*(i+k)+1) : ℂ) < ε ∧
    dist (History.readWord (mixed probes A) (m a.2) (o a.1) (2*(i+k+1)) (2*(i+k+1)))
      (History.decode C.law (2*(i+k+1)+1) (2*(i+k+1)+1) : ℂ) < ε

theorem prefixes {i : ℕ} (fit : UV.Recut.radius i ≤ traceRadius) (K R : ℕ)
    {ε : ℝ} (ep : 0 < ε) : ∀ᶠ a in nested, C.Prefix i K R ε a := by
  have observe (j : ℕ) : ∀ᶠ a in nested,
      dist (History.readWord (mixed probes A) (m a.2) (o a.1) (2*j) (2*j))
        (History.decode C.law (2*j+1) (2*j+1) : ℂ) < ε := by
    have single := C.built.singles (2*j) (by rw [even])
    have q := C.built.recoverable _ _ single single
    rw [← History.decode_eq] at q
    exact q.eventually (Metric.ball_mem_nhds _ ep)
  unfold Prefix
  apply (eventually_all_finset _).mpr
  intro k _
  exact (pair_eventually S.pair.axial
    ((UV.Recut.radius_anti (Nat.le_add_right i k)).trans fit) R).and
      ((observe (i+k)).and (observe (i+k+1)))

def Realization (c : ℝ) :=
  ∃ T : Hierarchy (model g slope m hm), T.Reconstructed ∧ PhaseEstimates T ∧ Samples C T c

theorem realize {c : ℝ} (h : C.Realization c) : S.Realized c := by
  obtain ⟨T,recon,phase,probes⟩ := h
  exact ⟨T,recon,phase,identifies C recon probes⟩

/-- Each failure retains the mathematical witness. A divergence of finite
costs is reported only if no positive calibration is available. -/
def Missing :=
  (¬ S.Wilson ∧ MobileFailure g slope m o ∧ ¬ WordBudget.LocalControl g slope m o) ∨
  (S.Wilson ∧ ¬ (∃ c, S.Calibrated c) ∧ ∀ i, UV.Recut.radius i ≤ traceRadius →
    ∀ B : ℝ, ∃ K : ℕ, ∀ R : ℕ, ∀ ε > (0:ℝ), ∀ᶠ a in nested,
      C.Prefix i K R ε a ∧ B < Passage.cost g slope m o i K a) ∨
  (S.Wilson ∧ (∃ c, S.Calibrated c) ∧ ¬ ∃ c, S.Calibrated c ∧ C.Realization c)

theorem outcome (hg : g.IsSimple) (hs : 0 < slope) :
    (∃ T : Hierarchy (model g slope m hm), T.Properties o) ∨ C.Missing := by
  by_cases all : S.Wilson
  · by_cases ready : ∃ c, S.Calibrated c ∧ C.Realization c
    · obtain ⟨c,h,r⟩ := ready
      exact Or.inl (S.finish hg all h (C.realize r))
    right
    by_cases cal : ∃ c, S.Calibrated c
    · exact Or.inr (Or.inr ⟨all,cal,ready⟩)
    refine Or.inr (Or.inl ⟨all,cal,?_⟩)
    rcases Passage.alternative hg hs S.pair.axial S.pair.spectral with uv|loss
    · exact (cal (S.scale hg hs uv)).elim
    intro i fit B
    obtain ⟨K,b⟩ := loss i fit B
    exact ⟨K,fun R _ ep => (C.prefixes fit K R ep).and b⟩
  have bad := S.words.resolve_left all
  exact Or.inr (Or.inl ⟨all,bad,fun h => tail_exclusion (WordBudget.controls_tails hs h) bad⟩)

structure Inputs : Prop where
  cells : MobileFailure g slope m o → WordBudget.LocalControl g slope m o
  finite : S.Wilson → ∃ i, UV.Recut.radius i ≤ traceRadius ∧ ∃ B, Passage.Bound g slope m o i B
  build : S.Wilson → (∃ c, S.Calibrated c) → ∃ c, S.Calibrated c ∧ C.Realization c

theorem finish (hg : g.IsSimple) (hs : 0 < slope) (h : C.Inputs) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  have ok : S.Wilson :=
    S.words.resolve_right fun bad => tail_exclusion (WordBudget.controls_tails hs (h.cells bad)) bad
  obtain ⟨i,fit,B,finite⟩ := h.finite ok
  obtain ⟨a,law,pos,lo⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit finite
  obtain ⟨c,cal,realized⟩ := h.build ok (S.scale hg hs ⟨a,pos.trans_le lo,law⟩)
  exact S.finish hg ok cal (C.realize realized)

end Coupled

/-- Selection precedes the volume request and uses the caller's tracks
and tables. Neither an external existence proof nor a decay assertion enters. -/
theorem integrated_selection (hg : g.IsSimple) (hs : 0 < slope)
    (A : History.Family g slope) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → History.Law,
      ∃ r : Bands.Rows, WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => History.actual (mixed probes A) (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Coupled probes A W S row base r,
          (∃ T : Hierarchy (model g slope m hm), T.Properties (p ∘ q)) ∨ C.Missing := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,laws,vol⟩ := common_selection hg hs probes A W
  refine ⟨m,hm,F,row,base,r,reg,mesh,laws,fun p hp => ?_⟩
  obtain ⟨q,hq,S,⟨C⟩⟩ := vol p hp
  exact ⟨q,hq,S,C,C.outcome hg hs⟩

theorem joint_of_common_source
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ r : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Coupled probes A W S row base r,
          C.Inputs) : JointExistence := by
  intro g hg
  obtain ⟨slope,hs,A,W,m,hm,F,_,_,_,reg,_,vol⟩ := input g hg
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,h⟩ := vol p hp
  exact ⟨q,hq,C.finish hg hs h⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.integrated_selection
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_of_common_source

