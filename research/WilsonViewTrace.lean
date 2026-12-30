import research.WilsonEquivalence

/-! The consumer takes a coherent sequence of marked Wilson grids.
The temporal continuation is specified by its samples, with uniqueness
on the entire right half-plane. The input contains no proposed trace. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti PointCounts
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
noncomputable section

variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)
    {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A₀ : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A₀ W S row base rows)

def observedPair (h : Thread (down M v g s)) (mesh order : ℕ → ℕ)
    (i j : ℕ) (z : ℕ × ℕ) : ℂ :=
  Fine.reflected g s ((historyEquiv M v g s).symm h)
    (axisTrack g s (probes i)) (axisTrack g s (probes j)) (mesh z.2) (order z.1)

include K in
theorem observedPair_value (hg : g.IsSimple) (hs : 0 < s)
    (h : Thread (down M v g s)) (i j : ℕ) :
    Tendsto (observedPair M v h m o i j) CloverSplit.nested
      (𝓝 (History.decode K.law (2*i+1) (2*j+1) : ℂ)) := by
  have all := (wordGram_orders g s hg hs ((historyEquiv M v g s).symm h)
    K (r := id) strictMono_id).2.2.1 (2*i) (2*j) (live_slot K i) (live_slot K j)
  simp only [sourceWords,Assembly.even,id_eq] at all
  exact all

/-- Only data that can be read from the sheet history enter this predicate. -/
def ReadsAxis (h : Thread (down M v g s)) (mesh order : ℕ → ℕ)
    (U : rightHalf → ℂ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G rightHalf ∧
    (∀ z : rightHalf, G z.val = U z) ∧
    ∀ i, Tendsto (observedPair M v h mesh order i 0) CloverSplit.nested
      (𝓝 (G (Assembly.point i)))

theorem reads_unique (h : Thread (down M v g s))
    {U V : rightHalf → ℂ} (a : ReadsAxis M v h m o U) (b : ReadsAxis M v h m o V) :
    U = V := by
  obtain ⟨G,dG,rG,pG⟩ := a
  obtain ⟨J,dJ,rJ,pJ⟩ := b
  have eq := Assembly.uniqueness dG dJ (fun i => tendsto_nhds_unique (pG i) (pJ i))
  exact funext fun z => (rG z).symm.trans ((eq z.property).trans (rJ z))

def realPoint (t : ℝ) (ht : 0 < t) : rightHalf :=
  ⟨(t:ℂ), by simpa only [rightHalf,Set.mem_ofPred_eq,Complex.ofReal_re] using ht⟩

def axis (S : Row g s m o hm F) (z : rightHalf) : ℂ :=
  timeTube S.spectrum (ray z.val)

theorem axis_real (S : Row g s m o hm F) (t : ℝ) (ht : 0 < t) :
    axis S (realPoint t ht) = (S.timeRead t : ℂ) := by
  have e : ray t = ![((-(t/2):ℝ):ℂ)*Complex.I,((t/2:ℝ):ℂ)*Complex.I] := by
    unfold ray
    push_cast
    rfl
  change timeTube S.spectrum (ray t) = _
  rw [e,timeTube_root,sub_neg_eq_add,add_halves,S.pair.spectral.2.2.2.2.1 t ht]

include K in
theorem axis_reads (hg : g.IsSimple) (hs : 0 < s) (h : Thread (down M v g s)) :
    ReadsAxis M v h m o (axis S) := by
  obtain ⟨_,_,_,_,_,_,reg,_⟩ := S.pair.spectral
  refine ⟨fun z => timeTube S.spectrum (ray z),reg.comp ray_diff ray_inside,fun _ => rfl,?_⟩
  intro i
  change Tendsto _ _ (𝓝 (axis S (realPoint (sampleTime i) (sampleTime_pos i))))
  rw [axis_real,show S.timeRead (sampleTime i) = History.decode K.law (2*i+1) 1
    from (K.gram i 0).symm]
  exact observedPair_value M v K hg hs h i 0

include K in
theorem recover_axis (hg : g.IsSimple) (hs : 0 < s) (h : Thread (down M v g s)) :
    (∃! U, ReadsAxis M v h m o U) ∧
    ∀ U, ReadsAxis M v h m o U →
      ContinuousOn (fun t => if ht : 0 < t then U (realPoint t ht) else 0) (Set.Ioi 0) ∧
      (∀ t, ∀ ht : 0 < t, U (realPoint t ht) = (S.timeRead t : ℂ)) ∧
      ∀ i, zoomWeight (UV.Recut.radius i) *
        (U (realPoint _ (UV.Recut.radius_positive i))).re = diagonal K.law i := by
  have real := axis_reads M v K hg hs h
  refine ⟨⟨axis S,real,fun _ ok => reads_unique M v h ok real⟩,?_⟩
  intro U hu
  rw [reads_unique M v h hu real]
  refine ⟨?_,axis_real S,fun i => ?_⟩
  · apply ContinuousOn.congr (f := fun t => (S.timeRead t : ℂ))
    · exact Complex.continuous_ofReal.comp_continuousOn (time_continuous S)
    intro t ht
    simp only [dif_pos (show 0 < t from ht),axis_real]
  rw [axis_real,Complex.ofReal_re,exact_diagonal K]

/-- The same Wilson family, chosen before the volume schedule, realizes
every encoded grid and its unique continuous time-axis reading. -/
theorem wilson_view_trace (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (A₀ : History.Family g s) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
    ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
      WilsonRegularity (Orbit.meshModel g s m hm) ∧ Mesh g s m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ S : Row g s m (p ∘ q) hm F,
      ∃ K : Record (allWords (grid g s) A₀) W S row base rows,
      ∃ B : Action (grid g s) A₀ K, Nonempty (Translation B) ∧
        CompleteSurvival.{0,0} (down M v g s) ∧
        ∃! h : Thread (down M v g s),
          Fine.FullReadings g s ((historyEquiv M v g s).symm h) ∧
          (∃! U, ReadsAxis M v h m (p ∘ q) U) ∧
          ∀ U, ReadsAxis M v h m (p ∘ q) U →
            (∀ t, ∀ ht : 0 < t, U (realPoint t ht) = (S.timeRead t : ℂ)) ∧
            ∀ i, zoomWeight (UV.Recut.radius i) *
              (U (realPoint _ (UV.Recut.radius_positive i))).re = diagonal K.law i := by
  obtain ⟨m,hm,F,row,base,rows,reg,mesh,pick⟩ := Orbit.selection_two hg hs A₀ W
  refine ⟨m,hm,F,row,base,rows,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,_⟩ := pick p hp
  obtain ⟨_,full,⟨h,⟨exactRows,_⟩,_⟩⟩ := wilson_equivalence M v g s hs
  obtain ⟨existsU,read⟩ := recover_axis M v K hg hs h
  refine ⟨q,hq,S,K,B,Q,full,h,⟨exactRows,existsU,fun U hu => (read U hu).2⟩,?_⟩
  intro b hb
  apply (historyEquiv M v g s).symm.injective
  obtain ⟨d,_,unique⟩ := Fine.fullReadings g s hs
  exact (unique _ hb.1).trans (unique _ exactRows).symm

/-- Both directions at every arity, for the challenge's own convergence
predicate. Neither mesh nor volume order is selected afresh. -/
theorem wilson_orders_iff (hs : 0 < s) (h : Thread (down M v g s))
    (mesh : ℕ → ℕ) (mono : StrictMono mesh) (order : ℕ → ℕ)
    (G : {n : ℕ} → (Fin n → Bands.Token) → Points n → ℂ) :
    (Orbit.meshModel g s mesh mono).Converges order (fun a => G a) ↔
    ∀ n, ∀ a : Fin n → Bands.Token, ∀ t : WilsonFamily.SeparatedTest n,
      Fine.Orders g s ((historyEquiv M v g s).symm h) mesh order (Orbit.center ∘ a) t
        (∫ x, t x * G a x) := by
  have eq (n : ℕ) (a : Fin n → Bands.Token) (t : WilsonFamily.SeparatedTest n)
      (p : ℕ) (extra : ℕ → ℕ) :
      (fun j => Fine.tableSmear g s ((historyEquiv M v g s).symm h) (mesh j) p
        (Orbit.center ∘ a) t (extra j)) =
      (fun j => (Orbit.meshModel g s mesh mono).smear j p a t) := by
    funext j
    rw [Fine.table_value g s hs,Fine.readSmear g s hs]
    rfl
  constructor
  · intro ok n a t
    obtain ⟨fit,rows,inner,outer⟩ := ok n a t
    refine ⟨fit,rows,fun p hp extra => ?_,outer⟩
    rw [eq n a t p extra]
    exact inner p hp
  intro ok n a t
  obtain ⟨fit,rows,inner,outer⟩ := ok n a t
  refine ⟨fit,rows,fun p hp => ?_,outer⟩
  have selected := inner p hp (fun _ => 0)
  rw [eq n a t p (fun _ => 0)] at selected
  exact selected

/-- A scalar tested on the original mesh is read from the sheet history
by a single formula at every positive time. -/
def timeReadOf (U : rightHalf → ℂ) (r : ℝ) : ℝ :=
  if hr : 0 < r then (U (realPoint r hr)).re else 0

include K in
theorem calibration_iff (hg : g.IsSimple) (hs : 0 < s) (h : Thread (down M v g s))
    {U : rightHalf → ℂ} (reads : ReadsAxis M v h m o U) (c : ℝ) :
    S.Calibrated c ↔
      0 < c ∧ UVRead (fun r => c^2 * timeReadOf U r) (CloverNative.target g) := by
  have eq := ((recover_axis M v K hg hs h).2 U reads).2.1
  have near : (fun r => zoomWeight r * (c^2 * S.timeRead r)) =ᶠ[𝓝[>] 0]
      (fun r => zoomWeight r * (c^2 * timeReadOf U r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [timeReadOf,dif_pos (show 0 < r from hr),eq,Complex.ofReal_re]
  exact and_congr_right fun _ => tendsto_congr' near

#print axioms observedPair_value
#print axioms reads_unique
#print axioms recover_axis
#print axioms wilson_view_trace
#print axioms wilson_orders_iff
#print axioms calibration_iff
end
end Foundations.Logic.Survival.ExactWilson.Modular
