import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpatialLift
import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGPayment

/-! # Common refinement, signed cancellation, ATG capacity and realization

The source selection retains the prescribed words and their translated
copies. No spectral assertion about the ambient configuration measure
is inferred from the translation action on the word span.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open Repoint
open UV.Recut (radius)

variable {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ} {A : History.Family g slope}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

theorem preserved (D : Charts g slope Γ) (A : History.Family g slope)
    (N p i j : ℕ) :
    History.readWord (mixed probes (mixed integers (allWords D A))) N p
      (Repoint.slot (root D (2*i+1))) (Repoint.slot (root D (2*j+1))) =
    History.readWord A N p i j := by
  rw [Repoint.slot,Repoint.slot,occurrence]
  unfold allWords History.readWord
  rw [original_at,original_at,odd,odd]

structure Action (D : Charts g slope Γ) (A : History.Family g slope)
    (C : Record (allWords D A) W S row base rows) where
  E : Sector C
  V : Γ → (hull C.law ≃ₗᵢ[ℂ] hull C.law)
  move : ∀ a i, V a (gen C.law i) = gen C.law (rebase D a i)
  identity : ∀ x, V 0 x = x
  composition : ∀ a b x, V b (V a x) = V (a+b) x
  correlation : ∀ a s t, ∀ sp : 0 < s, ∀ tp : 0 < t,
    ⟪V a (embed_time D A C E (traceState E.cut sp)),
      V a (embed_time D A C E (traceState E.cut tp))⟫_ℂ = (S.timeRead (s+t) : ℂ)
  evolve_at : ∀ a s t, ∀ sp : 0 < s, ∀ tp : 0 ≤ t,
    V a (embed_time D A C E (evolve E.hn tp (traceState E.cut sp))) =
      V a (embed_time D A C E (traceState E.cut (add_pos_of_nonneg_of_pos tp sp)))

def BadWord (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : Letters (n+1), ∃ t : WilsonFamily.SeparatedTest (n+1),
    Pinned g slope m o v t ∧ Candidate (promote ∘ v) t ∧
    (∀ h : n+1 = 2, Contact (h ▸ v) (h ▸ t)) ∧
    Visible g slope m o v t ∧ OrbitLoss g slope m o v t ∧
    (¬ WordBudget.ScalarTails g slope m o v t ∨ ¬ WordBudget.GroupedBands g slope m o v t)

theorem word_obstruction (hg : g.IsSimple) (hs : 0 < slope) (h : ¬ S.Wilson) :
    BadWord g slope m o := by
  obtain ⟨n,np,v,t,bad,vis,loss,can,_⟩ :=
    (word_alternative hg hs hm S.order S.recover).resolve_left h
  have pin := pin_loss hg hs hm S.order ((lose_iff hm (Nat.succ_pos n)).mpr vis)
  refine ⟨n,np,v,t,pin,can,?_,vis,loss,?_⟩
  · intro e
    have eq : n = 1 := by omega
    subst n
    exact contact_needed hg hs hm S.order vis
  exact not_and_or.mp (fun p => bad (WordBudget.quiet_from_bands hm S.order p.1 p.2))

/-- Read the original selected spectrum directly from the ATG level prices. -/
theorem scale_from_atg (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) {i : ℕ}
    (fit : radius i ≤ traceRadius)
    (pay : BddAbove (range (Waiting.ATG.price C.law i))) : ∃ c, S.Calibrated c := by
  have cuts := (Waiting.ATG.budget_iff_exits C hs fit).mp pay
  exact ((Waiting.ATG.payment C hs fit hg).mp cuts).2.2.2.2

def Persistent (ν : History.Law) :=
  ∀ i, radius i ≤ traceRadius → ∀ K : ℕ, 0 < K → ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∀ b : ℝ, 0 ≤ b → ∃ j, b < Waiting.count ν i (j*K) ∧
      q*Waiting.count ν i (j*K) < Waiting.inherited ν i (j*K) K

def Stalled (C : Record (allWords D A) W S row base rows) :=
  (¬ S.Wilson ∧ BadWord g slope m o) ∨
  (S.Wilson ∧ ¬ (∃ c, S.Calibrated c) ∧ ¬ Funded C.law ∧ Persistent C.law) ∨
  (S.Wilson ∧ (∃ c, S.Calibrated c) ∧ ¬ ∃ c, S.Calibrated c ∧ C.Realization c)

theorem closed_or_stalled (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) :
    (∃ T : Hierarchy (model g slope m hm), T.Properties o) ∨ Stalled C := by
  by_cases words : S.Wilson
  · by_cases cal : ∃ c, S.Calibrated c
    · by_cases done : ∃ c, S.Calibrated c ∧ C.Realization c
      · obtain ⟨c,h,r⟩ := done
        exact Or.inl (S.finish hg words h (C.realize r))
      exact Or.inr (Or.inr (Or.inr ⟨words,cal,done⟩))
    have bad : ¬ Funded C.law := by
      intro h
      obtain ⟨i,fit,pay⟩ := (Waiting.ATG.funded_iff C hs).mp h
      exact cal (scale_from_atg hg hs C fit pay)
    exact Or.inr (Or.inr (Or.inl ⟨words,cal,bad,fun _ fit _ kp _ qn qs _ bp =>
      Waiting.obstruction bad fit kp qn qs bp⟩))
  exact Or.inr (Or.inl ⟨words,word_obstruction hg hs words⟩)

theorem simultaneous_selection (hg : g.IsSimple) (hs : 0 < slope)
    (D : Charts g slope Γ) (A : History.Family g slope) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → History.Law,
      ∃ r : Bands.Rows, WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => History.actual (mixed probes (mixed integers (allWords D A)))
        (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Record (allWords D A) W S row base r,
          Nonempty (Action D A C) ∧
          ((∃ T : Hierarchy (model g slope m hm), T.Properties (p ∘ q)) ∨ Stalled C) := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,init,vol⟩ := full_selection hg hs (allWords D A) W
  refine ⟨m,hm,F,row,base,r,reg,mesh,init,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,_⟩ := vol p hp
  obtain ⟨E,V,move,z,add,gram,step⟩ := joint_action D A C hg hs
  exact ⟨q,hq,S,C,⟨E,V,move,z,add,gram,step⟩,closed_or_stalled hg hs C⟩

/-- The same native law supplies both the capacity matrices and the action.
The remaining word and reconstruction obligations stay on this record. -/
structure ATGInputs (C : Record (allWords D A) W S row base rows) : Prop where
  cells : MobileFailure g slope m o → WordBudget.BandControl g slope m o
  capacity : S.Wilson → ∃ i, radius i ≤ traceRadius ∧
    BddAbove (range (Waiting.ATG.price C.law i))
  realize : Action D A C → S.Wilson → (∃ c, S.Calibrated c) →
    ∃ c, S.Calibrated c ∧ C.Realization c

theorem ATGInputs.of_regular_depth
    {C : Record (allWords D A) W S row base rows} (hs : 0 < slope)
    (cells : MobileFailure g slope m o → WordBudget.BandControl g slope m o)
    (regular : S.Wilson → ∃ i, radius i ≤ traceRadius ∧ ∃ r : ℕ, ∀ d,
      ((Waiting.ATG.geometry C.law i d).capacity (r+1)).det ≠ 0)
    (realize : Action D A C → S.Wilson → (∃ c, S.Calibrated c) →
      ∃ c, S.Calibrated c ∧ C.Realization c) : ATGInputs C := by
  refine ⟨cells,fun words => ?_,realize⟩
  obtain ⟨i,fit,r,h⟩ := regular words
  refine ⟨i,fit,?_⟩
  rw [Waiting.ATG.price_eq C hs fit]
  refine ⟨radius i * ((r:ℝ)+1),?_⟩
  rintro _ ⟨K,rfl⟩
  exact Waiting.ATG.regular_depth C.law i h K

/-- The UV target fixes the positive scale of a selected row uniquely. -/
theorem calibrated_unique (hg : g.IsSimple) {c d : ℝ}
    (hc : S.Calibrated c) (hd : S.Calibrated d) : c = d := by
  have left := hc.2
  have right := hd.2
  unfold UVRead at left right
  have eq : d^2 * target g = c^2 * target g := by
    apply tendsto_nhds_unique (left.const_mul (d^2))
    apply (right.const_mul (c^2)).congr
    intro t
    rw [mul_left_comm (c^2) (zoomWeight t),mul_left_comm (d^2) (zoomWeight t),
      mul_left_comm (c^2) (d^2)]
  have nz : 0 < target g := Wick.amplitude_positive hg
  have sq : d^2 = c^2 := mul_right_cancel₀ nz.ne' eq
  exact (Real.sqrt_sq hc.1.le).symm.trans
    ((congrArg Real.sqrt sq.symm).trans (Real.sqrt_sq hd.1.le))

/-- The action, price, samples and continuation belong to a single record.
The hierarchy and its normalization remain available to downstream consumers. -/
structure ATGClosure (C : Record (allWords D A) W S row base rows) where
  words : S.Wilson
  start : ℕ
  fit : radius start ≤ traceRadius
  paid : BddAbove (range (Waiting.ATG.price C.law start))
  action : Action D A C
  scale : ℝ
  calibrated : S.Calibrated scale
  hierarchy : Hierarchy (model g slope m hm)
  reconstructed : hierarchy.Reconstructed
  phase : PhaseEstimates hierarchy
  samples : Samples C hierarchy scale

variable {C : Record (allWords D A) W S row base rows}

theorem ATGClosure.identification (Z : ATGClosure C) :
    Identifies Z.hierarchy S.answers S.spectrum Z.scale :=
  identifies C Z.reconstructed Z.samples

theorem ATGClosure.read (Z : ATGClosure C) {t : ℝ} (ht : 0 < t) :
    Z.hierarchy.traceTwo t = ((Z.scale^2 * S.timeRead t : ℝ) : ℂ) :=
  selected_read S.pair.spectral Z.reconstructed Z.identification ht

theorem ATGClosure.properties (Z : ATGClosure C) (hg : g.IsSimple) :
    Z.hierarchy.Properties o :=
  Assembly.properties hg S.pair.spectral Z.words Z.reconstructed
    (expansion Z.hierarchy Z.reconstructed Z.phase) Z.identification Z.calibrated.2

theorem ATGInputs.realize_at (input : ATGInputs C) (hg : g.IsSimple)
    (action : Action D A C) (words : S.Wilson) {c : ℝ} (cal : S.Calibrated c) :
    C.Realization c := by
  obtain ⟨d,hd,realized⟩ := input.realize action words ⟨c,cal⟩
  exact calibrated_unique hg hd cal ▸ realized

/-- The upstream part of the construction. These data refer only to
the selected Wilson record. No hierarchy or realization is a field. -/
structure ATGPreparation (C : Record (allWords D A) W S row base rows) where
  action : Action D A C
  start : ℕ
  fit : radius start ≤ traceRadius
  clears : ∀ d, ∃ r, ((Waiting.ATG.geometry C.law start d).capacity r).det ≠ 0
  waits : Summable (Waiting.Survivor.waitingBefore C.law start)

theorem ATGPreparation.calibrate (Y : ATGPreparation C) (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ c, S.Calibrated c :=
  ((Waiting.ATG.payment C hs Y.fit hg).mp ⟨Y.clears,Y.waits⟩).2.2.2.2

theorem ATGPreparation.price (Y : ATGPreparation C) (hs : 0 < slope) :
    BddAbove (range (Waiting.ATG.price C.law Y.start)) :=
  (Waiting.ATG.budget_iff_exits C hs Y.fit).mpr ⟨Y.clears,Y.waits⟩

theorem ATGPreparation.nonintegrable (Y : ATGPreparation C) (hs : 0 < slope) :
    ¬ Integrable (fun E : ℝ => E) S.spectrum := by
  intro mom
  obtain ⟨d,sing⟩ := (Waiting.ATG.singular_moment C hs Y.fit).mpr mom
  obtain ⟨r,ok⟩ := Y.clears d
  exact ok (sing r)

theorem prepare_atg (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) {i : ℕ} (fit : radius i ≤ traceRadius)
    (clears : ∀ d, ∃ r, ((Waiting.ATG.geometry C.law i d).capacity r).det ≠ 0)
    (waits : Summable (Waiting.Survivor.waitingBefore C.law i)) :
    ∃ Y : ATGPreparation C, Y.start = i := by
  obtain ⟨E,V,move,z,add,gram,step⟩ := joint_action D A C hg hs
  exact ⟨⟨⟨E,V,move,z,add,gram,step⟩,i,fit,clears,waits⟩,rfl⟩

/-- Occupation supplies every first exit. The series here is measured
only before each exit and uses the original Wilson birth indices. -/
theorem prepare_occupied (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) {i : ℕ} (fit : radius i ≤ traceRadius)
    (occ : UV.Occupied g slope m o)
    (waits : Summable (Waiting.Survivor.waitingBefore C.law i)) :
    ∃ Y : ATGPreparation C, Y.start = i :=
  prepare_atg hg hs C fit (Waiting.ATG.occupied_payment C hg hs fit occ).1 waits

theorem ATGPreparation.assemble (Y : ATGPreparation C) (hg : g.IsSimple) (hs : 0 < slope)
    (words : S.Wilson) (build : ∀ c, S.Calibrated c → C.Realization c) :
    Nonempty (ATGClosure C) := by
  obtain ⟨c,cal⟩ := Y.calibrate hg hs
  obtain ⟨T,recon,phase,samples⟩ := build c cal
  exact ⟨⟨words,Y.start,Y.fit,Y.price hs,Y.action,c,cal,T,recon,phase,samples⟩⟩

theorem close_atg (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) (input : ATGInputs C) :
    Nonempty (ATGClosure C) := by
  have words : S.Wilson := S.words.elim id (fun bad => WordBudget.words hg hs S (input.cells bad))
  obtain ⟨i,fit,pay⟩ := input.capacity words
  obtain ⟨clears,waits⟩ := (Waiting.ATG.budget_iff_exits C hs fit).mp pay
  obtain ⟨Y,_⟩ := prepare_atg hg hs C fit clears waits
  exact Y.assemble hg hs words (fun _ cal => input.realize_at hg Y.action words cal)

theorem finish_atg (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) (input : ATGInputs C) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  obtain ⟨Z⟩ := close_atg hg hs C input
  exact ⟨Z.hierarchy,Z.properties hg⟩

/-- These local estimates and the spacetime extension are open inputs.
The spatial action and temporal sector are constructed by the selection. -/
structure LocalInputs (C : Record (allWords D A) W S row base rows) : Prop where
  cells : MobileFailure g slope m o → WordBudget.BandControl g slope m o
  drop : S.Wilson → ∃ i, radius i ≤ traceRadius ∧
    ∃ K q b, Waiting.Drop C.law i K q b
  realize : Action D A C → S.Wilson → (∃ c, S.Calibrated c) →
    ∃ c, S.Calibrated c ∧ C.Realization c

theorem LocalInputs.toATG (hs : 0 < slope) {C : Record (allWords D A) W S row base rows}
    (input : LocalInputs C) : ATGInputs C := by
  refine ⟨input.cells,fun words => ?_,input.realize⟩
  obtain ⟨i,fit,_,_,_,h⟩ := input.drop words
  exact (Waiting.ATG.funded_iff C hs).mp (Waiting.funded fit h)

theorem finish_source (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) (input : LocalInputs C) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o :=
  finish_atg hg hs C (input.toATG hs)

/-- Both selection interfaces forget their extra data only here, after the
closure has fixed the sampled hierarchy for this volume refinement. -/
theorem joint_from_closures
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ D : Charts g slope Γ, ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ r : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Record (allWords D A) W S row base r,
          Nonempty (ATGClosure C)) : JointExistence := by
  intro g hg
  obtain ⟨slope,_,D,A,W,m,hm,F,_,_,_,reg,_,vol⟩ := input g hg
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,⟨Z⟩⟩ := vol p hp
  exact ⟨q,hq,Z.hierarchy,Z.properties hg⟩

/-- Select the mesh, volume refinement, history, spatial action and temporal
sector using the existing construction. No auxiliary conditioner is selected. -/
theorem joint_from_atg
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ D : Charts g slope Γ, ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {row base : ℕ → History.Law} {r : Bands.Rows} {S : Row g slope m o hm F}
        (C : Record (allWords D A) W S row base r), ATGInputs C) : JointExistence := by
  apply joint_from_closures (Γ := Γ)
  intro g hg
  obtain ⟨slope,hs,D,A,W,source⟩ := input g hg
  obtain ⟨m,hm,F,row,base,r,reg,mesh,_,vol⟩ := full_selection hg hs (allWords D A) W
  refine ⟨slope,hs,D,A,W,m,hm,F,row,base,r,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,_⟩ := vol p hp
  exact ⟨q,hq,S,C,close_atg hg hs C (source C)⟩

theorem joint_from_local_inputs
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ D : Charts g slope Γ, ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ r : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Record (allWords D A) W S row base r,
          LocalInputs C) : JointExistence := by
  apply joint_from_closures (Γ := Γ)
  intro g hg
  obtain ⟨slope,hs,D,A,W,m,hm,F,row,base,r,reg,mesh,vol⟩ := input g hg
  refine ⟨slope,hs,D,A,W,m,hm,F,row,base,r,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,h⟩ := vol p hp
  exact ⟨q,hq,S,C,close_atg hg hs C (h.toATG hs)⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.simultaneous_selection
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_from_local_inputs

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_from_atg
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.close_atg
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_from_closures
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.prepare_occupied
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.ATGPreparation.calibrate
