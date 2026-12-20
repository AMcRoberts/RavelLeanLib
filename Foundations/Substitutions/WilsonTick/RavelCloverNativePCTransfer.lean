import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpatialLift

/-! # Common refinement, signed cancellation, blocked decay, and realization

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
      obtain ⟨i,fit,B,b⟩ := original_bound C h
      obtain ⟨a,law,pos,lo⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit b
      exact cal (S.scale hg hs ⟨a,pos.trans_le lo,law⟩)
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

/-- These local estimates and the spacetime extension are open inputs.
The spatial action and temporal sector are constructed by the selection. -/
structure LocalInputs (C : Record (allWords D A) W S row base rows) : Prop where
  cells : MobileFailure g slope m o → WordBudget.BandControl g slope m o
  drop : S.Wilson → ∃ i, radius i ≤ traceRadius ∧
    ∃ K q b, Waiting.Drop C.law i K q b
  realize : Action D A C → S.Wilson → (∃ c, S.Calibrated c) →
    ∃ c, S.Calibrated c ∧ C.Realization c

theorem finish_source (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) (input : LocalInputs C) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  have words : S.Wilson := S.words.elim id (fun bad => WordBudget.words hg hs S (input.cells bad))
  obtain ⟨i,fit,K,q,b,h⟩ := input.drop words
  obtain ⟨j,valid,B,paid⟩ := original_bound C (Waiting.funded fit h)
  obtain ⟨a,law,pos,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral valid paid
  obtain ⟨E,V,move,z,add,gram,step⟩ := joint_action D A C hg hs
  obtain ⟨c,cal,r⟩ := input.realize ⟨E,V,move,z,add,gram,step⟩ words
    (S.scale hg hs ⟨a,pos.trans_le hi,law⟩)
  exact S.finish hg words cal (C.realize r)

theorem joint_from_local_inputs
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ D : Charts g slope Γ, ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ r : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Record (allWords D A) W S row base r,
          LocalInputs C) : JointExistence := by
  intro g hg
  obtain ⟨slope,hs,D,A,W,m,hm,F,_,_,_,reg,_,vol⟩ := input g hg
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,h⟩ := vol p hp
  exact ⟨q,hq,finish_source hg hs C h⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.simultaneous_selection
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_from_local_inputs

