import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryIsometry

/-! # One history for the waiting ledger, word tails, and temporal field

The lift of the temporal field and the finite horizon comparisons are
unconditional. The final theorem explicitly separates what is still
needed for a full four-dimensional hierarchy.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut UV.Recut.SpectralBalance
variable {S : Row g slope m o hm F} {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

abbrev Record (A : History.Family g slope) (W : Recut.Tables)
    (S : Row g slope m o hm F) (row base : ℕ → History.Law) (rows : Bands.Rows) :=
  Coupled probes (mixed integers A) W S row base rows

def size (ν : History.Law) (j : ℕ) := ‖coordinate ν (2*j+1)‖^2

theorem size_eq (C : Record A W S row base rows) (j : ℕ) :
    size C.law j = S.timeRead (radius j) := by
  apply Complex.ofReal_injective
  have h := coordinate_inner C.law (2*j+1) (2*j+1)
  rw [inner_self_eq_norm_sq_to_K,C.gram] at h
  simp only [probes,add_halves] at h
  rw [size,Complex.ofReal_pow]
  exact h

def caught (ν : History.Law) (i j k : ℕ) :=
  ∃ h < k, j ≤ h ∧ radius h < size ν (i+h) ∧
    Real.exp (threshold (i+j+1)*tick (i+h)) * size ν (i+h) < size ν (i+h+1)

open scoped Classical in
def costAt (ν : History.Law) (i K : ℕ) :=
  ∑ k ∈ Finset.range K, tick (i+k) *
    ∑ j ∈ Finset.range (k+1), if caught ν i j k then (0:ℝ) else 1

theorem caught_placed (C : Record A W S row base rows) {i j k : ℕ}
    (fit : radius i ≤ traceRadius) (h : caught C.law i j k) :
    ∀ᶠ a in nested, Passage.Hit g slope m o i a j k := by
  obtain ⟨n,nk,jn,lo,hi⟩ := h
  rw [size_eq C] at lo
  rw [size_eq C,size_eq C] at hi
  have small := (radius_anti (Nat.le_add_right i n)).trans fit
  have a := UV.fixed S.pair.axial (radius_positive _) (small.trans_lt radius_lt)
  have b := UV.fixed S.pair.axial (radius_positive _)
    ((radius_anti (Nat.le_succ _)).trans_lt (small.trans_lt radius_lt))
  have cross := (a.const_mul (Real.exp (threshold (i+j+1)*tick (i+n)))).eventually_lt b hi
  filter_upwards [cross,a.eventually (lt_mem_nhds lo),pair_eventually S.pair.axial small 1]
    with z paid above order
  exact ⟨n,nk,jn,order.1,above.le,paid.le⟩

theorem same_prefix (C : Record A W S row base rows) {i : ℕ} (fit : radius i ≤ traceRadius)
    (K R : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ a in nested, C.Prefix i K R ε a ∧ Passage.cost g slope m o i K a ≤ costAt C.law i K := by
  classical
  have one (k j : ℕ) : ∀ᶠ a in nested,
      Passage.unpaid g slope m o i a j k ≤ if caught C.law i j k then (0:ℝ) else 1 := by
    by_cases ok : caught C.law i j k
    · filter_upwards [caught_placed C fit ok] with a h
      simp [Passage.unpaid,h,ok]
    refine Eventually.of_forall fun a => ?_
    rw [if_neg ok,Passage.unpaid]
    split <;> norm_num
  have all := (eventually_all_finset (Finset.range K)).mpr fun k _ =>
    (eventually_all_finset (Finset.range (k+1))).mpr fun j _ => one k j
  filter_upwards [C.prefixes fit K R ep,all] with a common h
  exact ⟨common,Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (h k hk)) (tick_pos _).le⟩

def Funded (ν : History.Law) :=
  ∃ i, radius i ≤ traceRadius ∧ BddAbove (range (costAt ν i))

theorem original_bound (C : Record A W S row base rows) (h : Funded C.law) :
    ∃ i, radius i ≤ traceRadius ∧ ∃ B, Passage.Bound g slope m o i B := by
  obtain ⟨i,fit,B,cap⟩ := h
  refine ⟨i,fit,B,fun K => ?_⟩
  exact ((same_prefix C fit K 1 one_pos).mono fun a h =>
    h.2.trans (cap (mem_range_self K))).frequently

theorem occurrence (A : History.Family g slope) (N p i j : ℕ) :
    History.readWord (mixed probes (mixed integers A)) N p (2*(2*i+1)+1) (2*(2*j+1)+1) =
      History.readWord A N p i j := by
  rw [keep_words,keep_words]

/-- This sector is built from the observation law. Its boundary subspace
is included, and its readout is compatible with every positive time. -/
structure Sector (C : Record A W S row base rows) where
  cut : HasEnergyCutoffs S.spectrum
  hn : S.spectrum (Iio 0) = 0
  U : TraceSpace S.spectrum →ₗᵢ[ℂ] Space C.law
  realizes : ∀ n, U (states cut n) = coordinate C.law (slot n+1)
  gram : ∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 < t,
    ⟪U (traceState cut a), U (traceState cut b)⟫_ℂ = (S.timeRead (s+t) : ℂ)
  evolution : ∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 ≤ t,
    U (evolve hn b (traceState cut a)) = U (traceState cut (add_pos_of_nonneg_of_pos b a))
  analytic : DifferentiableOn ℂ (timeTube S.spectrum) (Hierarchy.orderedTube 2)
  root : ∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 < t,
    timeTube S.spectrum ![-(s:ℂ)*Complex.I,(t:ℂ)*Complex.I] =
      ⟪U (traceState cut a), U (traceState cut b)⟫_ℂ
  boundary : ∃ B : SchwartzMap ℝ ℂ →L[ℂ] ℂ, ∀ f : SchwartzMap ℝ ℂ,
    B f = timeBoundary S.spectrum f ∧
    Tendsto (fun h => ∫ x, timeTube S.spectrum (timeTestPair h x) * f x) (𝓝[>] 0) (𝓝 (B f))

theorem sector (hg : g.IsSimple) (hs : 0 < slope) (C : Record A W S row base rows) :
    Nonempty (Sector C) := by
  obtain ⟨cut,hn,_,_,eq,_,analytic,root,step,bdy⟩ := S.pair.spectral
  obtain ⟨U,u⟩ := embed hg hs C cut
  refine ⟨cut,hn,U,u,?_,?_,analytic,?_,bdy⟩
  · intro s t a b
    rw [U.inner_map_map,traceState_gram,eq _ (add_pos a b)]
  · intro s t a b
    rw [step _ _ a b]
  intro s t a b
  rw [U.inner_map_map]
  exact root s t a b

theorem full_selection (hg : g.IsSimple) (hs : 0 < slope)
    (A : History.Family g slope) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → History.Law,
      ∃ r : Bands.Rows, WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => History.actual (mixed probes (mixed integers A)) (m k) p)
        atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Record A W S row base r,
          Nonempty (Sector C) ∧
          ((∃ T : Hierarchy (model g slope m hm), T.Properties (p ∘ q)) ∨ C.Missing) := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,init,choose⟩ := integrated_selection hg hs (mixed integers A) W
  refine ⟨m,hm,F,row,base,r,reg,mesh,init,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,out⟩ := choose p hp
  exact ⟨q,hq,S,C,sector hg hs C,out⟩

/-- Sufficient remaining estimates, on the very record used for the
isometric embedding. No separate visibility assumption is needed. -/
structure OpenInputs (C : Record A W S row base rows) : Prop where
  words : MobileFailure g slope m o → WordBudget.LocalControl g slope m o
  prices : S.Wilson → Funded C.law
  extension : S.Wilson → (∃ c, S.Calibrated c) → ∃ c, S.Calibrated c ∧ C.Realization c

theorem joint_from_record
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ r : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, ∃ C : Record A W S row base r,
          OpenInputs C) : JointExistence := by
  intro g hg
  obtain ⟨slope,hs,A,W,m,hm,F,_,_,_,reg,_,vol⟩ := input g hg
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,h⟩ := vol p hp
  exact ⟨q,hq,C.finish hg hs ⟨h.words,fun ok => original_bound C (h.prices ok),h.extension⟩⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.full_selection
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_from_record

