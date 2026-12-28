import research.CausalCylinderPaths
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

open PisotSpec.NoRealTrap
noncomputable section
variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}

variable (len : sigma.LengthVec beta ell) (ex : 1 < beta) (x y : Fin n)
  (ν : History.Law) (i : ℕ)

open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

/-- Literal path ending at the measured height, with no padding. -/
def MeasuredPath (x y : Fin n) (ν : History.Law) (i : ℕ)
    (fit : radius i ≤ traceRadius) (k : ℕ) (w : List (Fin n)) :=
  let p := frontier ν i fit
  ab w = ab (rectangle x y (k+1) (p k)) ∧
  chain w 0 = chain (rectangle x y (k+1) (p k)) 0 +
    ∑ a ∈ Finset.range (k+1), strip x y a (p a)

theorem path_exists (hs : 0 < slope) (fit : radius i ≤ traceRadius) (k : ℕ) :
    ∃ w, MeasuredPath x y C.law i fit k w :=
  follow x y _ (frontier_mono i C hs fit) _ _
    (fun _ h => frontier_mono i C hs fit (Nat.le_of_lt_succ h))

theorem path_counts (ne : x ≠ y) {fit : radius i ≤ traceRadius}
    {k : ℕ} {w : List (Fin n)} (path : MeasuredPath x y ν i fit k w) :
    w.count x = k+1 ∧ w.count y = frontier ν i fit k := by
  have u := path.1
  rw [rectangle,ab_append,run_ab,run_ab] at u
  have a := congrFun u x
  have b := congrFun u y
  simp only [ab,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne ne,
    Pi.single_eq_of_ne ne.symm,add_zero,zero_add] at a b
  exact ⟨Int.ofNat_inj.mp a,Int.ofNat_inj.mp b⟩

theorem actual_count (hs : 0 < slope) (fit : radius i ≤ traceRadius) (k : ℕ) :
    count C.law i (k+1) = (((k+1 - frontier C.law i fit k : ℕ) : ℝ) + 1) := by
  let a := frontier C.law i fit k
  have eq : free C.law i (k+1) = insert (k+1) (Finset.Ico a (k+1)) := by
    ext j
    rw [free_iff,frontier_matches i C hs fit,Finset.mem_insert,Finset.mem_Ico]
    change (j ≤ k+1 ∧ ¬(j ≤ k ∧ j < a)) ↔ _
    omega
  have fresh : k+1 ∉ Finset.Ico a (k+1) := by simp
  rw [population,eq,Finset.card_insert_of_notMem fresh,Nat.card_Ico,Nat.cast_add,Nat.cast_one]

theorem path_census (ne : x ≠ y) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {k : ℕ} {w : List (Fin n)} (path : MeasuredPath x y C.law i fit k w) :
    ATG.census C.law i (k+1) = w.count x - w.count y + 1 := by
  obtain ⟨cx,cy⟩ := path_counts x y C.law i ne path
  rw [cx,cy]
  apply Nat.cast_injective (R := ℝ)
  rw [ATG.census_eq C hs fit,← ATG.count_eq,actual_count i C hs fit,Nat.cast_add,Nat.cast_one]


/-- The measured and reference paths reach the same corner. On the side
with the smaller height we append precisely the outstanding vertical run. -/
theorem close_path (fit : radius i ≤ traceRadius)
    {k : ℕ} {w : List (Fin n)} (path : MeasuredPath x y C.law i fit k w) :
    let p := frontier C.law i fit k
    let r := k+1-p
    let closed := w ++ List.replicate r y
    ∃ v : List (Fin n), ab closed = ab v ∧
      netSheet x y C.law i fit (k+1) = chain closed 0 - chain v 0 := by
  let p := frontier C.law i fit k
  let r := k+1-p
  have le : k+1 ≤ p+r := by unfold r; omega
  have shape : rectangle x y (k+1) (p+r) = rectangle x y (k+1) p ++ List.replicate r y := by
    rw [rectangle,rectangle,List.append_assoc,← List.replicate_add]
  obtain ⟨v,ev,hv⟩ := follow x y Nat.succ (fun _ _ h => Nat.succ_le_succ h)
    (k+1) (p+r) (fun j hj => (show j+1 ≤ k+1 from hj).trans le)
  rw [shape] at ev hv
  refine ⟨v,?_,?_⟩
  · rw [ev,ab_append,ab_append,path.1]
  rw [hv,chain_append,chain_append (rectangle _ _ _ _),path.1,path.2,netSheet]
  simp only [signedRow,strip,Finset.sum_sub_distrib]
  dsimp only [p,r]
  abel

open PisotSpec.AdelicSadic SadicGeomContext
variable [NeZero n] (E : PisotSpec.AdelicSadic.Family n)

theorem vertical_bound (ne : x ≠ y) :
    ∃ M : ℕ, ∀ (s : ℕ → E.ι) (w : List (Fin n)) (r : ℕ),
      InLang E s (w ++ List.replicate r y) → r ≤ M := by
  obtain ⟨B,cap⟩ := (canonicalCtx E).discrepancy
  have pos : 0 < (canonicalCtx E).frequency x := by
    exact div_pos ((canonicalCtx E).positive x)
      (Finset.sum_pos (fun j _ => (canonicalCtx E).positive j) Finset.univ_nonempty)
  obtain ⟨M,large⟩ := exists_nat_gt (B / (canonicalCtx E).frequency x)
  refine ⟨M,fun s w r legal => ?_⟩
  have sub : InLang E s (List.replicate r y) := by
    obtain ⟨k,a,h⟩ := legal
    exact ⟨k,a,List.infix_append_right.trans h⟩
  have low := (abs_le.mp (cap s _ sub x)).1
  rw [show List.count x (List.replicate r y) = 0 by simp [List.count_replicate,ne.symm],List.length_replicate,Nat.cast_zero,zero_sub,
    neg_le_neg_iff] at low
  exact Nat.le_of_lt (Nat.cast_lt.mp (((le_div_iff₀ pos).mpr low).trans_lt large))

theorem completion_paid (ne : x ≠ y) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (legal : ∀ k, ∃ (s : ℕ → E.ι) (w : List (Fin n)), MeasuredPath x y C.law i fit k w ∧
      InLang E s (w ++ List.replicate (k+1-frontier C.law i fit k) y)) :
    BddAbove (Set.range (ATG.price C.law i)) := by
  obtain ⟨M,bound⟩ := vertical_bound x y E ne
  have cap (k : ℕ) : count C.law i k ≤ (M:ℝ)+1 := by
    cases k with
    | zero => simpa only [Nat.cast_zero,zero_add] using
        (elementary C.law i 0).trans (add_le_add (Nat.cast_le.mpr (Nat.zero_le M)) le_rfl)
    | succ k =>
      obtain ⟨s,w,_,h⟩ := legal k
      rw [actual_count i C hs fit]
      exact add_le_add (Nat.cast_le.mpr (bound s w _ h)) le_rfl
  rw [ATG.price_eq C hs fit]
  refine ⟨radius i * ((M:ℝ)+1),?_⟩
  rintro _ ⟨H,rfl⟩
  exact pay_of_count C.law i (by positivity) cap H


open _root_.NativePisotInterface.Singular.Past.Wilson

variable {Γ : Type} [AddGroup Γ] {D : Repoint.Charts g slope Γ}
    (K : Record (Repoint.allWords D A) W S row base rows)

/-- A divergent bill would force the measured path to require a run
outside every directive language of the given family. The same sequence
of returning phases works for every fixed observation length. -/
theorem return_incompatible (ne : x ≠ y) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (seq : ℕ → E.ι) (hd : 2 ≤ n) (axis : Fin n)
    (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) :
    ∀ᵐ z ∂(canonicalCtx E).haar, ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧
      Tendsto (fun j => (canonicalCtx E).orbit axis (b j:ℤ) z) atTop (𝓝 z) ∧
      ∀ L : ℕ, ∃ r ≥ L, ∀ᶠ j in atTop,
        let k := b j + r
        let gap := k+1 - frontier K.law i fit k
        L < gap ∧ ∀ (s : ℕ → E.ι) (w : List (Fin n)),
          ¬ InLang E s (w ++ List.replicate gap y) := by
  obtain ⟨M,cap⟩ := vertical_bound x y E ne
  filter_upwards [joint_return seq hd axis K hs fit bad] with z ret
  obtain ⟨b,deep,same,zero⟩ := ret
  refine ⟨b,deep,same,fun L => ?_⟩
  let r := max L M
  refine ⟨r,le_max_left _ _,?_⟩
  have lim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp zero 0) (r+1)
  filter_upwards [lim.eventually (isOpen_discrete {false} |>.mem_nhds
    (Set.mem_singleton false))] with j silent
  change exitsAt K.law i (b j) 0 (r+1) = false at silent
  rw [exitsAt,decide_eq_false_iff_not,Nat.add_zero,← Nat.add_assoc,
    frontier_matches i K hs fit] at silent
  have le : frontier K.law i fit (b j + r) ≤ b j :=
    le_of_not_gt fun h => silent ⟨Nat.le_add_right _ _,h⟩
  have big : r < b j + r + 1 - frontier K.law i fit (b j + r) := by omega
  exact ⟨(le_max_left _ _).trans_lt big,fun s w h =>
    ((le_max_right L M).trans_lt big).not_ge (cap s w _ h)⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.path_exists
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.path_counts
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.actual_count
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.path_census
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.close_path
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.vertical_bound
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.completion_paid
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.return_incompatible
