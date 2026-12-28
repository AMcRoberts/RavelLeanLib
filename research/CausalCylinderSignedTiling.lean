import research.CausalCylinderNet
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

def strip (x y : Fin n) (k j : ℕ) := ∑ a ∈ Finset.range j, cell x y k a

include len ex in
theorem shed_strip {L : ℕ} {W : Tile n} {k a b : ℕ} (ab : a ≤ b)
    (later : ∀ j ≥ a, Shed sigma ell (cell x y k j) L W) :
    Shed sigma ell (strip x y k b - strip x y k a) L W := by
  induction b, ab using Nat.le_induction with
  | base => rw [sub_self]; exact shed_zero
  | succ j le ih =>
    rw [strip,Finset.sum_range_succ,add_sub_right_comm]
    exact ih.add len (zero_lt_one.trans ex).le (later j le)

include len ex in
theorem first_survives {L : ℕ} {W : Tile n} {k a b : ℕ} (ab : a < b)
    (initial : TileChains.Persistent sigma ell (cell x y k a) L W)
    (later : ∀ j ≥ a+1, Shed sigma ell (cell x y k j) L W) :
    TileChains.Persistent sigma ell (strip x y k b - strip x y k a) L W := by
  have h := initial.add_shed len (zero_lt_one.trans ex).le
    (shed_strip len ex x y (show a+1 ≤ b from ab) later)
  rw [show strip x y k (a+1) = strip x y k a + cell x y k a by
    rw [strip,Finset.sum_range_succ]; rfl] at h
  rw [sub_add_eq_sub_sub,add_sub_cancel] at h
  exact h

include len ex in
theorem corner_persists (bad : ¬ TileChains.Slow sigma ell (cell x y 0 0))
    (k a : ℕ) :
    ∃ L W, TileChains.Persistent sigma ell (cell x y k a) L W ∧
      ∀ b j, k ≤ b → a ≤ j → k < b ∨ a < j →
        Shed sigma ell (cell x y b j) L W := by
  have hb := zero_lt_one.trans ex
  let δ := min (ell x) (ell y)
  obtain ⟨L,_,Q,p,left⟩ := near_botP len ex bad (lt_min (len.1 x) (len.1 y)) 0
  let w := site x y k a
  let W := ResetBranching.shift ((sigma.mat ^ L) *ᵥ w) Q
  refine ⟨L,W,?_,?_⟩
  · rw [translated_cell]
    exact p.mon_smul w
  intro b j kb aj lt
  have gap : δ + observedLength ell w ≤ observedLength ell (site x y b j) := by
    unfold w
    rw [site_length,site_length]
    have move (c : Fin n) {u v : ℕ} (le : u ≤ v) :
        ell c * u ≤ ell c * v := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (len.1 c).le
    have jump (c : Fin n) {u v : ℕ} (le : u < v) (small : δ ≤ ell c) :
        δ + ell c * u ≤ ell c * v := by
      have z := move c (show u+1 ≤ v from le)
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] at z
      exact (add_le_add small le_rfl).trans z
    rcases lt with l|l
    · rw [← add_assoc]
      exact add_le_add (jump x l (min_le_left _ _)) (move y aj)
    rw [add_left_comm]
    exact add_le_add (move x kb) (jump y l (min_le_right _ _))
  let t := botP sigma beta ell (cell x y 0 0)
  have right : rgt ell W ≤ beta^L * (t + (δ + observedLength ell w)) := by
    rw [show rgt ell W = rgt ell Q + beta^L * observedLength ell w from
      shift_rgt_pow len L w Q,← add_assoc,mul_add]
    exact add_le_add left.le le_rfl
  rw [translated_cell]
  have h := shed_below len hb (Y := cell x y 0 0) (fun _ _ h => botP_le_lft len ex h)
    (1:ℤ) (site x y b j) (add_le_add le_rfl gap) right
  simpa only [one_smul] using h


theorem retained_prefix (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {k b a : ℕ} (kb : k ≤ b) (ak : a ≤ k+1) (af : a ≤ frontier C.law i fit k) :
    a ≤ frontier C.law i fit b := by
  apply le_of_not_gt
  intro lt
  let j := frontier C.law i fit b
  have paid : caught C.law i j (k+1) :=
    (frontier_matches i C hs fit k j).mpr
      ⟨Nat.le_of_lt_succ (lt.trans_le ak),lt.trans_le af⟩
  have more := ReCut.carry (Nat.succ_le_succ kb) paid
  exact (lt_irrefl j) ((frontier_matches i C hs fit b j).mp more).2

include len ex in
theorem signed_persistent (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ TileChains.Slow sigma ell (cell x y 0 0))
    {k : ℕ} (first : ∀ j < k, frontier C.law i fit j = j+1)
    (diff : frontier C.law i fit k ≠ k+1) :
    ∃ L W, ∀ H > k, TileChains.Persistent sigma ell
      (netSheet x y C.law i fit H) L W := by
  let p := frontier C.law i fit k
  let a := min p (k+1)
  have ak : a ≤ k+1 := min_le_right _ _
  have af : a ≤ p := min_le_left _ _
  obtain ⟨L,W,corner,rest⟩ := corner_persists len ex x y bad k a
  have before : netSheet x y C.law i fit k = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [first j (Finset.mem_range.mp hj),signedRow,sub_self]
  have firstRow : TileChains.Persistent sigma ell (signedRow x y k p) L W := by
    have later : ∀ j ≥ a+1, Shed sigma ell (cell x y k j) L W :=
      fun j hj => rest k j le_rfl (Nat.le_of_succ_le hj) (Or.inr hj)
    change TileChains.Persistent sigma ell (strip x y k p - strip x y k (k+1)) L W
    rcases lt_or_gt_of_ne diff with lo|hi
    · have pos := first_survives len ex x y (show a < k+1 from af.trans_lt lo) corner later
      rw [show a = p from min_eq_left lo.le] at pos
      have neg := pos.zsmul (by decide : (-1:ℤ) ≠ 0)
      rwa [neg_one_zsmul,neg_sub] at neg
    have pos := first_survives len ex x y (show a < p from ak.trans_lt hi) corner later
    rwa [show a = k+1 from min_eq_right hi.le] at pos
  refine ⟨L,W,fun H h => ?_⟩
  induction H, h using Nat.le_induction with
  | base =>
    rw [netSheet,Finset.sum_range_succ,← netSheet,before,zero_add]
    exact firstRow
  | succ b le ih =>
    have later : ∀ j ≥ a, Shed sigma ell (cell x y b j) L W :=
      fun j hj => rest b j (Nat.le_of_succ_le le) hj (Or.inl le)
    have pa := retained_prefix i C hs fit (Nat.le_of_succ_le le) ak af
    have left := shed_strip len ex x y pa later
    have right := shed_strip len ex x y (ak.trans (Nat.succ_le_succ (Nat.le_of_succ_le le))) later
    have shed := left.add len (zero_lt_one.trans ex).le right.neg
    rw [← sub_eq_add_neg,sub_sub_sub_cancel_right] at shed
    rw [netSheet,Finset.sum_range_succ]
    exact ih.add_shed len (zero_lt_one.trans ex).le shed

include len ex in
theorem signed_tiling (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ TileChains.Slow sigma ell (cell x y 0 0))
    (active : ∃ k, frontier C.law i fit k ≠ k+1) :
    ∃ k L W, ∀ H > k, CriticalCarrier.Tiled sigma beta ell
      (netSheet x y C.law i fit H) L W := by
  obtain ⟨L,W,p⟩ := signed_persistent len ex x y i C hs fit bad
    (fun j lt => not_not.mp (Nat.find_min active lt)) (Nat.find_spec active)
  refine ⟨Nat.find active,L,W,fun H h => ?_⟩
  exact (CriticalCarrier.tiled_iff len ex (signed_closed x y C.law i fit H) L W).mpr
    ((critVal_eq_iff len (zero_lt_one.trans ex)).mpr (p H h))


include len ex in
theorem stable_patch (fit : radius i ≤ traceRadius) (L : ℕ) (W : Tile n) :
    ∃ N, ∀ H ≥ N, ∀ d R, Below sigma d W R → ∀ P,
      lft ell R < rgt ell P → lft ell P < rgt ell R →
      coef (infl sigma (L+d) (netSheet x y ν i fit H)) P =
      coef (infl sigma (L+d) (netSheet x y ν i fit N)) P := by
  have hb := zero_lt_one.trans ex
  obtain ⟨N,hN⟩ := exists_nat_gt (rgt ell W / (beta^L * ell x))
  have top := ((div_lt_iff₀ (mul_pos (pow_pos hb L) (len.1 x))).mp hN).le
  rw [mul_comm (N:ℝ),mul_assoc] at top
  refine ⟨N,fun H hn d R dr P lo hi => ?_⟩
  induction H, hn using Nat.le_induction with
  | base => rfl
  | succ K le ih =>
    have far : rgt ell R ≤ beta^(L+d) * (ell x * K) := by
      rw [Nat.add_comm,pow_add,mul_assoc]
      exact (below_inside len dr).2.trans (mul_le_mul_of_nonneg_left
        (top.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr le) (len.1 x).le) (pow_pos hb L).le)) (pow_pos hb d).le)
    have clear (p : ℕ) : Cleared ell (infl sigma (L+d) (strip x y K p))
        (lft ell R) (rgt ell R) := by
      rw [strip,infl_sum]
      exact SupportIn.sum _ _ fun j _ => outside_row len ex x y far
    have none : coef (infl sigma (L+d) (signedRow x y K (frontier ν i fit K))) P = 0 := by
      rw [signedRow,infl_sub]
      by_contra nz
      exact ((clear (frontier ν i fit K)).sub (clear (K+1)) P nz).elim lo.not_ge hi.not_ge
    rw [netSheet,Finset.sum_range_succ,infl_add,coef_add,none,add_zero]
    exact ih

include len ex in
theorem singular_outcome (ne : x ≠ y) (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (bad : ¬ TileChains.Slow sigma ell (cell x y 0 0)) :
    (∃! c, S.Calibrated c) ∨
    ∃ N L W, (∀ H ≥ N, CriticalCarrier.Tiled sigma beta ell
      (netSheet x y C.law i fit H) L W) ∧
      ∀ H ≥ N, ∀ d R, Below sigma d W R → ∀ P,
        lft ell R < rgt ell P → lft ell P < rgt ell R →
        coef (infl sigma (L+d) (netSheet x y C.law i fit H)) P =
        coef (infl sigma (L+d) (netSheet x y C.law i fit N)) P := by
  by_cases active : ∃ k, frontier C.law i fit k ≠ k+1
  · obtain ⟨k,L,W,tiled⟩ := signed_tiling len ex x y i C hs fit bad active
    obtain ⟨N,patch⟩ := stable_patch len ex x y C.law i fit L W
    refine Or.inr ⟨max N (k+1),L,W,fun H le => tiled H ((le_max_right _ _).trans le),
      fun H le d R dr P lo hi => ?_⟩
    exact (patch H ((le_max_left _ _).trans le) d R dr P lo hi).trans
      (patch _ (le_max_left _ _) d R dr P lo hi).symm
  have zero : Tendsto (net x y C.law i fit) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro H
    have null : netSheet x y C.law i fit H = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [not_not.mp (not_exists.mp active j),signedRow,sub_self]
    rw [net,null,Pi.zero_apply,ev_zero]
  obtain ⟨_,_,eq⟩ := signed_calibration x y i C ne hg hs fit zero
  exact Or.inl ⟨_,(eq _).mpr rfl,fun c h => (eq c).mp h⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.corner_persists
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.retained_prefix
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.signed_persistent
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.signed_tiling
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.stable_patch
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.singular_outcome
