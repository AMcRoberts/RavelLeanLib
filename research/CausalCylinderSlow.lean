import research.CausalCylinderCutoff
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingFrame
import Foundations.Substitutions.Dynamics.ATGCriticalCarrier
import Foundations.Substitutions.Dynamics.SlowLength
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

theorem translated_cell (k j : ℕ) :
    cell x y k j = mon (site x y k j) • cell x y 0 0 := by
  rw [cell,cell,smul_sub,mon_chain,mon_chain]
  simp [site]

theorem site_length (k j : ℕ) :
    observedLength ell (site x y k j) = ell x * k + ell y * j := by
  rw [site,length_add,SlowLength.length_single_int,SlowLength.length_single_int,
    Int.cast_natCast,Int.cast_natCast]

theorem first_sheet : sheet x y ν i 1 = cell x y 0 0 := by
  have e : free ν i 0 = {0} := by
    ext j
    rw [free_iff,Finset.mem_singleton,Nat.le_zero]
    exact and_iff_left (fun h => by obtain ⟨_,lt,_⟩ := h; exact Nat.not_lt_zero _ lt)
  rw [sheet,Finset.sum_range_one,e,Finset.sum_singleton]

include len ex in
theorem slow_sheet (slow : TileChains.Slow sigma ell (cell x y 0 0)) (K : ℕ) :
    TileChains.Slow sigma ell (sheet x y ν i K) := by
  have hb := (zero_lt_one.trans ex).le
  exact TileChains.Slow.sum len hb _ _ fun k _ => TileChains.Slow.sum len hb _ _ fun j _ =>
    (translated_cell x y k j).symm ▸ slow.mon_smul _

/- Pick one persistent tile before the first translated row. The same
tile witnesses persistence for every horizon of the original record. -/
include len ex in
theorem persistent_all (bad : ¬ TileChains.Slow sigma ell (cell x y 0 0)) :
    ∃ L W, ∀ K : ℕ, TileChains.Persistent sigma ell (sheet x y ν i (K+1)) L W := by
  have hb := zero_lt_one.trans ex
  obtain ⟨L,_,W,p,left⟩ := near_botP len ex bad (len.1 x) 0
  refine ⟨L,W,?_⟩
  intro K
  induction K with
  | zero => rw [first_sheet]; exact p
  | succ K ih =>
    rw [sheet,Finset.sum_range_succ]
    apply ih.add_shed len hb.le
    apply Shed.sum len hb.le
    intro j _
    have gap : ell x ≤ observedLength ell (site x y (K+1) j) := by
      rw [site_length,Nat.cast_succ,mul_add,mul_one]
      exact (le_add_of_nonneg_left (mul_nonneg (len.1 x).le (Nat.cast_nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg (len.1 y).le (Nat.cast_nonneg _)))
    rw [translated_cell x y (K+1) j]
    have s := shed_below len hb (Y := cell x y 0 0)
      (fun _ _ h => botP_le_lft len ex h) (1:ℤ) (site x y (K+1) j)
      (add_le_add le_rfl gap) left.le
    simpa only [one_smul] using s


include len ex in
theorem outside_row {k j m : ℕ} {R : Tile n}
    (right : rgt ell R ≤ beta^m * (ell x * k)) :
    Cleared ell (infl sigma m (cell x y k j)) (lft ell R) (rgt ell R) := by
  have hb := zero_lt_one.trans ex
  have one (W : List (Fin n)) :
      Cleared ell (infl sigma m (chain W (site x y k j))) (lft ell R) (rgt ell R) := by
    rw [infl_chain]
    intro T nonzero
    obtain ⟨a,_,rfl⟩ := supportIn_chain _ _ T nonzero
    right
    rw [lft,length_add,length_pow len,site_length,← pos_cut]
    exact right.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (len.1 y).le (Nat.cast_nonneg j))) (pow_pos hb m).le).trans
        (le_add_of_nonneg_right (pos_nonneg ell len.1 _ a)))
  rw [cell,infl_sub]
  exact (one _).sub (one _)

include len ex in
theorem simultaneous_prefix (slow : TileChains.Slow sigma ell (cell x y 0 0))
    (k : ℕ) (Q : Tile n) (N : ℕ) :
    ∃ d R, Below sigma d Q R ∧ ∀ K ≤ N,
      Cleared ell (infl sigma (k+d) (sheet x y ν i K)) (lft ell R) (rgt ell R) := by
  induction N with
  | zero =>
    refine ⟨0,Q,below_refl sigma Q,fun K le => ?_⟩
    rw [Nat.eq_zero_of_le_zero le,sheet,Finset.range_zero,Finset.sum_empty,infl_zero]
    exact cleared_zero _ _
  | succ N ih =>
    obtain ⟨d,R,dr,done⟩ := ih
    obtain ⟨e,U,eu,clear⟩ := slow_sheet len ex x y ν i slow (N+1) (k+d) R
    refine ⟨d+e,U,below_trans dr eu,fun K le => ?_⟩
    rw [← Nat.add_assoc]
    rcases (Nat.lt_or_eq_of_le le) with lt|eq
    · have inside := below_inside len eu
      exact ((done K (Nat.le_of_lt_succ lt)).infl len (zero_lt_one.trans ex).le e).mono
        inside.1 inside.2
    rw [eq]
    exact clear

include len ex in
theorem simultaneous_clear (slow : TileChains.Slow sigma ell (cell x y 0 0))
    (k : ℕ) (Q : Tile n) :
    ∃ d R, Below sigma d Q R ∧ ∀ K,
      Cleared ell (infl sigma (k+d) (sheet x y ν i K)) (lft ell R) (rgt ell R) := by
  have hb := zero_lt_one.trans ex
  have pos := mul_pos (pow_pos hb k) (len.1 x)
  obtain ⟨N,hN⟩ := exists_nat_gt (rgt ell Q / (beta^k * ell x))
  have top := ((div_lt_iff₀ pos).mp hN).le
  rw [mul_comm (N:ℝ),mul_assoc] at top
  obtain ⟨d,R,dr,done⟩ := simultaneous_prefix len ex x y ν i slow k Q N
  refine ⟨d,R,dr,?_⟩
  intro K
  induction K with
  | zero => exact done 0 (Nat.zero_le _)
  | succ K ih =>
    by_cases le : K < N
    · exact done _ le
    have far : rgt ell R ≤ beta^(k+d) * (ell x * K) := by
      rw [Nat.add_comm,pow_add,mul_assoc]
      exact (below_inside len dr).2.trans (mul_le_mul_of_nonneg_left
        (top.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.le_of_not_lt le)) (len.1 x).le) (pow_pos hb k).le))
        (pow_pos hb d).le)
    rw [sheet,Finset.sum_range_succ,infl_add,infl_sum sigma (k+d) (free ν i K)]
    exact ih.add (SupportIn.sum _ _ fun _ _ => outside_row len ex x y far)


include len ex in
theorem sheet_slow_iff (K : ℕ) :
    TileChains.Slow sigma ell (sheet x y ν i (K+1)) ↔
      TileChains.Slow sigma ell (cell x y 0 0) := by
  refine ⟨fun h => ?_,fun h => slow_sheet len ex x y ν i h _⟩
  by_contra bad
  obtain ⟨_,_,p⟩ := persistent_all len ex x y ν i bad
  exact (p K).not_slow h

include len ex in
theorem sheet_dichotomy :
    (∀ k Q, ∃ d R, Below sigma d Q R ∧ ∀ K,
      Cleared ell (infl sigma (k+d) (sheet x y ν i K)) (lft ell R) (rgt ell R)) ∨
    (∃ k Q, ∀ K, CriticalCarrier.Tiled sigma beta ell (sheet x y ν i (K+1)) k Q) := by
  by_cases slow : TileChains.Slow sigma ell (cell x y 0 0)
  · exact Or.inl (simultaneous_clear len ex x y ν i slow)
  obtain ⟨k,Q,p⟩ := persistent_all len ex x y ν i slow
  exact Or.inr ⟨k,Q,fun K =>
    (CriticalCarrier.tiled_iff len ex (sheet_closed x y ν i (K+1)) k Q).mpr
      ((critVal_eq_iff len (zero_lt_one.trans ex)).mpr (p K))⟩

include len ex in
theorem common_child (slow : TileChains.Slow sigma ell (cell x y 0 0)) :
    ∃ m A, Below sigma m (y,0) A ∧ Below sigma m (x,0) A := by
  have low : (0:ℝ) < min (ell y) (ell x) := lt_min (len.1 _) (len.1 _)
  have left : lft ell (y,0) ≤ 0 ∧ min (ell y) (ell x) ≤ rgt ell (y,0) := by
    simp [lft,rgt,observedLength]
  have right : lft ell (x,0) ≤ 0 ∧ min (ell y) (ell x) ≤ rgt ell (x,0) := by
    simp [lft,rgt,observedLength]
  have h : TileChains.Slow sigma ell (chain [y,x] 0 - chain [x,y] 0) := by
    simpa only [cell,site,Nat.cast_zero,Pi.single_zero,add_zero,
      List.singleton_append] using slow
  obtain ⟨m,A,a,b,_⟩ := shared_of_slow len ex low left right
    (u₁ := [y,x]) (u₂ := [x,y]) (D₀ := 0) ⟨0,by simp⟩ ⟨0,by simp⟩
    (by simp [cut,ab_nil]) (by simp [cut,ab_nil]) h
  exact ⟨m,A,a,b⟩

include len ex in
theorem simultaneous_erase (slow : TileChains.Slow sigma ell (cell x y 0 0)) :
    ∃ m A, (∀ k j, let D := site x y k j
                    let B := ResetBranching.shift ((sigma.mat^m) *ᵥ D) A
                    Below sigma m (y,D) B ∧ Below sigma m (x,D) B) ∧
      ∀ K, (∑ k ∈ Finset.range K, edgePrice sigma ell beta x y m A ν i k) =
        costAt ν i K := by
  obtain ⟨m,A,hx,hy⟩ := common_child len ex x y slow
  have translated (k j : ℕ) :
      Below sigma m (y,site x y k j) (ResetBranching.shift ((sigma.mat^m) *ᵥ site x y k j) A) ∧
      Below sigma m (x,site x y k j) (ResetBranching.shift ((sigma.mat^m) *ᵥ site x y k j) A) := by
    exact ⟨by simpa only [ResetBranching.shift,zero_add] using below_shift (site x y k j) hx,
      by simpa only [ResetBranching.shift,zero_add] using below_shift (site x y k j) hy⟩
  refine ⟨m,A,translated,fun K => ?_⟩
  change _ = ∑ k ∈ Finset.range K, tick (i+k) * count ν i k
  apply Finset.sum_congr rfl
  intro k _
  rw [edgePrice,population]
  simp_rw [placed_cell len (zero_lt_one.trans ex) i (translated k _).1 (translated k _).2]
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]


open ReCut

def edgeRow (x y : Fin n) (k : ℕ) (J : Finset ℕ) :=
  ∑ j ∈ J, mon (site x y k j)

theorem row_conservation (k : ℕ) :
    edgeRow x y (k+1) (free ν i (k+1)) + edgeRow x y (k+1) (exits ν i k) =
      mon (site x y (k+1) (k+1)) + edgeRow x y (k+1) (free ν i k) := by
  have outside : k+1 ∉ free ν i k \ exits ν i k :=
    fun mem => (Nat.not_succ_le_self k) ((free_iff.mp (Finset.mem_sdiff.mp mem).1).1)
  have sub : exits ν i k ⊆ free ν i k := Finset.sdiff_subset
  rw [Survivor.erase_actual,edgeRow,edgeRow,edgeRow,Finset.sum_insert outside,
    add_assoc,Finset.sum_sdiff sub]

/-- Laurent identity before evaluation. A birth occurs once. Its opposite
edge is at the first exit or at the current boundary, never both. -/
theorem boundary_identity (ne : x ≠ y) (K : ℕ) :
    sheet x y ν i K y + edgeRow x y K (free ν i K) +
      ∑ k ∈ Finset.range K, edgeRow x y (k+1) (exits ν i k) =
      ∑ k ∈ Finset.range (K+1), mon (site x y k k) := by
  induction K with
  | zero =>
    have e : free ν i 0 = {0} := by
      ext j
      rw [free_iff,Finset.mem_singleton,Nat.le_zero]
      exact and_iff_left (fun h => by obtain ⟨_,lt,_⟩ := h; exact Nat.not_lt_zero _ lt)
    simp [sheet,edgeRow,e]
  | succ K ih =>
    have step : sheet x y ν i (K+1) y = sheet x y ν i K y +
        (edgeRow x y K (free ν i K) - edgeRow x y (K+1) (free ν i K)) := by
      rw [sheet,Finset.sum_range_succ,Pi.add_apply,Finset.sum_apply,edgeRow,edgeRow,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_apply,sheet,Finset.sum_apply]
      simp_rw [vertical x y ne]
    rw [step,Finset.sum_range_succ,Finset.sum_range_succ _ (K+1),← ih,
      eq_sub_of_add_eq (row_conservation x y ν i K)]
    abel

theorem edge_value (ne : x ≠ y) (k : ℕ) (J : Finset ℕ) :
    ev (price x i) (edgeRow x y k J) = (J.card : ℝ) * radius (i+k) := by
  rw [edgeRow,ev_sum]
  simp [ev_mon,price,site,ne]

theorem exact_clock_balance (ne : x ≠ y) (K : ℕ) :
    costAt ν i K + count ν i K * radius (i+K) +
      ∑ k ∈ Finset.range K, ((exits ν i k).card : ℝ) * radius (i+(k+1)) =
      ∑ k ∈ Finset.range (K+1), radius (i+k) := by
  have h := congrArg (ev (price x i)) (boundary_identity x y ν i ne K)
  rw [ev_add,ev_add,sheet_price ne,edge_value x y i ne,ev_sum,ev_sum] at h
  simp only [edge_value x y i ne,ev_mon,price,site,Pi.add_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne ne,add_zero,Int.toNat_natCast] at h
  rw [population]
  exact h

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.translated_cell
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.slow_sheet
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.persistent_all
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.simultaneous_clear
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.sheet_slow_iff
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.sheet_dichotomy
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.common_child
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.simultaneous_erase
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.boundary_identity
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.exact_clock_balance
