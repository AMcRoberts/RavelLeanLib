import research.CausalCylinderLift
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FirstEntryContraction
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

open PisotSpec.AdelicSadic SadicGeomContext
variable {E : PisotSpec.AdelicSadic.Family n}

open Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Foundations.Substitutions.Model.PisotMassGap
local notation "V" => Fin n → ℤ


open Foundations.Substitutions.Model
variable (P : LatticePool E) (a : E.ι)
local notation "Packet" => P.packet a
variable (j : (P.packet a).NC)

def releaseAt (t : ℕ) :=
  (Packet).ncKernel.survival () t j - (Packet).ncKernel.survival () (t+1) j

theorem release_nn (t : ℕ) : 0 ≤ releaseAt P a j t :=
  sub_nonneg.mpr ((Packet).ncKernel.survival_antitone_step () t j)

theorem release_total [Nonempty (Packet).NC] (hn : 2 ≤ n) :
    HasSum (releaseAt P a j) 1 := by
  have zero : Tendsto (fun k => (Packet).ncKernel.survival () k j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (PisotAbsorption.surviving_tendsto_zero (Packet) (P.access a hn))
      (fun k => (Packet).ncKernel.survival_nonneg () k j)
      (fun k => PisotSpec.SourceMassBudget.le_peak _ j)
  have lim := zero.const_sub 1
  rw [sub_zero] at lim
  apply (hasSum_iff_tendsto_nat_of_nonneg (release_nn P a j) 1).mpr
  exact lim.congr fun k => (Finset.sum_range_sub'
    (fun t => (Packet).ncKernel.survival () t j) k).symm

theorem some_release [Nonempty (Packet).NC] (hn : 2 ≤ n) :
    ∃ t, 0 < releaseAt P a j t := by
  by_contra! h
  have z : releaseAt P a j = 0 := funext fun t => le_antisymm (h t) (release_nn P a j t)
  have tot := (release_total P a j hn).tsum_eq
  simp [z] at tot

/-- Retain all occurrence indices at the first coincident child.
The terminal probe is the Wilson mark read on the corrected address. -/
def entryRead (t k b : ℕ) :=
  if t < k-b then P.indexedFirstEntry a (birthTest x y ν i (E.mat^(k-b)) k)
    (k-b) t j (site x y k b - P.offset j.val) else 0

theorem entry_exact (t k b : ℕ) :
    entryRead x y ν i P a j t k b =
      if t < k-b then releaseAt P a j t * live ν i b k else 0 := by
  unfold entryRead
  split
  · next ht =>
    rw [P.indexedFirstEntry_exact a _ ht,add_sub_cancel,birth_read x y ν i (E := E)]
    rfl
  rfl

def entryCount (t k : ℕ) :=
  ∑ b ∈ Finset.range (k+1), entryRead x y ν i P a j t k b

theorem missed_entry (t k : ℕ) :
    releaseAt P a j t * count ν i k - entryCount x y ν i P a j t k ∈
      Set.Icc 0 (liveCount ν i P a j k) := by
  rw [entryCount,count,Finset.mul_sum,← Finset.sum_sub_distrib]
  have one (b : ℕ) :
      releaseAt P a j t * live ν i b k - entryRead x y ν i P a j t k b ∈
        Set.Icc 0 (live ν i b k * (Packet).ncKernel.survival () (k-b) j) := by
    rw [entry_exact x y ν i P a j]
    have nn := (bounds ν i b k).1
    split
    · rw [sub_self]
      exact ⟨le_rfl,mul_nonneg nn ((Packet).ncKernel.survival_nonneg () _ _)⟩
    next h =>
      rw [sub_zero,mul_comm (releaseAt P a j t)]
      refine ⟨mul_nonneg nn (release_nn P a j _),mul_le_mul_of_nonneg_left ?_ nn⟩
      exact (sub_le_self _ ((Packet).ncKernel.survival_nonneg () (t+1) j)).trans
        ((antitone_nat_of_succ_le (f := fun r => (Packet).ncKernel.survival () r j)
          (fun r => (Packet).ncKernel.survival_antitone_step () r j)) (le_of_not_gt h))
  exact ⟨Finset.sum_nonneg fun b _ => (one b).1,Finset.sum_le_sum fun b _ => (one b).2⟩


theorem cohort_cost [Nonempty (Packet).NC] (hn : 2 ≤ n)
    {t : ℕ} (pos : 0 < releaseAt P a j t) :
    Summable (fun k => tick (i+k) * entryCount x y ν i P a j t k) ↔
      Summable (fun k => tick (i+k) * count ν i k) := by
  have remainder : Summable (fun k => tick (i+k) *
      (releaseAt P a j t * count ν i k - entryCount x y ν i P a j t k)) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (tick_pos _).le (missed_entry x y ν i P a j t k).1)
      (fun k => mul_le_mul_of_nonneg_left (missed_entry x y ν i P a j t k).2 (tick_pos _).le)
      (all_live_paid ν i P a hn j)
  constructor
  · intro h
    apply ((remainder.add h).div_const (releaseAt P a j t)).congr
    intro k
    rw [mul_sub,sub_add_cancel,mul_left_comm,mul_div_cancel_left₀ _ pos.ne']
  · intro h
    apply ((h.mul_left (releaseAt P a j t)).sub remainder).congr
    intro k
    rw [mul_left_comm (releaseAt P a j t),mul_sub,sub_sub_cancel]

theorem cohort_indicator {t k b : ℕ} (pos : 0 < releaseAt P a j t)
    (old : t < k-b) :
    entryRead x y ν i P a j t k b = 0 ↔ caught ν i b k := by
  rw [entry_exact x y ν i P a j,if_pos old,mul_eq_zero,or_iff_right pos.ne',live]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false one_ne_zero (by assumption)


theorem cohort_population (t k : ℕ) :
    entryCount x y ν i P a j t k =
      releaseAt P a j t * max 0 (count ν i k - ((t+1:ℕ):ℝ)) := by
  have equal (b : ℕ) (hb : b ∈ Finset.range (k+1)) :
      entryRead x y ν i P a j t k b =
        if b ∈ oldMarks ν i t k then releaseAt P a j t else 0 := by
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    simp only [entry_exact x y ν i P a j,oldMarks,Finset.mem_filter,free_iff,live]
    by_cases h : caught ν i b k <;> by_cases d : t < k-b <;> simp [h,d,le]
  have sub : (Finset.range (k+1)).filter (fun b => b ∈ oldMarks ν i t k) =
      oldMarks ν i t k := by
    ext b
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (free_iff.mp (Finset.mem_filter.mp h).1).1)
  rw [entryCount,Finset.sum_congr rfl equal,← Finset.sum_filter,sub,Finset.sum_const,
    nsmul_eq_mul,old_count,mul_comm]

theorem cohort_payment [Nonempty (Packet).NC] (hn : 2 ≤ n)
    {t : ℕ} (pos : 0 < releaseAt P a j t) :
    Summable (fun k => tick (i+k) * entryCount x y ν i P a j t k) ↔
      BddAbove (Set.range (ATG.price ν i)) := by
  rw [cohort_cost x y ν i P a j hn pos,price_count]

theorem unbounded_exit [Nonempty (Packet).NC] (hn : 2 ≤ n)
    (bad : ¬ BddAbove (Set.range (ATG.price ν i))) :
    ∃ t, 0 < releaseAt P a j t ∧
      ∀ B : ℝ, ∃ᶠ k in atTop, B < entryCount x y ν i P a j t k := by
  obtain ⟨t,pos⟩ := some_release P a j hn
  refine ⟨t,pos,fun B => ?_⟩
  by_contra h
  have cap := not_frequently.mp h
  apply bad
  apply (cohort_payment x y ν i P a j hn pos).mp
  apply Summable.of_norm_bounded_eventually ((ticks_sum i).mul_right B)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [cap] with k hk
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (tick_pos _)]
  have nn : 0 ≤ entryCount x y ν i P a j t k := by
    rw [cohort_population x y ν i P a j]
    exact mul_nonneg pos.le (le_max_left _ _)
  rw [abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (not_lt.mp hk) (tick_pos _).le

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.release_total
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.some_release
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.entry_exact
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.missed_entry
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.cohort_cost
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.cohort_indicator
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.cohort_population
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.cohort_payment
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.unbounded_exit
