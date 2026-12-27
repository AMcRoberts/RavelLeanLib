import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingConditioned

/-! # Descendant multiplicity on a conditioned Wilson row

Follow ResetBranching.tiles_distinct and cfg_card at each time cut.
The domain of the counting map is the original occurrence set.
The target is the recentered descendant, tagged by that cut.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested)
open Bands.Wordwise
open UV.Recut UV.Recut.SpectralBalance
open Passage
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i K j b k : ℕ} {a : ℕ × ℕ}

namespace Conditioned

section Capacity
open PisotSpec
open PisotSpec.ResetBranching
open PisotSpec.ForkPersistence PisotSpec.ForkItinerary
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero


variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}
  {R : Fin n → Fin n → Prop}

def currentParents (ell : Fin n → ℝ) (x y : Fin n)
    (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ)
    (a : ℕ × ℕ) (t : ℕ) : Finset (Tile n) :=
  (marksAt g slope m o i K a t).image (fun j => parentTile ell x y j t)

/-- The right endpoint is supplied by the actual parents over the
cut. The free condition ranges over all subsequent refinements. -/
def freeCut (sigma : PisotSpec.Subst n) (beta : ℝ) (ell : Fin n → ℝ) (x y : Fin n)
    (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ)
    (a : ℕ × ℕ) (t : ℕ) :=
  ∃ hi, Family sigma beta ell (fun l r => l = r) (cutTime ell x t) hi
    (currentParents ell x y g slope m o i K a t)

theorem common_room (lengths : sigma.LengthVec beta ell) (x y : Fin n)
    (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ)
    (a : ℕ × ℕ) (t : ℕ) :
    ∃ hi, cutTime ell x t < hi ∧
      ∀ P ∈ currentParents ell x y g slope m o i K a t,
        lft ell P ≤ cutTime ell x t ∧ hi ≤ rgt ell P := by
  let T := currentParents ell x y g slope m o i K a t
  let lo := cutTime ell x t
  have room (P) (h : P ∈ T) : lft ell P ≤ lo ∧ lo < rgt ell P := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact parent_span lengths x y j t
  obtain ⟨lt,_,all⟩ := UnmatchedDecay.rgt_pos_gap ell T lo (lo+1)
    (lt_add_one _) (fun P h => (room P h).2)
  exact ⟨UnmatchedDecay.gapPt ell T (lo+1),lt,fun P h => ⟨(room P h).1,all P h⟩⟩

/-- Apply the Pisot distinctness theorem to the common descendant
before shifting its address. -/
theorem distinct_at_cut {x y : Fin n} (ne : x ≠ y)
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {t d l : ℕ} (cutFree : freeCut sigma beta ell x y g slope m o i K a t)
    (hj : j ∈ marksAt g slope m o i K a t)
    (hl : l ∈ marksAt g slope m o i K a t)
    (eq : childAtCut sigma ell beta x y d j t =
      childAtCut sigma ell beta x y d l t) :
    j = l := by
  obtain ⟨hi,F⟩ := cutFree
  have hb := zero_lt_one.trans expands
  obtain ⟨p,left,right⟩ := child_spec lengths hb x y d j t
  have q := (child_spec lengths hb x y d l t).1
  rw [← eq] at q
  have high := mul_lt_mul_of_pos_left F.room (pow_pos hb d)
  have P : parentTile ell x y j t ∈ currentParents ell x y g slope m o i K a t :=
    Finset.mem_image_of_mem _ hj
  have Q : parentTile ell x y l t ∈ currentParents ell x y g slope m o i K a t :=
    Finset.mem_image_of_mem _ hl
  apply parent_inj (ell := ell) ne t
  exact tiles_distinct lengths expands (fun _ => rfl) F le_rfl high P Q p q left right

theorem conditioned_injection {x y : Fin n} (ne : x ≠ y)
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (cutFree : ∀ t < m a.2+2, freeCut sigma beta ell x y g slope m o i K a t)
    (fit : radius i ≤ traceRadius) (d : ℕ) :
    Set.InjOn (recentered sigma ell beta x y d g slope m o i K a)
      ↑(chargedSlots g slope m o i K a) := by
  rintro ⟨j,t⟩ hj ⟨l,u⟩ hl eq
  have both := recentered_eq_iff.mp eq
  have same : t = u := both.1
  subst u
  have h := distinct_at_cut ne lengths expands (cutFree t (time_inside fit hj))
    ((slot_iff _).mp hj) ((slot_iff _).mp hl) both.2
  exact Prod.ext h rfl

/-- This is the erase step for the complete slot ledger. Injectivity
is proved on the domain of slots, before the sum over the images. -/
theorem no_additional {x y : Fin n} (ne : x ≠ y)
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (cutFree : ∀ t < m a.2+2, freeCut sigma beta ell x y g slope m o i K a t)
    (fit : radius i ≤ traceRadius) (d : ℕ) :
    additional (chargedSlots g slope m o i K a)
      (recentered sigma ell beta x y d g slope m o i K a) = 0 := by
  have e := image_plus_additional (chargedSlots g slope m o i K a)
    (recentered sigma ell beta x y d g slope m o i K a)
  rw [Finset.card_image_of_injOn (conditioned_injection ne lengths expands cutFree fit d)] at e
  omega

/-- Two successive marks both own the entire intervening address
interval if the first mark survives both comparisons. -/
theorem two_owners (fit : radius i ≤ traceRadius) (long : j+2 < K)
    (resolved : addr (m a.2) i (j+3) < addr (m a.2) i (j+2))
    (miss : ¬ Passage.Hit g slope m o i a j (j+2)) :
    let t := addr (m a.2) i (j+3)
    j ∈ marksAt g slope m o i K a t ∧ j+1 ∈ marksAt g slope m o i K a t := by
  intro t
  have delayed : j+3 ≤ stop g slope m o i K a j := (active_iff long).mp miss
  have later := delayed.trans (stop_mono fit (Nat.le_succ j))
  constructor
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩
    · exact addr_anti _ _ delayed
    · exact resolved.trans_le (addr_anti _ _ (Nat.le_succ _))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      addr_anti _ _ later,resolved⟩

/-- All the actual multiplicities beyond one representative per
time cut. This counts even the last, possibly truncated, class. -/
def copies (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ t ∈ Finset.range (m a.2+2), ((marksAt g slope m o i K a t).card - 1)

theorem one_representative (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    copies g slope m o i K a ≤ charges g slope m o i K a ∧
    charges g slope m o i K a ≤ copies g slope m o i K a + (m a.2+2) := by
  rw [conditioned_count g slope m o fit]
  unfold copies
  constructor
  · exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
  · have e : (∑ _t ∈ Finset.range (m a.2+2), (1:ℕ)) = m a.2+2 := by simp
    conv_rhs => rhs; rw [← e]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => by omega

end Capacity
end Conditioned
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
