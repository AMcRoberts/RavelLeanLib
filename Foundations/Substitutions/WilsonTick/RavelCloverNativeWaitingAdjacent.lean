import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingClash

/-! # The adjacent rows of the Wilson sweep

Keep the owner and its successor on different sides, exactly as in
UnmatchedDecay.match_soon. At a fixed tick their common translation
drops out, leaving at most two relative displacements. Retain the
occurrence in the second row rather than just the abstract tile.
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

namespace Adjacent
open PisotSpec.UnmatchedDecay

def jump (ell : Fin n → ℝ) (x y : Fin n) (j : ℕ) : ℤ :=
  ⌈((j+1:ℕ):ℝ)*ell y/ell x⌉ - ⌈(j:ℝ)*ell y/ell x⌉

theorem two_jumps (ell : Fin n → ℝ) (x y : Fin n) (j : ℕ) :
    let q := ⌈ell y / ell x⌉
    jump ell x y j = q ∨ jump ell x y j = q-1 := by
  let s := (j:ℝ)*ell y/ell x
  let r := ell y/ell x
  have e : ((j+1:ℕ):ℝ)*ell y/ell x = s+r := by
    unfold s r
    push_cast
    ring
  have hi : ⌈s+r⌉ ≤ ⌈s⌉ + ⌈r⌉ := by
    apply Int.ceil_le.mpr
    rw [Int.cast_add]
    exact add_le_add (Int.le_ceil s) (Int.le_ceil r)
  have lo : ⌈s⌉ + ⌈r⌉ < ⌈s+r⌉ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith only [Int.ceil_lt_add_one s,Int.ceil_lt_add_one r,Int.le_ceil (s+r)]
  unfold jump
  rw [e]
  change ⌈s+r⌉ - ⌈s⌉ = ⌈r⌉ ∨ ⌈s+r⌉ - ⌈s⌉ = ⌈r⌉ - 1
  omega

def offset (x y : Fin n) (q : ℤ) : Tile n :=
  (x,Pi.single y (1:ℤ) - Pi.single x q)

def types (ell : Fin n → ℝ) (x y : Fin n) : Finset (Tile n) :=
  {offset x y ⌈ell y/ell x⌉, offset x y (⌈ell y/ell x⌉ - 1)}

theorem normalize (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) :
    ResetBranching.shift (-(parentTile ell x y j t).2) (parentTile ell x y (j+1) t) =
      offset x y (jump ell x y j) := by
  refine Prod.ext rfl ?_
  funext c
  by_cases hx : c = x <;> by_cases hy : c = y <;>
    simp [ResetBranching.shift,parentTile,offset,jump,Pi.single_apply,hx,hy] <;> (try split_ifs) <;> ring

theorem relative_mem (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) :
    ResetBranching.shift (-(parentTile ell x y j t).2) (parentTile ell x y (j+1) t) ∈
      types ell x y := by
  rw [normalize]
  rcases two_jumps ell x y j with h|h <;> simp [types,h]

/-- Use the actual time intervals on both rows. This includes the
right endpoint convention and the horizon censoring of stop. -/
theorem placement (fit : radius i ≤ traceRadius) {t : ℕ}
    (h : (j,t) ∈ chargedSlots g slope m o i K a) :
    j+1 < K ∧ t ∈ occupied g slope m o i K a j ∧
      t ∈ occupied g slope m o i K a (j+1) := by
  obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp ((slot_iff _).mp h)
  have top := (stop_order (g := g) (slope := slope) (m := m) (o := o)
    (i := i) (a := a) (Finset.mem_range.mp mem)).2
  have later : j+1 < stop g slope m o i K a j := by
    by_contra! le
    exact hi.not_ge ((addr_anti _ _ le).trans lo)
  refine ⟨later.trans_le top, Finset.mem_Ico.mpr ⟨lo,hi.trans_le
    (addr_anti _ _ (Nat.le_succ j))⟩,?_⟩
  exact Finset.mem_Ico.mpr
    ⟨(addr_anti _ _ (stop_mono fit (Nat.le_succ j))).trans lo,hi⟩

/-- Return the common child to an occurrence of the other list.
The right row uses the actual successor's occupied interval, including
its own end cut rather than the end of the first row. -/
def rowAt (ell : Fin n → ℝ) (x y : Fin n) (g : GaugeGroup) (slope : ℝ)
    (m o : ℕ → ℕ) (i K : ℕ) (a : ℕ × ℕ) (t : ℕ) : Finset (Tile n) :=
  ((Finset.range K).filter (fun j => t ∈ occupied g slope m o i K a j)).image
    (fun j => parentTile ell x y j t)

/-- The infinite refinement is carried out inside the original adjacent
interval. At its two ends keep the missing guard ticks separate. -/
def guarded (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) : Finset (Tile n) :=
  {parentTile ell x y (j+1) (t-1),parentTile ell x y (j+1) t,
   parentTile ell x y (j+1) (t+1)}

theorem next_parent (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) :
    parentTile ell x y j (t+1) =
      ResetBranching.shift (Pi.single x 1) (parentTile ell x y j t) := by
  refine Prod.ext rfl ?_
  funext c
  by_cases h : c = x <;>
    simp [parentTile,ResetBranching.shift,Pi.single_apply,h] <;> ring

theorem consecutive_parent (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) :
    lft ell (parentTile ell x y j (t+1)) = rgt ell (parentTile ell x y j t) := by
  rw [next_parent,lft_shift,length_single]
  rfl

theorem guard_covers (lengths : sigma.LengthVec beta ell)
    (x y : Fin n) (j t : ℕ) (tp : 0 < t) {u : ℝ}
    (lo : lft ell (parentTile ell x y j t) ≤ u)
    (hi : u < rgt ell (parentTile ell x y j t)) :
    ∃ C ∈ guarded ell x y j t, lft ell C ≤ u ∧ u < rgt ell C := by
  let P := parentTile ell x y j t
  let Q := parentTile ell x y (j+1) t
  have lp : rgt ell P = lft ell P + ell x := rfl
  have lq : rgt ell Q = lft ell Q + ell x := rfl
  have p : lft ell P ≤ cutTime ell x t ∧ cutTime ell x t < rgt ell P :=
    parent_span lengths x y j t
  have q : lft ell Q ≤ cutTime ell x t ∧ cutTime ell x t < rgt ell Q :=
    parent_span lengths x y (j+1) t
  change lft ell P ≤ u at lo
  change u < rgt ell P at hi
  by_cases left : u < lft ell Q
  · let V := parentTile ell x y (j+1) (t-1)
    have r : lft ell Q = rgt ell V := by
      simpa only [Q,V,Nat.sub_add_cancel tp] using consecutive_parent ell x y (j+1) (t-1)
    have v : rgt ell V = lft ell V + ell x := rfl
    exact ⟨V,by simp [guarded,V],by linarith,by linarith⟩
  by_cases mid : u < rgt ell Q
  · exact ⟨Q,by simp [guarded,Q],le_of_not_gt left,mid⟩
  let V := parentTile ell x y (j+1) (t+1)
  have l : lft ell V = rgt ell Q := consecutive_parent ell x y (j+1) t
  have v : rgt ell V = lft ell V + ell x := rfl
  exact ⟨V,by simp [guarded,V],by linarith,by linarith⟩

/-- One bounded set of relative initial offsets for the whole sweep. -/
def offsets (ell : Fin n → ℝ) (x y : Fin n) : Finset (Tile n) :=
  types ell x y ∪ (types ell x y).image (ResetBranching.shift (Pi.single x 1)) ∪
    (types ell x y).image (ResetBranching.shift (-(Pi.single x 1)))

theorem offsets_cover (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) (tp : 0 < t)
    {C : Tile n} (hC : C ∈ guarded ell x y j t) :
    ResetBranching.shift (-(parentTile ell x y j t).2) C ∈ offsets ell x y := by
  let v := -(parentTile ell x y j t).2
  let Q := parentTile ell x y (j+1) t
  have q : ResetBranching.shift v Q ∈ types ell x y := relative_mem _ _ _ _ _
  have eq (u : Fin n → ℤ) : ResetBranching.shift u (ResetBranching.shift v Q) =
      ResetBranching.shift v (ResetBranching.shift u Q) := by
    simp only [ResetBranching.shift]; congr 1; abel
  simp only [guarded,Finset.mem_insert,Finset.mem_singleton] at hC
  rcases hC with rfl|rfl|rfl
  · have back : ResetBranching.shift (-(Pi.single x 1)) Q =
        parentTile ell x y (j+1) (t-1) := by
      have h : Q = ResetBranching.shift (Pi.single x 1) (parentTile ell x y (j+1) (t-1)) := by
        simpa only [Q,Nat.sub_add_cancel tp] using next_parent ell x y (j+1) (t-1)
      rw [h]
      simp [ResetBranching.shift]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_,q,(eq _).trans (congrArg (ResetBranching.shift v) back)⟩)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ q)
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨_,q,(eq _).trans
      (congrArg (ResetBranching.shift v) (next_parent ell x y (j+1) t).symm)⟩

/-- The guards are genuine occurrences. Except for the two endpoints
of the partner's interval both guard ticks use the original row. -/
theorem guards_on_row (fit : radius i ≤ traceRadius) {t : ℕ}
    (h : (j,t) ∈ chargedSlots g slope m o i K a)
    (inside : ∀ u, t-1 ≤ u → u ≤ t+1 →
      u ∈ occupied g slope m o i K a (j+1))
    (ell : Fin n → ℝ) (x y : Fin n) :
    guarded ell x y j t ⊆
      (rowAt ell x y g slope m o i K a (t-1) ∪ rowAt ell x y g slope m o i K a t) ∪
        rowAt ell x y g slope m o i K a (t+1) := by
  obtain ⟨lt,_,pair⟩ := placement fit h
  have atTick (u : ℕ) (hu : u ∈ occupied g slope m o i K a (j+1)) :
      parentTile ell x y (j+1) u ∈ rowAt ell x y g slope m o i K a u :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,hu⟩)
  intro Q hQ
  simp only [guarded,Finset.mem_insert,Finset.mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (atTick _ (inside _ le_rfl (by omega))))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (atTick _ pair))
  · exact Finset.mem_union_right _ (atTick _ (inside _ (by omega) le_rfl))

/-- For each birth there are at most two guard exceptions on the
original grid. The interval may be empty or a singleton. -/
def guardEnds (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) : Finset ℕ :=
  {addr (m a.2) i (stop g slope m o i K a (j+1)),addr (m a.2) i (j+1)-1}

theorem interior (fit : radius i ≤ traceRadius) {t : ℕ}
    (h : (j,t) ∈ chargedSlots g slope m o i K a)
    (off : t ∉ guardEnds g slope m o i K a j) :
    0 < t ∧ ∀ u, t-1 ≤ u → u ≤ t+1 →
      u ∈ occupied g slope m o i K a (j+1) := by
  have z := (placement fit h).2.2
  change t ∈ Finset.Ico (addr (m a.2) i (stop g slope m o i K a (j+1)))
    (addr (m a.2) i (j+1)) at z
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp z
  simp only [guardEnds,Finset.mem_insert,Finset.mem_singleton] at off
  refine ⟨by omega,?_⟩
  intro u l r
  change u ∈ Finset.Ico (addr (m a.2) i (stop g slope m o i K a (j+1)))
    (addr (m a.2) i (j+1))
  exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩

theorem boundary_count (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :
    ((chargedSlots g slope m o i K a).filter
      (fun z => z.2 ∈ guardEnds g slope m o i K a z.1)).card ≤ 2*K := by
  let U := fun j => (guardEnds g slope m o i K a j).image fun t => (j,t)
  have sub : (chargedSlots g slope m o i K a).filter
      (fun z => z.2 ∈ guardEnds g slope m o i K a z.1) ⊆
      (Finset.range K).biUnion U := by
    intro z hz
    obtain ⟨orig,t⟩ := Finset.mem_filter.mp hz
    have jmem := (Finset.mem_filter.mp ((slot_iff z).mp orig)).1
    exact Finset.mem_biUnion.mpr ⟨z.1,jmem,Finset.mem_image.mpr ⟨z.2,t,rfl⟩⟩
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_biUnion_le).trans
  have each (j : ℕ) (_ : j ∈ Finset.range K) : (U j).card ≤ 2 := by
    apply Finset.card_image_le.trans
    unfold guardEnds
    exact (Finset.card_insert_le _ _).trans (by simp)
  simpa [Nat.mul_comm] using Finset.sum_le_sum each

end Adjacent
end Capacity
end Conditioned
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
