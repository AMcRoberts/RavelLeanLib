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
    simp [ResetBranching.shift,parentTile,offset,jump,Pi.single_apply,hx,hy] <;> ring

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

/-- The common cut is inside both parents. Apply the lattice form of
NoRealTrap on this interval, independently of the location of the tick. -/
theorem meet (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y)
    (j t : ℕ) :
    ∃ d A, Below sigma d (parentTile ell x y j t) A ∧
      Below sigma d (parentTile ell x y (j+1) t) A := by
  classical
  let P := parentTile ell x y j t
  let Q := parentTile ell x y (j+1) t
  let lo := cutTime ell x t
  let hi := min (rgt ell P) (rgt ell Q)
  have p : lft ell P ≤ lo ∧ lo < rgt ell P := parent_span lengths x y j t
  have q : lft ell Q ≤ lo ∧ lo < rgt ell Q := parent_span lengths x y (j+1) t
  have diff : P ≠ Q := fun e => (Nat.lt_succ_self j).ne (parent_inj ne t e)
  by_contra! none
  apply LatticeNoTrap.no_pair_family hn pisot irr lengths diff
  refine ⟨lt_min p.2 q.2,?_,?_⟩
  · intro Z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨p.1,min_le_left _ _⟩
    · exact ⟨q.1,min_le_right _ _⟩
  · intro Z hz V hv zv d A B hA hB _ _ same label
    have e : A = B := Prod.ext label same
    subst B
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz hv
    rcases hz with rfl|rfl <;> rcases hv with rfl|rfl
    · exact zv rfl
    · exact none d A hA hB
    · exact none d A hB hA
    · exact zv rfl

/-- The same fixed depth for every mark, tick, grid, and horizon.
The maximum is taken over the two normalized offsets before any of
those indices are supplied. -/
theorem match_soon (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y) :
    ∃ D, ∀ j t : ℕ, ∃ A, Below sigma D (parentTile ell x y j t) A ∧
      Below sigma D (parentTile ell x y (j+1) t) A := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨D,short⟩ := uniform_depth sigma (types ell x y)
  refine ⟨D,?_⟩
  intro j t
  let P := parentTile ell x y j t
  let Q := parentTile ell x y (j+1) t
  let C := ResetBranching.shift (-P.2) Q
  have self : ResetBranching.shift (-P.2) P = (P.1,0) := by simp [ResetBranching.shift]
  have inside : ({C} : Finset (Tile n)) ⊆ types ell x y := by
    exact Finset.singleton_subset_iff.mpr (relative_mem ell x y j t)
  obtain ⟨m,B,left,right⟩ := meet hn pisot irr lengths ne j t
  have zero : Below sigma m (P.1,0) (ResetBranching.shift ((sigma.mat^m) *ᵥ (-P.2)) B) := by
    rw [← self]
    exact below_shift (-P.2) left
  obtain ⟨d,dk,A,hA,C',hc,hC⟩ := short P.1 {C} inside
    ⟨m,_,zero,C,Finset.mem_singleton_self C,below_shift (-P.2) right⟩
  obtain rfl := Finset.mem_singleton.mp hc
  let E := ResetBranching.shift ((sigma.mat^d) *ᵥ P.2) A
  have p : Below sigma d P E := by
    have a := below_shift P.2 hA
    rw [show ResetBranching.shift P.2 (P.1,0) = P by simp [ResetBranching.shift]] at a
    exact a
  have q : Below sigma d Q E := by
    have a := below_shift P.2 hC
    rw [show ResetBranching.shift P.2 C = Q by simp [C,ResetBranching.shift]] at a
    exact a
  obtain ⟨B',next⟩ := below_some lengths hb (D-d) E
  have extend (V : Tile n) (v : Below sigma d V E) : Below sigma D V B' := by
    have result := below_trans v next
    rwa [Nat.add_sub_of_le dk] at result
  exact ⟨B',extend P p,extend Q q⟩

/-- Return the common child to an occurrence of the other list.
The right row uses the actual successor's occupied interval, including
its own end cut rather than the end of the first row. -/
def rowAt (ell : Fin n → ℝ) (x y : Fin n) (g : GaugeGroup) (slope : ℝ)
    (m o : ℕ → ℕ) (i K : ℕ) (a : ℕ × ℕ) (t : ℕ) : Finset (Tile n) :=
  ((Finset.range K).filter (fun j => t ∈ occupied g slope m o i K a j)).image
    (fun j => parentTile ell x y j t)

theorem return_to_row (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y) :
    ∃ d, ∀ (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
      (i : ℕ), radius i ≤ traceRadius → ∀ K a, ∀ z ∈ chargedSlots g slope m o i K a,
        ∃ A, Below sigma d (parentTile ell x y z.1 z.2) A ∧
          Below sigma d (parentTile ell x y (z.1+1) z.2) A ∧
          A ∈ D sigma d ((rowAt ell x y g slope m o i K a z.2).erase
            (parentTile ell x y z.1 z.2)) := by
  classical
  obtain ⟨d,cover⟩ := match_soon hn pisot irr lengths ne
  refine ⟨d,?_⟩
  intro g slope m o i fit K a z hz
  rcases z with ⟨j,t⟩
  obtain ⟨next,_,other⟩ := placement fit hz
  obtain ⟨A,p,q⟩ := cover j t
  refine ⟨A,p,q,(UnmatchedDecay.mem_D).mpr ⟨parentTile ell x y (j+1) t,?_,q⟩⟩
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr next,other⟩)⟩
  exact fun e => (Nat.ne_of_gt (Nat.lt_succ_self j)) (parent_inj ne t e)

def remaining (sigma : PisotSpec.Subst n) (d : ℕ) (ell : Fin n → ℝ) (x y : Fin n)
    (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ)
    (a : ℕ × ℕ) (z : ℕ × ℕ) :=
  let P := parentTile ell x y z.1 z.2
  desc sigma d P \ D sigma d ((rowAt ell x y g slope m o i K a z.2).erase P)

def survivorMass (sigma : PisotSpec.Subst n) (beta : ℝ) (d : ℕ) (ell : Fin n → ℝ)
    (x y : Fin n) (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ)
    (a : ℕ × ℕ) :=
  ∑ z ∈ chargedSlots g slope m o i K a,
    (∑ B ∈ remaining sigma d ell x y g slope m o i K a z, ell B.1) /
      (beta^d * ell x)

/-- The one-sided loss estimate of UnmatchedDecay.unmatched_small.
The outside sum is over original occurrence pairs. No injection of a
set of marks into the set of distinct descendant labels is used. -/
theorem first_loss (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y) :
    ∃ (d : ℕ) (q : ℝ), 0 ≤ q ∧ q < 1 ∧
      ∀ (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
      (i : ℕ), radius i ≤ traceRadius → ∀ K a,
      survivorMass sigma beta d ell x y g slope m o i K a ≤
        q * (charges g slope m o i K a : ℝ) := by
  classical
  obtain ⟨d,payment⟩ := return_to_row hn pisot irr lengths ne
  obtain ⟨l,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell
    ⟨x,Finset.mem_univ _⟩
  have hb := zero_lt_one.trans pisot.2.1
  let V := beta^d * ell x
  have vp : 0 < V := mul_pos (pow_pos hb _) (lengths.1 _)
  let q := 1 - ell l / V
  have lp := lengths.1 l
  have upper : ell l ≤ V :=
    (least _ (Finset.mem_univ x)).trans
      (le_mul_of_one_le_left (lengths.1 x).le (one_le_pow₀ pisot.2.1.le))
  refine ⟨d,q,sub_nonneg.mpr ((div_le_one vp).mpr upper),
    sub_lt_self _ (div_pos lp vp),?_⟩
  intro g slope m o i fit K a
  let T := chargedSlots g slope m o i K a
  have single (z : ℕ × ℕ) (hz : z ∈ T) :
      (∑ B ∈ remaining sigma d ell x y g slope m o i K a z, ell B.1) / V ≤ q := by
    let P := parentTile ell x y z.1 z.2
    obtain ⟨A,left,_,right⟩ := payment g slope m o i fit K a z hz
    have sub : remaining sigma d ell x y g slope m o i K a z ⊆
        (desc sigma d P).erase A := by
      intro B hB
      obtain ⟨b,unmatched⟩ := Finset.mem_sdiff.mp hB
      exact Finset.mem_erase.mpr ⟨fun e => unmatched (e.symm ▸ right),b⟩
    have less := Finset.sum_le_sum_of_subset_of_nonneg (f := fun B : Tile n => ell B.1)
      sub (fun B _ _ => (lengths.1 B.1).le)
    have e := Finset.add_sum_erase (desc sigma d P) (fun B => ell B.1)
      ((mem_desc _ _ _).mpr left)
    rw [desc_len lengths] at e
    change ell A.1 + _ = V at e
    rw [div_le_iff₀ vp]
    unfold q
    rw [sub_mul,one_mul,div_mul_cancel₀ _ vp.ne']
    linarith only [less,e,least A.1 (Finset.mem_univ _)]
  apply (Finset.sum_le_sum single).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold T
  rw [slot_count g slope m o fit,mul_comm]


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

/-- Lift a geometric overlap through the offset-agnostic Pisot theorem.
Neither parent has to be the first letter of a substituted word. -/
theorem meet_at (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {P Q : Tile n}
    (lo : lft ell Q ≤ lft ell P) (hi : lft ell P < rgt ell Q) :
    ∃ d A, Below sigma d P A ∧ Below sigma d Q A := by
  classical
  by_cases h : P = Q
  · subst Q
    exact ⟨0,P,below_refl sigma P,below_refl sigma P⟩
  by_contra! none
  apply LatticeNoTrap.no_pair_family hn pisot irr lengths h
  refine ⟨lt_min (lft_lt_rgt lengths P) hi,?_,?_⟩
  · intro U hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact ⟨le_rfl,min_le_left _ _⟩
    · obtain rfl := Finset.mem_singleton.mp hu
      exact ⟨lo,min_le_right _ _⟩
  · intro U hu V hv diff d A B u v _ _ same label
    have e : A = B := Prod.ext label same
    subst B
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact diff rfl
    · exact none d A u v
    · exact none d A v u
    · exact diff rfl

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

/-- First inflate the two actual parents, then subtract their
translated starts. The depth is uniform over all grid sizes since
only the bounded initial offset is inflated. -/
theorem refined_types (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ U : Finset (Tile n), ∀ j t : ℕ, 0 < t → ∀ k : ℕ, ∀ P Q : Tile n,
      Below sigma k (parentTile ell x y j t) P → Q ∈ D sigma k (guarded ell x y j t) →
      lft ell Q ≤ lft ell P → lft ell P < rgt ell Q →
      ResetBranching.shift (-P.2) Q ∈ U := by
  classical
  obtain ⟨I,fI,H,B,bp,cutB,decay,fin,_,_⟩ := contracted_data sigma x hn pisot irr lengths
  let roof := ∑ c : Fin n, ell c
  have cap (c : Fin n) : ell c ≤ roof :=
    Finset.single_le_sum (fun d _ => (lengths.1 d).le) (Finset.mem_univ _)
  let O := offsets ell x y
  choose M small using decay
  let r (C : Tile n) := ∑ h ∈ Finset.range (M C.2), ‖H ((sigma.mat^h) *ᵥ C.2)‖
  let L := 1 + ∑ C ∈ O, r C
  have bound (C : Tile n) (hc : C ∈ O) (k : ℕ) :
      ‖H ((sigma.mat^k) *ᵥ C.2)‖ ≤ L := by
    have nn (V : Tile n) (_ : V ∈ O) : 0 ≤ r V :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rcases le_or_gt (M C.2) k with h|h
    · exact (small _ _ h).trans (le_add_of_nonneg_right (Finset.sum_nonneg nn))
    have a : ‖H ((sigma.mat^k) *ᵥ C.2)‖ ≤ r C :=
      Finset.single_le_sum (f := fun h => ‖H ((sigma.mat^h) *ᵥ C.2)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr h)
    exact (a.trans (Finset.single_le_sum nn hc)).trans (le_add_of_nonneg_left zero_le_one)
  let U := Finset.univ ×ˢ (fin roof (L+B+B)).toFinset
  refine ⟨U,?_⟩
  intro j t tp k P Q p hq lo hi
  obtain ⟨C,hc,q⟩ := mem_D.mp hq
  let V := parentTile ell x y j t
  let v := -V.2
  let P' := ResetBranching.shift ((sigma.mat^k) *ᵥ v) P
  let Q' := ResetBranching.shift ((sigma.mat^k) *ᵥ v) Q
  have p' : Below sigma k (V.1,0) P' := by
    have h := below_shift v p
    simpa [P',v,V,ResetBranching.shift] using h
  have q' : Below sigma k (ResetBranching.shift v C) Q' := below_shift v q
  have sp : ‖H P'.2‖ ≤ B := by
    obtain ⟨s,hs,e⟩ := p'
    rw [e]
    simpa using cutB k V.1 s
  have sq : ‖H Q'.2‖ ≤ L+B := by
    obtain ⟨s,hs,e⟩ := q'
    rw [e]
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (bound _ (offsets_cover ell x y j t tp hc) k) (cutB _ _ _))
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
  rw [Set.Finite.mem_toFinset]
  have e : (ResetBranching.shift (-P.2) Q).2 = Q'.2 - P'.2 := by
    simp only [Q',P',ResetBranching.shift]; abel
  constructor
  · change |observedLength ell (Q.2 + -P.2)| ≤ roof
    rw [← sub_eq_add_neg,length_sub,abs_le]
    unfold lft rgt at lo hi
    constructor <;> linarith [cap Q.1,Finset.sum_nonneg (s := Finset.univ)
      (f := ell) (fun c _ => (lengths.1 c).le)]
  · rw [e,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add sq sp)

theorem block_match (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ L : ℕ, 0 < L ∧ ∀ j t : ℕ, 0 < t → ∀ k T,
      T ∈ D sigma k {parentTile ell x y j t} →
      ∃ A, Below sigma L T A ∧ A ∈ D sigma (k+L) (guarded ell x y j t) := by
  classical
  obtain ⟨U,finite⟩ := refined_types x y hn pisot irr lengths
  obtain ⟨L,bound⟩ := uniform_depth sigma U
  have hb := zero_lt_one.trans pisot.2.1
  refine ⟨L+1,Nat.succ_pos _,?_⟩
  intro j t tp k T hT
  have pk := pow_pos hb k
  obtain ⟨P,hP,pt⟩ := mem_D.mp hT
  obtain rfl := Finset.mem_singleton.mp hP
  obtain ⟨low,high⟩ := below_inside lengths pt
  obtain ⟨Q,hQ,qlo,qhi⟩ := guard_covers lengths x y j t tp
    (u := lft ell T / beta^k) (by rw [le_div_iff₀ pk]; linarith)
    (by rw [div_lt_iff₀ pk]; linarith [lft_lt_rgt lengths T])
  obtain ⟨C,qc,cl,ch⟩ := below_exists (m := k) (P := Q) (t := lft ell T) lengths
    (by rw [le_div_iff₀ pk] at qlo; linarith)
    (by rw [div_lt_iff₀ pk] at qhi; linarith)
  let C' := ResetBranching.shift (-T.2) C
  have mem : C' ∈ U := finite j t tp k T C pt (mem_D.mpr ⟨Q,hQ,qc⟩) cl ch
  obtain ⟨s,B,p,q⟩ := meet_at hn pisot irr lengths cl ch
  have self : ResetBranching.shift (-T.2) T = (T.1,0) := by simp [ResetBranching.shift]
  obtain ⟨d,le,A,pa,C₀,member,ca⟩ := bound T.1 {C'} (Finset.singleton_subset_iff.mpr mem)
    ⟨s,ResetBranching.shift ((sigma.mat^s) *ᵥ (-T.2)) B,
      by rw [← self]; exact below_shift (-T.2) p,
      C',Finset.mem_singleton_self C',below_shift (-T.2) q⟩
  obtain rfl := Finset.mem_singleton.mp member
  let E := ResetBranching.shift ((sigma.mat^d) *ᵥ T.2) A
  have TE : Below sigma d T E := by
    have e := below_shift T.2 pa
    rw [show ResetBranching.shift T.2 (T.1,0) = T by simp [ResetBranching.shift]] at e
    exact e
  have CE : Below sigma d C E := by
    have e := below_shift T.2 ca
    rw [show ResetBranching.shift T.2 C' = C by simp [C',ResetBranching.shift]] at e
    exact e
  obtain ⟨A',endStep⟩ := below_some lengths hb (L+1-d) E
  refine ⟨A',?_,mem_D.mpr ⟨Q,hQ,?_⟩⟩
  · have h := below_trans TE endStep
    rwa [show d+(L+1-d) = L+1 by omega] at h
  · have h := below_trans qc (below_trans CE endStep)
    rwa [show d+(L+1-d) = L+1 by omega] at h

open scoped Classical in
def residualLength (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ)
    (x y : Fin n) (j t k : ℕ) :=
  ∑ A ∈ D sigma k {parentTile ell x y j t} \ D sigma k (guarded ell x y j t), ell A.1

def residualFraction (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (j t k : ℕ) :=
  residualLength sigma ell x y j t k / (beta^k * ell x)


/-- The geometrical loss is independent of the occupied tick. -/
theorem normalized_drop (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ K : ℕ, 0 < K ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ j t : ℕ, 0 < t →
      let f := residualFraction sigma ell beta x y j t
      (∀ k, 0 ≤ f k) ∧ (∀ k, f k ≤ 1) ∧ (∀ k, f (k+K) ≤ q * f k) := by
  classical
  obtain ⟨K,kp,soon⟩ := block_match x y hn pisot irr lengths
  have hb := zero_lt_one.trans pisot.2.1
  have pos := lengths.1
  obtain ⟨a₁,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell
    ⟨x,Finset.mem_univ _⟩
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (pos x).trans_le (cap _)
  have μ0 := pos a₁
  let δ := ell a₁ / roof
  have δ0 : 0 < δ := div_pos μ0 roof0
  let q := 1 - δ / beta^K
  have pK := pow_pos hb K
  have q0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one pK).mpr
    (((div_le_one roof0).mpr (cap a₁)).trans (one_le_pow₀ pisot.2.1.le)))
  refine ⟨K,kp,q,q0,sub_lt_self _ (div_pos δ0 pK),?_⟩
  intro j t tp f
  let L₁ : Finset (Tile n) := {parentTile ell x y j t}
  let L₂ := guarded ell x y j t
  let N : ℕ → Finset (Tile n) := fun k => D sigma k L₁ \ D sigma k L₂
  let u : ℕ → ℝ := fun k => ∑ A ∈ N k, ell A.1
  have u0 (k) : 0 ≤ u k := Finset.sum_nonneg fun A _ => (pos A.1).le
  -- parents of unmatched tiles are unmatched
  have parent (k j : ℕ) (A : Tile n) (hA : A ∈ N (k+j)) : ∃ T ∈ N k, A ∈ desc sigma j T := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨Q,hQ,q⟩ := mem_D.mp h₁
    obtain ⟨T,t₁,t₂⟩ := below_split lengths hb q
    refine ⟨T,Finset.mem_sdiff.mpr ⟨mem_D.mpr ⟨Q,hQ,t₁⟩,fun h => h₂ ?_⟩,(mem_desc _ _ _).mpr t₂⟩
    obtain ⟨Q',hQ',q'⟩ := mem_D.mp h
    exact mem_D.mpr ⟨Q',hQ',below_trans q' t₂⟩
  have grow (k j : ℕ) : u (k+j) ≤ beta^j * u k := by
    have sub : N (k+j) ⊆ (N k).biUnion (desc sigma j) := fun A hA => by
      obtain ⟨T,hT,h⟩ := parent k j A hA
      exact Finset.mem_biUnion.mpr ⟨T,hT,h⟩
    calc u (k+j) ≤ ∑ A ∈ (N k).biUnion (desc sigma j), ell A.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun A _ _ => (pos A.1).le
      _ ≤ ∑ T ∈ N k, ∑ A ∈ desc sigma j T, ell A.1 := sum_biUnion_le _ _ _ fun A => (pos A.1).le
      _ = beta^j * u k := by
          simp only [desc_len lengths]
          rw [Finset.mul_sum]
  have loss (k : ℕ) : u (k+K) ≤ (beta^K - δ) * u k := by
    choose! A hA₁ hA₂ using fun T (hT : T ∈ N k) =>
      soon j t tp k T (Finset.mem_sdiff.mp hT).1
    have sub : N (k+K) ⊆ (N k).biUnion fun T => (desc sigma K T).erase (A T) := fun B hB => by
      obtain ⟨T,hT,h⟩ := parent k K B hB
      refine Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_erase.mpr ⟨?_,h⟩⟩
      rintro rfl
      exact (Finset.mem_sdiff.mp hB).2 (hA₂ T hT)
    calc u (k+K) ≤ ∑ B ∈ (N k).biUnion fun T => (desc sigma K T).erase (A T), ell B.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun B _ _ => (pos B.1).le
      _ ≤ ∑ T ∈ N k, ∑ B ∈ (desc sigma K T).erase (A T), ell B.1 := sum_biUnion_le _ _ _ fun B => (pos B.1).le
      _ ≤ ∑ T ∈ N k, (beta^K - δ) * ell T.1 := by
          refine Finset.sum_le_sum fun T hT => ?_
          have e := Finset.add_sum_erase (desc sigma K T) (fun B => ell B.1) ((mem_desc _ _ _).mpr (hA₁ T hT))
          rw [desc_len lengths] at e
          have l := least (A T).1 (Finset.mem_univ _)
          have r : δ * ell T.1 ≤ ell a₁ := by
            simp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ roof0]
            exact mul_le_mul_of_nonneg_left (cap _) μ0.le
          linarith
      _ = _ := by rw [← Finset.mul_sum]

  have whole : u 0 ≤ ell x := by
    have sub : N 0 ⊆ desc sigma 0 (parentTile ell x y j t) := by
      intro A hA
      obtain ⟨P,hP,b⟩ := mem_D.mp (Finset.mem_sdiff.mp hA).1
      obtain rfl := Finset.mem_singleton.mp hP
      exact (mem_desc _ _ _).mpr b
    apply (Finset.sum_le_sum_of_subset_of_nonneg (f := fun A : Tile n => ell A.1)
      sub (fun A _ _ => (pos A.1).le)).trans
    rw [desc_len lengths,pow_zero,one_mul]
    exact le_rfl
  have pp (k : ℕ) := mul_pos (pow_pos hb k) (pos x)
  refine ⟨fun k => div_nonneg (u0 k) (pp k).le,?_,?_⟩
  · intro k
    apply (div_le_one (pp k)).mpr
    have g := grow 0 k
    rw [zero_add] at g
    exact g.trans (mul_le_mul_of_nonneg_left whole (pow_pos hb _).le)
  · intro k
    change u (k+K) / (beta^(k+K)*ell x) ≤ q * (u k / (beta^k*ell x))
    apply (div_le_iff₀ (pp _)).mpr
    apply (loss k).trans
    apply le_of_eq
    unfold q
    rw [pow_add]
    have h := pos x
    field_simp
    ring

/-- Sum every refinement level, not only the subsequence of block endpoints. -/
theorem normalized_summable (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ B : ℝ, ∀ j t : ℕ, 0 < t →
      Summable (residualFraction sigma ell beta x y j t) ∧
      (∑' k, residualFraction sigma ell beta x y j t k) ≤ B := by
  obtain ⟨d,dp,q,qn,lt,step⟩ := normalized_drop x y hn pisot irr lengths
  refine ⟨(d:ℝ)/(1-q),?_⟩
  intro j t tp
  let f := residualFraction sigma ell beta x y j t
  obtain ⟨nn,one,loss⟩ := step j t tp
  have bound (N : ℕ) : ∑ k ∈ Finset.range N, f k ≤ (d:ℝ)/(1-q) := by
    have shifted := Finset.sum_le_sum (s := Finset.range N) (fun k _ => loss k)
    change ∑ k ∈ Finset.range N, f (k+d) ≤ ∑ k ∈ Finset.range N, q*f k at shifted
    rw [← Finset.mul_sum] at shifted
    have tel := Foundations.Spectral.UnifiedCarrierGap.discrete_collar_identity f d 0 N
    simp only [zero_add,Finset.sum_sub_distrib] at tel
    have start : ∑ k ∈ Finset.range d, f k ≤ (d:ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range d)
        (fun k _ => show f k ≤ 1 from one k)
    have tail : 0 ≤ ∑ k ∈ Finset.range d, f (N+k) :=
      Finset.sum_nonneg fun k _ => nn _
    apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
    linarith only [shifted,tel,start,tail]
  have pay : Summable f := summable_of_sum_range_le nn bound
  exact ⟨pay,le_of_tendsto pay.hasSum.tendsto_sum_nat (Eventually.of_forall bound)⟩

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

/- The following diagonal is an auxiliary substitution series. No
identification of its depth with the time of a Wilson first passage
is used in the native series below. -/
namespace RefinementDiagonal

/-- Sum over the full triangular array of births and subsequent
refinements. Each birth is priced at its own reciprocal-grid step.
The kernel is the surviving fraction at its actual age. -/
def ageCharge (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (i : ℕ) (time : ℕ → ℕ) (j k : ℕ) :=
  if j ≤ k then tick (i+k) * residualFraction sigma ell beta x y j (time j) (k-j)
  else 0

theorem age_summable (x y : Fin n) (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (i : ℕ)
    (time : ℕ → ℕ) (tp : ∀ j, 0 < time j) :
    Summable (fun k => ∑ j ∈ Finset.range (k+1),
      ageCharge sigma ell beta x y i time j k) := by
  obtain ⟨B,uniform⟩ := normalized_summable x y hn pisot irr lengths
  obtain ⟨_,_,_,_,_,step⟩ := normalized_drop x y hn pisot irr lengths
  let f := ageCharge sigma ell beta x y i time
  have nn (j k) : 0 ≤ f j k := by
    unfold f ageCharge
    split
    · exact mul_nonneg (tick_pos _).le ((step _ _ (tp j)).1 _)
    · exact le_rfl
  have row (k : ℕ) :
      HasSum (fun j => f j k) (∑ j ∈ Finset.range (k+1), f j k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j h
    exact if_neg fun le => h (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  have col (j : ℕ) : Summable (f j) ∧ (∑' k, f j k) ≤ tick (i+j)*B := by
    let u := residualFraction sigma ell beta x y j (time j)
    obtain ⟨summ,price⟩ := uniform j _ (tp j)
    have cmp (r : ℕ) : f j (r+j) ≤ tick (i+j)*u r := by
      unfold f ageCharge
      rw [if_pos (Nat.le_add_left j r),Nat.add_sub_cancel]
      have mono : Antitone tick := by
        intro a b le
        rw [tick_eq,tick_eq]
        exact mul_le_mul (radius_anti le) (radius_anti (Nat.succ_le_succ le))
          (radius_positive _).le (radius_positive _).le
      exact mul_le_mul_of_nonneg_right (mono (by omega)) ((step _ _ (tp j)).1 r)
    have shift : Summable (fun r => f j (r+j)) :=
      Summable.of_nonneg_of_le (fun _ => nn _ _) cmp (summ.mul_left _)
    have pay := (summable_nat_add_iff (f := f j) j).mp shift
    refine ⟨pay,?_⟩
    have before : (∑ r ∈ Finset.range j, f j r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      exact if_neg (Finset.mem_range.mp hr).not_ge
    have sum := pay.sum_add_tsum_nat_add j
    rw [before,zero_add] at sum
    rw [← sum]
    apply (shift.tsum_le_tsum cmp (summ.mul_left _)).trans
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left price (tick_pos _).le
  let F : ℕ × ℕ → ℝ := fun z => f z.1 z.2
  have sf : Summable F := by
    apply (summable_prod_of_nonneg (show 0 ≤ F from fun z => nn _ _)).mpr
    exact ⟨fun j => (col j).1,Summable.of_nonneg_of_le
      (fun j => tsum_nonneg (nn j)) (fun j => (col j).2) ((ticks_sum i).mul_right B)⟩
  let e := Equiv.prodComm ℕ ℕ
  have swapped := (e.summable_iff).mpr sf
  have h := ((summable_prod_of_nonneg (show 0 ≤ F ∘ e from fun z => nn _ _)).mp swapped).2
  simpa only [F,e,Function.comp_apply,Equiv.prodComm_apply,(row _).tsum_eq,f] using h

/-- Reinsert the actual strict Wilson decision at every birth and age.
This is not a replacement for the full charge. -/
def surviving (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (ν : History.Law) (i : ℕ) (time : ℕ → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), live ν i j k * ageCharge sigma ell beta x y i time j k

def sharedLive (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (ν : History.Law) (i : ℕ) (time : ℕ → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), live ν i j k *
    (tick (i+k) - ageCharge sigma ell beta x y i time j k)

theorem complete_split (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (ν : History.Law) (i : ℕ) (time : ℕ → ℕ) (k : ℕ) :
    tick (i+k)*count ν i k =
      surviving sigma ell beta x y ν i time k + sharedLive sigma ell beta x y ν i time k := by
  unfold count surviving sharedLive
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem survivor_series (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (ν : History.Law) (i : ℕ)
    (time : ℕ → ℕ) (tp : ∀ j, 0 < time j) :
    Summable (surviving sigma ell beta x y ν i time) := by
  obtain ⟨_,_,_,_,_,step⟩ := normalized_drop x y hn pisot irr lengths
  have nn (j k : ℕ) : 0 ≤ ageCharge sigma ell beta x y i time j k := by
    unfold ageCharge
    split
    · exact mul_nonneg (tick_pos _).le ((step _ _ (tp j)).1 _)
    · exact le_rfl
  refine Summable.of_nonneg_of_le (fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (bounds ν i j k).1 (nn j k)) ?_
    (age_summable x y hn pisot irr lengths i time tp)
  intro k
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (nn j k) (bounds ν i j k).2

theorem shared_nonnegative (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (ν : History.Law) (i : ℕ)
    (time : ℕ → ℕ) (tp : ∀ j, 0 < time j) (k : ℕ) :
    0 ≤ sharedLive sigma ell beta x y ν i time k := by
  obtain ⟨_,_,_,_,_,step⟩ := normalized_drop x y hn pisot irr lengths
  apply Finset.sum_nonneg
  intro j hj
  apply mul_nonneg (bounds ν i j k).1
  rw [sub_nonneg,ageCharge,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  exact mul_le_of_le_one_right (tick_pos _).le ((step _ _ (tp j)).2.1 _)

/-- The charged Wilson series and its full spectral consequences,
keeping every occurrence after the first common child. -/
theorem split_iff (x y : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    (hg : g.IsSimple) (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (time : ℕ → ℕ) (tp : ∀ j, 0 < time j) :
    Summable (sharedLive sigma ell beta x y C.law i time) ↔
      Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  have good := survivor_series x y hn pisot irr lengths C.law i time tp
  have eq : (fun k => tick (i+k)*count C.law i k) =
      (fun k => surviving sigma ell beta x y C.law i time k +
        sharedLive sigma ell beta x y C.law i time k) :=
    funext (complete_split sigma ell beta x y C.law i time)
  constructor
  · intro shared
    have paid : Summable (fun k => tick (i+k)*count C.law i k) := by
      rw [eq]
      exact good.add shared
    have exit := (Survivor.full_loss C fit).mp paid
    exact (Survivor.native_payment hg hs C fit).mp
      ⟨(Survivor.spectral_access C hs fit).mp exit.1,exit.2⟩
  · rintro ⟨paid,_⟩
    rw [eq] at paid
    simpa only [add_sub_cancel_left] using paid.sub good

end RefinementDiagonal
end Adjacent
end Capacity
end Conditioned
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
