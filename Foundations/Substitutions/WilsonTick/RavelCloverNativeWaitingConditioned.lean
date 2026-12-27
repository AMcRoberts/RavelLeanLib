import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingFamilies

/-! # Common-cut conditioning for the native Wilson marks

Fix one grid and the whole horizon before taking a cut. The last index
is a truncation boundary. An entry reaching it is charged through that
boundary whether or not it is eventually paid.

The image of the continuation map is counted with its full fibres.
The longest duration within each fibre occurs at its first mark.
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

/-- A complete cut in the original time grid. -/
def liveAt (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (k : ℕ) :=
  (Finset.range K).filter fun j => j ≤ k ∧ k < stop g slope m o i K a j

theorem live_iff (hk : k < K) :
    j ∈ liveAt g slope m o i K a k ↔ j ≤ k ∧ ¬ Hit g slope m o i a j k := by
  rw [liveAt,Finset.mem_filter,Finset.mem_range,active_iff hk]
  exact and_iff_right_of_imp fun h => h.1.trans_lt hk

/-- A common continuation means equality of the complete remaining
payment pattern on the chosen grid. -/
theorem same_continuation {l : ℕ}
    (u : j ∈ liveAt g slope m o i K a k)
    (v : l ∈ liveAt g slope m o i K a k) :
    stop g slope m o i K a j = stop g slope m o i K a l ↔
      ∀ t, k ≤ t → t < K →
        (Hit g slope m o i a j t ↔ Hit g slope m o i a l t) := by
  obtain ⟨hj,_,jk⟩ := Finset.mem_filter.mp u
  obtain ⟨hl,_,lk⟩ := Finset.mem_filter.mp v
  have jK := (stop_order (g := g) (slope := slope) (m := m) (o := o)
    (a := a) (i := i) (Finset.mem_range.mp hj)).2
  have lK := (stop_order (g := g) (slope := slope) (m := m) (o := o)
    (a := a) (i := i) (Finset.mem_range.mp hl)).2
  have test (r t : ℕ) (ht : t < K) :
      Hit g slope m o i a r t ↔ stop g slope m o i K a r ≤ t := by
    rw [← not_lt,← active_iff ht,not_not]
  constructor
  · intro eq t _ ht
    rw [test _ _ ht,test _ _ ht,eq]
  intro same
  rcases lt_trichotomy (stop g slope m o i K a j) (stop g slope m o i K a l) with h|h|h
  · have e := same _ jk.le (h.trans_le lK)
    rw [test _ _ (h.trans_le lK),test _ _ (h.trans_le lK)] at e
    exact False.elim (h.not_ge (e.mp le_rfl))
  · exact h
  · have e := same _ lk.le (h.trans_le jK)
    rw [test _ _ (h.trans_le jK),test _ _ (h.trans_le jK)] at e
    exact False.elim (h.not_ge (e.mpr le_rfl))

def fibre (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (b : ℕ) :=
  (Finset.range K).filter fun j => stop g slope m o i K a j = b

def ends (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :=
  (Finset.range K).image (stop g slope m o i K a)

theorem fibre_iff :
    j ∈ fibre g slope m o i K a b ↔ j < K ∧ stop g slope m o i K a j = b := by
  rw [fibre,Finset.mem_filter,Finset.mem_range]

theorem fibre_nonempty (hb : b ∈ ends g slope m o i K a) :
    (fibre g slope m o i K a b).Nonempty := by
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hb
  exact ⟨j,fibre_iff.mpr ⟨Finset.mem_range.mp hj,eq⟩⟩

theorem separate (ne : b ≠ k) :
    Disjoint (fibre g slope m o i K a b) (fibre g slope m o i K a k) := by
  exact Finset.disjoint_left.mpr fun _ u v =>
    ne ((fibre_iff.mp u).2.symm.trans (fibre_iff.mp v).2)

theorem consecutive (fit : radius i ≤ traceRadius) {l : ℕ}
    (left : j ∈ fibre g slope m o i K a b)
    (right : k ∈ fibre g slope m o i K a b) (jl : j ≤ l) (lk : l ≤ k) :
    l ∈ fibre g slope m o i K a b := by
  obtain ⟨_,ej⟩ := fibre_iff.mp left
  obtain ⟨endK,ek⟩ := fibre_iff.mp right
  exact fibre_iff.mpr ⟨lk.trans_lt endK,le_antisymm
    ((stop_mono fit lk).trans_eq ek) (ej.symm.trans_le (stop_mono fit jl))⟩

/-- The common depth is computed after conditioning, from actual
first passages. There is no chosen bound on the number of cuts. -/
def delay (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (b : ℕ) :=
  (fibre g slope m o i K a b).sup fun j => b-j

theorem depth_from_first (hb : b ∈ ends g slope m o i K a) :
    delay g slope m o i K a b =
      b - (fibre g slope m o i K a b).min' (fibre_nonempty hb) := by
  unfold delay
  refine le_antisymm (Finset.sup_le ?_) ?_
  · exact fun j hj => Nat.sub_le_sub_left (Finset.min'_le _ _ hj) _
  · exact Finset.le_sup (f := fun j => b-j) (Finset.min'_mem _ _)

theorem member_delay (h : j ∈ fibre g slope m o i K a b) :
    0 < b-j ∧ b-j ≤ delay g slope m o i K a b ∧ b ≤ K := by
  obtain ⟨lt,rfl⟩ := fibre_iff.mp h
  have bound := stop_order (g := g) (slope := slope) (m := m) (o := o)
    (i := i) (a := a) lt
  exact ⟨Nat.sub_pos_of_lt bound.1,Finset.le_sup (f := fun x =>
    stop g slope m o i K a j - x) h,bound.2⟩

/-- Erase from the next live set, priced only at the first passing cut.
At K the entire fibre is kept as a terminal receipt. -/
theorem next_cut (hk : k+1 < K) :
    liveAt g slope m o i K a (k+1) =
      insert (k+1) (liveAt g slope m o i K a k \ fibre g slope m o i K a (k+1)) := by
  ext j
  simp only [Finset.mem_insert,Finset.mem_sdiff,liveAt,Finset.mem_filter,
    Finset.mem_range,fibre]
  by_cases h : j = k+1
  · subst j
    have p := (stop_order (g := g) (slope := slope) (m := m) (o := o)
      (i := i) (a := a) hk).1
    omega
  · omega

theorem partition (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :
    (ends g slope m o i K a).biUnion (fibre g slope m o i K a) = Finset.range K := by
  ext j
  rw [Finset.mem_biUnion,Finset.mem_range]
  constructor
  · rintro ⟨b,_,h⟩
    exact (fibre_iff.mp h).1
  · intro h
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr h),fibre_iff.mpr ⟨h,rfl⟩⟩

theorem regroup (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ ends g slope m o i K a, ∑ j ∈ fibre g slope m o i K a b, f j) =
      ∑ j ∈ Finset.range K, f j := by
  have apart : Set.PairwiseDisjoint (↑(ends g slope m o i K a) : Set ℕ)
      (fibre g slope m o i K a) := fun _ _ _ _ ne => separate ne
  rw [← Finset.sum_biUnion apart,partition]

/-- Sum the exact times of all copies, including marks whose first
passage is beyond the visible horizon. -/
def load (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ b ∈ ends g slope m o i K a, ∑ j ∈ fibre g slope m o i K a b,
    (addr (m a.2) i j - addr (m a.2) i b)

theorem load_eq_work (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :
    load g slope m o i K a = work g slope m o i K a := by
  unfold load work
  rw [← regroup g slope m o i K a (steps g slope m o i K a)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j hj => ?_
  rw [steps,(fibre_iff.mp hj).2]
  rfl

/-- Price only the overlapping portion of each lifetime. The complementary
first layer telescopes on the complete physical grid. -/
def repeatedLoad (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ b ∈ ends g slope m o i K a, ∑ j ∈ fibre g slope m o i K a b,
    (addr (m a.2) i (j+1) - addr (m a.2) i b)

theorem exact_recut (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    load g slope m o i K a =
      addr (m a.2) i 0 - addr (m a.2) i K + repeatedLoad g slope m o i K a := by
  rw [load_eq_work,sweep g slope m o fit]
  unfold repeatedLoad overlaps
  rw [← regroup g slope m o i K a (adjacent g slope m o i K a)]
  apply congrArg (fun n : ℕ => addr (m a.2) i 0 - addr (m a.2) i K + n)
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨lt,eq⟩ := fibre_iff.mp hj
  have old := neighboring g slope m o fit a lt
  unfold steps at old
  rw [eq] at old
  change addr (m a.2) i j - addr (m a.2) i b = _ at old
  have jb : j+1 ≤ b := by have := (member_delay hj).1; omega
  have l := addr_anti (m a.2) i jb
  have h := addr_anti (m a.2) i (Nat.le_add_right j 1)
  omega

/-- The duration after the first layer is charged with its actual
multiplicity. A block of identical continuations is a contiguous
interval by monotonicity of the first-passage map. -/
theorem fibre_interval (fit : radius i ≤ traceRadius)
    (hb : b ∈ ends g slope m o i K a) :
    let T := fibre g slope m o i K a b
    T = Finset.Icc (T.min' (fibre_nonempty hb)) (T.max' (fibre_nonempty hb)) := by
  intro T
  ext j
  rw [Finset.mem_Icc]
  constructor
  · exact fun h => ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩
  · exact fun h => consecutive fit (Finset.min'_mem T _) (Finset.max'_mem T _) h.1 h.2

/-- The delay assigned to a class determines the left endpoint
without losing any of the individual birth addresses. -/
theorem exact_members (fit : radius i ≤ traceRadius)
    (hb : b ∈ ends g slope m o i K a) :
    let T := fibre g slope m o i K a b
    let l := b - delay g slope m o i K a b
    T = Finset.Ico l (l+T.card) := by
  intro T l
  let first := T.min' (fibre_nonempty hb)
  let last := T.max' (fibre_nonempty hb)
  have mem : first ∈ T := Finset.min'_mem _ _
  have lo : first < b := by have := (member_delay mem).1; omega
  have ord : first ≤ last := Finset.le_max' _ _ mem
  have start : l = first := by
    unfold l
    rw [depth_from_first hb]
    change b-(b-first) = first
    omega
  have eq : T = Finset.Icc first last := fibre_interval fit hb
  have card : T.card = last+1-first := by rw [eq,Nat.card_Icc]
  rw [start,card,eq]
  ext j
  rw [Finset.mem_Icc,Finset.mem_Ico]
  omega

/-- In each continuation class, charge the common portion only after
subtracting the lifetime of the latest birth. -/
def core (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (b : ℕ) :=
  let T := fibre g slope m o i K a b
  let l := b - delay g slope m o i K a b
  addr (m a.2) i (l+T.card) - addr (m a.2) i b

def fringe (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (b : ℕ) :=
  let T := fibre g slope m o i K a b
  let l := b - delay g slope m o i K a b
  ∑ j ∈ T, (addr (m a.2) i (j+1) - addr (m a.2) i (l+T.card))

theorem class_price (fit : radius i ≤ traceRadius)
    (hb : b ∈ ends g slope m o i K a) :
    (∑ j ∈ fibre g slope m o i K a b, (addr (m a.2) i (j+1) - addr (m a.2) i b)) =
      fringe g slope m o i K a b +
        (fibre g slope m o i K a b).card * core g slope m o i K a b := by
  let T := fibre g slope m o i K a b
  let l := b - delay g slope m o i K a b
  let v := addr (m a.2) i
  have eq : T = Finset.Ico l (l+T.card) := exact_members fit hb
  have pos : 0 < T.card := Finset.card_pos.mpr (fibre_nonempty hb)
  have last : l+T.card-1 ∈ T := by
    apply eq.symm.subset
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have le : l+T.card ≤ b := by
    have h := (member_delay last).1
    omega
  change (∑ j ∈ T, (v (j+1)-v b)) =
    (∑ j ∈ T, (v (j+1)-v (l+T.card))) + T.card * (v (l+T.card)-v b)
  rw [← smul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have right : v b ≤ v (l+T.card) := addr_anti _ _ le
  have left : v (l+T.card) ≤ v (j+1) :=
    addr_anti _ _ (Finset.mem_Ico.mp (eq.subset hj)).2
  omega

def charges (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ b ∈ ends g slope m o i K a,
    (fringe g slope m o i K a b +
      (fibre g slope m o i K a b).card * core g slope m o i K a b)

theorem charges_eq (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    charges g slope m o i K a = overlaps g slope m o i K a := by
  have eq : repeatedLoad g slope m o i K a = charges g slope m o i K a :=
    Finset.sum_congr rfl fun _ hb => class_price fit hb
  have h := exact_recut g slope m o fit K a
  rw [load_eq_work,sweep g slope m o fit,eq] at h
  exact (Nat.add_left_cancel h).symm

/-- Transfer through the original family with no per-mark deadline.
The same estimate pays both signs of the recorded Wilson comparison. -/
theorem complete_series (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (∃ B : ℕ, ∀ K, ∃ᶠ a in nested,
      charges g slope m o i K a ≤ B*(m a.2+2)) ↔
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  simp_rw [charges_eq g slope m o fit]
  exact (overlap_criterion C hs fit).symm.trans
    ((Transport.adaptive_iff C fit).trans (Transport.adaptive_complete hg hs C fit))

section Capacity
open PisotSpec
open PisotSpec.ResetBranching
open PisotSpec.ForkPersistence PisotSpec.ForkItinerary
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero


variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}
  {R : Fin n → Fin n → Prop}

/-- Recenter a finite set of marked occurrences in the displacement
coordinates of the actual slot set. Count the time address as a
separate coordinate. This counts all copies, even within one fibre. -/
def chargedSlots (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K).biUnion fun j =>
    (Finset.Ico (addr (m a.2) i (stop g slope m o i K a j))
      (addr (m a.2) i (j+1))).image fun t => (j,t)

theorem slot_count (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    (chargedSlots g slope m o i K a).card = charges g slope m o i K a := by
  classical
  let v := addr (m a.2) i
  let b := stop g slope m o i K a
  let J (j : ℕ) := (Finset.Ico (v (b j)) (v (j+1))).image fun t => (j,t)
  have apart : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) J := by
    intro j _ k _ ne
    apply Finset.disjoint_left.mpr
    intro z hj hk
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨u,_,e⟩ := Finset.mem_image.mp hk
    exact ne (congrArg Prod.fst e).symm
  change ((Finset.range K).biUnion J).card = _
  rw [Finset.card_biUnion apart]
  rw [← regroup g slope m o i K a (fun j => (J j).card)]
  unfold charges
  apply Finset.sum_congr rfl
  intro t ht
  -- Ordered native thresholds make each fibre an interval.
  rw [← class_price fit ht]
  apply Finset.sum_congr rfl
  intro j hj
  have inj : Function.Injective (fun u : ℕ => (j,u)) :=
    fun _ _ e => congrArg Prod.snd e
  unfold J b v
  rw [Finset.card_image_of_injective _ inj,Nat.card_Ico,(fibre_iff.mp hj).2]

theorem capacity_on_grid (fit : radius i ≤ traceRadius)
    (U : Finset (Tile n)) (code : ℕ × ℕ → ℕ × Tile n)
    (inside : ∀ z ∈ chargedSlots g slope m o i K a,
      (code z).1 < m a.2+2 ∧ (code z).2 ∈ U)
    (distinct : Set.InjOn code ↑(chargedSlots g slope m o i K a)) :
    charges g slope m o i K a ≤ U.card * (m a.2+2) := by
  classical
  rw [← slot_count g slope m o fit K a,← Finset.card_image_of_injOn distinct]
  have sub : (chargedSlots g slope m o i K a).image code ⊆
      (Finset.range (m a.2+2)) ×ˢ U := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (inside z hz).1,(inside z hz).2⟩
  simpa only [Finset.card_product,Finset.card_range,mul_comm] using Finset.card_le_card sub

/-- Use the common time cut as the frame. All original marks in that
cut use exactly the same translation, including marks exiting later. -/
def marksAt (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range K).filter fun j =>
    addr (m a.2) i (stop g slope m o i K a j) ≤ t ∧ t < addr (m a.2) i (j+1)

theorem slot_iff (z : ℕ × ℕ) :
    z ∈ chargedSlots g slope m o i K a ↔ z.1 ∈ marksAt g slope m o i K a z.2 := by
  rcases z with ⟨j,t⟩
  simp only [chargedSlots,Finset.mem_biUnion,Finset.mem_image,Finset.mem_Ico,
    Prod.mk.injEq,marksAt,Finset.mem_filter]
  constructor
  · rintro ⟨b,hb,u,hu,rfl,rfl⟩
    exact ⟨hb,hu⟩
  · rintro ⟨hj,ht⟩
    exact ⟨j,hj,t,ht,rfl,rfl⟩

theorem time_inside (fit : radius i ≤ traceRadius) {z : ℕ × ℕ}
    (hz : z ∈ chargedSlots g slope m o i K a) :
    z.2 < m a.2+2 := by
  have h := (Finset.mem_filter.mp ((slot_iff z).mp hz)).2.2
  exact h.trans_le (address_fit (radius_positive _)
    ((radius_anti (Nat.le_add_right i (z.1+1))).trans fit))

theorem marks_consecutive (fit : radius i ≤ traceRadius) {t l : ℕ}
    (hj : j ∈ marksAt g slope m o i K a t)
    (hk : k ∈ marksAt g slope m o i K a t) (jl : j ≤ l) (lk : l ≤ k) :
    l ∈ marksAt g slope m o i K a t := by
  obtain ⟨_,low,_⟩ := Finset.mem_filter.mp hj
  obtain ⟨top,_,high⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (lk.trans_lt (Finset.mem_range.mp top)),
    (addr_anti _ _ (stop_mono fit jl)).trans low,
    high.trans_le (addr_anti _ _ (Nat.succ_le_succ lk))⟩

def origin (T : Finset ℕ) : ℕ :=
  if h : T.Nonempty then T.min' h else 0

theorem origin_le {T : Finset ℕ} (h : j ∈ T) : origin T ≤ j := by
  rw [origin,dif_pos (show T.Nonempty from ⟨j,h⟩)]
  exact Finset.min'_le _ _ h

theorem relative_index (fit : radius i ≤ traceRadius) {t : ℕ}
    (h : j ∈ marksAt g slope m o i K a t) :
    j - origin (marksAt g slope m o i K a t) < (marksAt g slope m o i K a t).card := by
  let T := marksAt g slope m o i K a t
  have at0 : origin T ∈ T := by
    rw [origin,dif_pos (show T.Nonempty from ⟨j,h⟩)]
    exact Finset.min'_mem _ _
  have sub : Finset.Icc (origin T) j ⊆ T := by
    intro l hl
    obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp hl
    exact marks_consecutive fit at0 h lower upper
  have c := Finset.card_le_card sub
  rw [Nat.card_Icc] at c
  have lo : origin T ≤ j := origin_le h
  change j-origin T < T.card
  omega

/-- Treat original time as the outer index. The fibre count is exactly
the charge at that address, so it is possible to integrate without
ever replacing its value by a pointwise supremum. -/
theorem conditioned_count (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    charges g slope m o i K a =
      ∑ t ∈ Finset.range (m a.2+2), (marksAt g slope m o i K a t).card := by
  classical
  let T := chargedSlots g slope m o i K a
  let f (t : ℕ) := (marksAt g slope m o i K a t).image (fun j => (j,t))
  have apart : Set.PairwiseDisjoint (↑(Finset.range (m a.2+2)) : Set ℕ) f := by
    intro t _ u _ ne
    apply Finset.disjoint_left.mpr
    intro z hz hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp hu
    exact ne (congrArg Prod.snd eq).symm
  have whole : T = (Finset.range (m a.2+2)).biUnion f := by
    ext z
    rw [Finset.mem_biUnion]
    constructor
    · intro hz
      exact ⟨z.2,Finset.mem_range.mpr (time_inside fit hz),
        Finset.mem_image.mpr ⟨z.1,(slot_iff z).mp hz,rfl⟩⟩
    · rintro ⟨t,_,ht⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      exact (slot_iff _).mpr hj
  rw [← slot_count g slope m o fit]
  change T.card = _
  rw [whole,Finset.card_biUnion apart]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

/- Use a time coordinate x and a mark coordinate y. The parent of
(j,t) is placed at t in units of ell x, with the y displacement
reduced modulo ell x. The ceiling convention selects the tile on
the right at an exact endpoint. No rounding is done in the mark
coordinate. -/

def cutTime (ell : Fin n → ℝ) (x : Fin n) (t : ℕ) := (t:ℝ) * ell x

def parentTile (ell : Fin n → ℝ) (x y : Fin n) (j t : ℕ) : Tile n :=
  let q : ℤ := ⌈(j:ℝ) * ell y / ell x⌉
  (x, Pi.single x ((t:ℤ)-q) + Pi.single y (j:ℤ))

theorem parent_inj {x y : Fin n} (ne : x ≠ y) (t : ℕ) :
    Function.Injective (fun j => parentTile ell x y j t) := by
  intro j k eq
  have e := congrArg (fun P : Tile n => P.2 y) eq
  simpa [parentTile,ne.symm] using e

theorem parent_span (lengths : sigma.LengthVec beta ell) (x y : Fin n) (j t : ℕ) :
    lft ell (parentTile ell x y j t) ≤ cutTime ell x t ∧
      cutTime ell x t < rgt ell (parentTile ell x y j t) := by
  let q : ℤ := ⌈(j:ℝ)*ell y / ell x⌉
  have xp := lengths.1 x
  have lower : (j:ℝ)*ell y ≤ (q:ℝ)*ell x :=
    (div_le_iff₀ xp).mp (Int.le_ceil _)
  have upper : ((q:ℝ)-1)*ell x < (j:ℝ)*ell y := by
    rw [← lt_div_iff₀ xp]
    exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  have coord (a : Fin n) (c : ℤ) :
      observedLength ell (Pi.single a c) = (c:ℝ)*ell a := by
    simp [observedLength,Pi.single_apply,mul_comm]
  have e2 : (parentTile ell x y j t).2 = Pi.single x ((t:ℤ)-q) + Pi.single y (j:ℤ) := rfl
  have e1 : (parentTile ell x y j t).1 = x := rfl
  simp only [lft, rgt, cutTime, e1, e2, length_add, coord]
  push_cast
  constructor <;> linarith only [lower,upper]

def childAtCut (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (d j t : ℕ) : Tile n :=
  tileAt sigma ell d (beta^d * cutTime ell x t) (parentTile ell x y j t)

theorem child_spec (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (x y : Fin n) (d j t : ℕ) :
    let A := childAtCut sigma ell beta x y d j t
    Below sigma d (parentTile ell x y j t) A ∧
      lft ell A ≤ beta^d * cutTime ell x t ∧ beta^d * cutTime ell x t < rgt ell A := by
  classical
  obtain ⟨left,right⟩ := parent_span lengths x y j t
  have ex := below_exists (m := d) lengths
    (mul_le_mul_of_nonneg_left left (pow_pos hb d).le)
    (mul_lt_mul_of_pos_left right (pow_pos hb d))
  unfold childAtCut tileAt
  rw [dif_pos ex]
  exact ex.choose_spec

/-- Common depth is computed over the actual finite horizon.
All mark and time indices are fixed before selecting it. -/
def commonDepth (ell : Fin n → ℝ) (x y : Fin n)
    (Md : (Fin n → ℤ) → ℕ) (T : Finset (ℕ × ℕ)) :=
  T.sup fun z => Md (parentTile ell x y z.1 z.2).2

/-- Translation acts on both refined descendants, at one common
cut and depth. The first active owner supplies the origin. -/
def recentered (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ) (beta : ℝ)
    (x y : Fin n) (d : ℕ) (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (z : ℕ × ℕ) : ℕ × Tile n :=
  let base := origin (marksAt g slope m o i K a z.2)
  let anchor := childAtCut sigma ell beta x y d base z.2
  let A := childAtCut sigma ell beta x y d z.1 z.2
  (z.2,ResetBranching.shift (-anchor.2) A)

theorem anchor_mem {z : ℕ × ℕ} (hz : z ∈ chargedSlots g slope m o i K a) :
    (origin (marksAt g slope m o i K a z.2), z.2) ∈ chargedSlots g slope m o i K a := by
  let T := marksAt g slope m o i K a z.2
  have ne : T.Nonempty := ⟨z.1,(slot_iff z).mp hz⟩
  apply (slot_iff _).mpr
  change origin T ∈ T
  rw [origin,dif_pos ne]
  exact Finset.min'_mem _ _

/-- The inverse of the common shift recovers the refined tile. -/
theorem recentered_eq_iff {x y : Fin n} {d : ℕ} {z w : ℕ × ℕ} :
    recentered sigma ell beta x y d g slope m o i K a z =
      recentered sigma ell beta x y d g slope m o i K a w ↔
    z.2 = w.2 ∧ childAtCut sigma ell beta x y d z.1 z.2 =
      childAtCut sigma ell beta x y d w.1 w.2 := by
  rcases z with ⟨j,t⟩
  rcases w with ⟨l,u⟩
  constructor
  · intro h
    have e : t = u := congrArg Prod.fst h
    subst u
    have p := congrArg (fun v : ℕ × Tile n => v.2.1) h
    have q := congrArg (fun v : ℕ × Tile n => v.2.2) h
    simp only [recentered,ResetBranching.shift] at p q
    exact ⟨rfl,Prod.ext p (add_right_cancel q)⟩
  · rintro ⟨e,h⟩
    change t = u at e
    subst u
    change childAtCut sigma ell beta x y d j t = childAtCut sigma ell beta x y d l t at h
    simp only [recentered,h]

/-- Count all preimages. Erasing one representative of a nonempty
fibre leaves exactly the number of additional occurrences. -/
def additional (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × Tile n) : ℕ :=
  ∑ c ∈ T.image f, ((T.filter fun z => f z = c).card - 1)

theorem image_plus_additional (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × Tile n) :
    T.card = (T.image f).card + additional T f := by
  classical
  let pre := fun c => T.filter fun z => f z = c
  have dis : Set.PairwiseDisjoint (↑(T.image f) : Set (ℕ × Tile n)) pre := by
    intro c _ d _ ne
    exact Finset.disjoint_left.mpr fun _ hc hd =>
      ne ((Finset.mem_filter.mp hc).2.symm.trans (Finset.mem_filter.mp hd).2)
  have cover : (T.image f).biUnion pre = T := by
    ext z
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨c,_,hz⟩
      exact (Finset.mem_filter.mp hz).1
    · intro h
      exact ⟨f z,Finset.mem_image_of_mem _ h,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
  calc
    T.card = ∑ c ∈ T.image f, (pre c).card := by
      rw [← Finset.card_biUnion dis,cover]
    _ = ∑ c ∈ T.image f, (1 + ((pre c).card-1)) := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hc
      have pos : 0 < (pre c).card := Finset.card_pos.mpr
        ⟨z,Finset.mem_filter.mpr ⟨hz,eq⟩⟩
      omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp [additional,pre]

end Capacity
end Conditioned
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
