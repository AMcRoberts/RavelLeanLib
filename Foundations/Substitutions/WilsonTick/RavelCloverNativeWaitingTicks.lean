import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingCarrier

/-! # Wilson address displacement before either limit

For each original configuration grid retain the odd integer addresses.
First collect all edges of one mark, then subtract its two endpoint
addresses. Only two address roundings can enter each lifetime.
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

namespace Waiting
variable {S : Row g slope m o hm F} {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows} {i : ℕ}

namespace WilsonTicks
open Passage
variable {a : ℕ × ℕ} {j k K : ℕ}

private theorem end_exists (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) :
    ∃ n, K ≤ n ∨ Hit g slope m o i a j n :=
  ⟨K,Or.inl le_rfl⟩

open scoped Classical in
def stop (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) :=
  Nat.find (end_exists g slope m o i K a j)

theorem stop_order (hj : j < K) :
    j < stop g slope m o i K a j ∧ stop g slope m o i K a j ≤ K := by
  classical
  unfold stop
  refine ⟨?_,Nat.find_min' _ (Or.inl le_rfl)⟩
  rcases Nat.find_spec (end_exists g slope m o i K a j) with endpt|⟨h,lt,jh,_⟩
  · exact hj.trans_le endpt
  · exact jh.trans_lt lt

theorem active_iff (hk : k < K) :
    ¬ Hit g slope m o i a j k ↔ k < stop g slope m o i K a j := by
  classical
  unfold stop
  constructor
  · intro live
    by_contra! le
    rcases Nat.find_spec (end_exists g slope m o i K a j) with last|⟨h,lt,hit⟩
    · exact hk.not_ge (last.trans le)
    · exact live ⟨h,lt.trans_le le,hit⟩
  · exact fun lt hit => Nat.find_min _ lt (Or.inr hit)

/-- Radius form of the physical address interval for a single mark. -/
def span (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) :=
  radius (i+j) - radius (i + stop g slope m o i K a j)

theorem by_mark (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :
    cost g slope m o i K a = ∑ j ∈ Finset.range K, span g slope m o i K a j := by
  classical
  let f (k j : ℕ) := if j ≤ k then tick (i+k)*unpaid g slope m o i a j k else 0
  have row_eq (k : ℕ) (hk : k ∈ Finset.range K) :
      tick (i+k)*(∑ j ∈ Finset.range (k+1), unpaid g slope m o i a j k) =
      ∑ j ∈ Finset.range K, f k j := by
    rw [Finset.mul_sum]
    have sub := Finset.range_mono (show k+1 ≤ K from Finset.mem_range.mp hk)
    refine Eq.trans ?_ (Finset.sum_subset sub (f := f k) ?_)
    · apply Finset.sum_congr rfl
      intro j hj
      exact (if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
    · intro j _ hn
      exact if_neg (fun le => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))
  rw [cost,Finset.sum_congr rfl row_eq,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  let b := stop g slope m o i K a j
  obtain ⟨jb,bK⟩ := stop_order (g := g) (slope := slope) (m := m) (o := o)
    (i := i) (a := a) (Finset.mem_range.mp hj)
  have sub : Finset.Ico j b ⊆ Finset.range K := fun k h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le bK)
  rw [← Finset.sum_subset sub (f := fun k => f k j) (by
    intro k hk h
    have iff := active_iff (g := g) (slope := slope) (m := m) (o := o)
      (i := i) (a := a) (j := j) (Finset.mem_range.mp hk)
    by_cases yes : j ≤ k
    · have hit : Hit g slope m o i a j k := Classical.byContradiction
        fun miss => h (Finset.mem_Ico.mpr ⟨yes,iff.mp miss⟩)
      simp [f,yes,unpaid,hit]
    · simp [f,yes])]
  have eq (k) (hk : k ∈ Finset.Ico j b) : f k j = tick (i+k) := by
    obtain ⟨le,lt⟩ := Finset.mem_Ico.mp hk
    have no : ¬ Hit g slope m o i a j k :=
      (active_iff (lt.trans_le bK)).mpr lt
    simp [f,le,unpaid,no]
  have tel (t : ℕ) : (∑ k ∈ Finset.range t, tick (i+k)) = radius i-radius (i+t) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) t
  rw [Finset.sum_congr rfl eq,Finset.sum_Ico_eq_sub _ jb.le,tel,tel]
  change _ = radius (i+j)-radius (i+b)
  ring

def steps (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) : ℕ :=
  oddAddress (m a.2) (radius (i+j)) -
    oddAddress (m a.2) (radius (i + stop g slope m o i K a j))

def work (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, steps g slope m o i K a j

theorem step_cost (hj : j < K) :
    |(steps g slope m o i K a j : ℝ) -
      ((m a.2:ℝ)+2)*span g slope m o i K a j| ≤ 2 := by
  let b := stop g slope m o i K a j
  have big : j < b := (stop_order hj).1
  have le : radius (i+b) ≤ radius (i+j) := radius_anti (Nat.add_le_add_left big.le i)
  have ord : oddAddress (m a.2) (radius (i+b)) ≤ oddAddress (m a.2) (radius (i+j)) := by
    unfold oddAddress oddScale
    gcongr
  unfold steps span
  rw [Nat.cast_sub ord]
  unfold oddAddress
  obtain ⟨jl,jh⟩ := oddScale_bounds (radius_positive (i+j)).le (m a.2)
  obtain ⟨bl,bh⟩ := oddScale_bounds (radius_positive (i+b)).le (m a.2)
  unfold b at *
  rw [abs_le]
  constructor <;> linarith

theorem work_cost (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :
    |(work g slope m o i K a : ℝ) - ((m a.2:ℝ)+2)*cost g slope m o i K a| ≤ 2*K := by
  rw [work,Nat.cast_sum,by_mark,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.range K) (fun j hj =>
    step_cost (g := g) (slope := slope) (m := m) (o := o) (a := a) (i := i)
      (Finset.mem_range.mp hj)))

/-- Every mark born in a fixed prefix traverses an unbounded number
of *lattice* ticks under refinement. The horizon is held fixed. -/
theorem steps_grow (hm : StrictMono m) (hj : j < K) :
    Tendsto (fun a => steps g slope m o i K a j) nested atTop := by
  have wide : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
      (hm.tendsto_atTop.comp nested_mesh))
  apply tendsto_atTop.2
  intro B
  filter_upwards [(wide.const_mul_atTop (tick_pos (i+j))).eventually_ge_atTop
    ((B:ℝ)+2)] with a bound
  have le := (stop_order (g := g) (slope := slope) (m := m) (o := o)
    (i := i) (a := a) hj).1
  have gap : tick (i+j) ≤ span g slope m o i K a j :=
    sub_le_sub_left (radius_anti (by omega)) _
  have cap := mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (m a.2:ℝ)+2)
  have err := (abs_le.mp (step_cost (g := g) (slope := slope) (m := m) (o := o)
    (i := i) (a := a) hj)).1
  exact_mod_cast (show (B:ℝ) ≤ steps g slope m o i K a j from by
    linarith only [err,cap,bound])

/-- Price every native integer span with the actual mesh on that row.
The limit is taken with K fixed. No restriction on the delay is used. -/
theorem transfer (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
    ∃ B : ℝ, ∀ K, ∃ᶠ a in nested,
      (work g slope m o i K a : ℝ) ≤ B*((m a.2:ℝ)+2) := by
  have far : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
      (S.pair.axial.meshMono.tendsto_atTop.comp nested_mesh))
  constructor
  · rintro ⟨B,all⟩
    refine ⟨B+1,fun K => Eventually.frequently ?_⟩
    filter_upwards [same_prefix C fit K 1 one_pos,far.eventually_ge_atTop (2*(K:ℝ))]
      with a grid size
    have low := grid.2.trans (all (Set.mem_range_self K))
    have cmp := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (m a.2:ℝ)+2)
    have hi := (abs_le.mp (work_cost g slope m o i K a)).2
    linarith only [hi,cmp,size]
  · rintro ⟨B,uniform⟩
    apply passage_back C hs fit (B := B+1)
    intro K
    apply ((uniform K).and_eventually (far.eventually_ge_atTop (2*(K:ℝ)))).mono
    rintro a ⟨cap,size⟩
    have lo := (abs_le.mp (work_cost g slope m o i K a)).1
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m a.2:ℝ)+2)
    linarith only [lo,cap,size]

theorem complete (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (∃ B : ℝ, ∀ K, ∃ᶠ a in nested,
      (work g slope m o i K a : ℝ) ≤ B*((m a.2:ℝ)+2)) ↔
    Summable (fun k => tick (i+k) * count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) :=
  (transfer C hs fit).symm.trans ((Transport.adaptive_iff C fit).trans
    (Transport.adaptive_complete hg hs C fit))

/-- Closed on the left, open on the right. Adjacent pieces share an
address but never charge the same tick for one mark. -/
def occupied (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) :=
  Finset.Ico (oddAddress (m a.2) (radius (i + stop g slope m o i K a j)))
    (oddAddress (m a.2) (radius (i+j)))

def multiplicity (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (t : ℕ) :=
  ((Finset.range K).filter fun j => t ∈ occupied g slope m o i K a j).card

def repeats (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ t ∈ Finset.range (m a.2+2), (multiplicity g slope m o i K a t - 1)

theorem count_by_tick (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    work g slope m o i K a =
      ∑ t ∈ Finset.range (m a.2+2), multiplicity g slope m o i K a t := by
  classical
  let F (j t) : ℕ := if t ∈ occupied g slope m o i K a j then 1 else 0
  have one (j) : steps g slope m o i K a j =
      ∑ t ∈ Finset.range (m a.2+2), F j t := by
    have sub : occupied g slope m o i K a j ⊆ Finset.range (m a.2+2) := by
      intro t ht
      have sm := (radius_anti (Nat.le_add_right i j)).trans fit
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le
        (address_fit (radius_positive _) sm))
    rw [← Finset.sum_subset sub (f := F j) (fun _ _ h => if_neg h)]
    have eq := Finset.sum_congr (s₁ := occupied g slope m o i K a j) rfl
      (show ∀ t ∈ occupied g slope m o i K a j, F j t = 1 from fun _ h => if_pos h)
    rw [eq]
    simp [steps,occupied]
  unfold work
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [F,multiplicity]

theorem first_layer (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    repeats g slope m o i K a ≤ work g slope m o i K a ∧
    work g slope m o i K a ≤ repeats g slope m o i K a + (m a.2+2) := by
  rw [count_by_tick g slope m o fit]
  unfold repeats
  refine ⟨Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _),?_⟩
  have one : (∑ _t ∈ Finset.range (m a.2+2), (1:ℕ)) = m a.2+2 := by simp
  conv_rhs => rhs; rw [← one]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by omega

theorem repeated_ticks (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
    ∃ B : ℕ, ∀ K, ∃ᶠ a in nested,
      repeats g slope m o i K a ≤ B * (m a.2+2) := by
  rw [transfer C hs fit]
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨b,big⟩ := exists_nat_gt B
    refine ⟨b,fun K => (h K).mono fun a ha => ?_⟩
    have hi := ha.trans (mul_le_mul_of_nonneg_right big.le (by positivity))
    exact (first_layer g slope m o fit K a).1.trans (by exact_mod_cast hi)
  · rintro ⟨b,h⟩
    refine ⟨↑(b+1:ℕ),fun K => (h K).mono fun a ha => ?_⟩
    have hi := (first_layer g slope m o fit K a).2.trans
      (Nat.add_le_add_right ha (m a.2+2))
    rw [← Nat.succ_mul] at hi
    exact_mod_cast hi

/-- One pass at a later label also pays all earlier labels, with the
same mesh, slope and volume, before either limiting operation. -/
theorem native_prefix (fit : radius i ≤ traceRadius) (le : j ≤ k)
    {t : ℕ} (h : Hit g slope m o i a k t) : Hit g slope m o i a j t := by
  obtain ⟨b,bt,kb,on,floor,pay⟩ := h
  refine ⟨b,bt,le.trans kb,on,floor,le_trans ?_ pay⟩
  have order : i+j+1 ≤ i+k+1 := by omega
  have cmp := (threshold_span ((radius_anti (show i ≤ i+j+1 by omega)).trans fit) order).1
  have casts : (↑(i+j+1:ℕ):ℝ) ≤ ↑(i+k+1:ℕ) := by exact_mod_cast order
  have th : threshold (i+j+1) ≤ threshold (i+k+1) := by linarith
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right th (tick_pos _).le))
    ((radius_positive _).trans_le floor).le

theorem stop_mono (fit : radius i ≤ traceRadius) (le : j ≤ k) :
    stop g slope m o i K a j ≤ stop g slope m o i K a k := by
  classical
  unfold stop
  apply Nat.find_min'
  exact (Nat.find_spec (end_exists g slope m o i K a k)).imp_right (native_prefix fit le)

def addr (N i j : ℕ) := oddAddress N (radius (i+j))

theorem addr_anti (N i : ℕ) : Antitone (addr N i) := by
  intro s t le
  have h := radius_anti (Nat.add_le_add_left le i)
  unfold addr oddAddress oddScale
  gcongr

def adjacent (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) (j : ℕ) :=
  (occupied g slope m o i K a j ∩ occupied g slope m o i K a (j+1)).card

theorem neighboring (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (a : ℕ × ℕ) (hj : j < K) :
    steps g slope m o i K a j =
      addr (m a.2) i j - addr (m a.2) i (j+1) + adjacent g slope m o i K a j := by
  let b := stop g slope m o i K a
  let v := addr (m a.2) i
  have order : v (b (j+1)) ≤ v (b j) := addr_anti _ _ (stop_mono fit (Nat.le_succ j))
  have left : v (b j) ≤ v (j+1) := addr_anti _ _ (stop_order hj).1
  have right : v (j+1) ≤ v j := addr_anti _ _ (Nat.le_succ j)
  have e : occupied g slope m o i K a j ∩ occupied g slope m o i K a (j+1) =
      Finset.Ico (v (b j)) (v (j+1)) := by
    change Finset.Ico (v (b j)) (v j) ∩ Finset.Ico (v (b (j+1))) (v (j+1)) = _
    ext t
    simp only [Finset.mem_inter,Finset.mem_Ico]
    omega
  rw [adjacent,e,Nat.card_Ico]
  change v j - v (b j) = v j - v (j+1) + (v (j+1) - v (b j))
  omega

def overlaps (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ j ∈ Finset.range K, adjacent g slope m o i K a j

/-- There are no higher intersection corrections. Every occurrence
in a stack of multiplicity h contributes once to the first span or
one of the h-1 adjacent intersections. -/
theorem sweep (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (fit : radius i ≤ traceRadius) (K : ℕ) (a : ℕ × ℕ) :
    work g slope m o i K a =
      addr (m a.2) i 0 - addr (m a.2) i K + overlaps g slope m o i K a := by
  let v := addr (m a.2) i
  have tel (n : ℕ) : (∑ j ∈ Finset.range n, (v j - v (j+1))) = v 0 - v n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have lo : v (n+1) ≤ v n := addr_anti _ _ (Nat.le_succ _)
      have hi : v n ≤ v 0 := addr_anti _ _ (Nat.zero_le _)
      rw [Finset.sum_range_succ,ih]
      omega
  unfold work overlaps
  rw [Finset.sum_congr rfl (fun j hj => neighboring g slope m o fit a (Finset.mem_range.mp hj)),
      Finset.sum_add_distrib,tel]

theorem overlap_criterion (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
    ∃ B : ℕ, ∀ K, ∃ᶠ a in nested, overlaps g slope m o i K a ≤ B * (m a.2+2) := by
  rw [transfer C hs fit]
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨b,big⟩ := exists_nat_gt B
    refine ⟨b,fun K => (h K).mono fun a ha => ?_⟩
    have hi := ha.trans (mul_le_mul_of_nonneg_right big.le (by positivity))
    have hw : work g slope m o i K a ≤ b*(m a.2+2) := by exact_mod_cast hi
    rw [sweep g slope m o fit] at hw
    exact (Nat.le_add_left _ _).trans hw
  · rintro ⟨b,h⟩
    refine ⟨↑(b+1:ℕ),fun K => (h K).mono fun a ha => ?_⟩
    have one : addr (m a.2) i 0 ≤ m a.2 + 2 := by
      rw [addr,Nat.add_zero]
      exact address_fit (radius_positive _) fit
    have hi := Nat.add_le_add ((Nat.sub_le _ (addr (m a.2) i K)).trans one) ha
    rw [Nat.add_comm (m a.2+2),← Nat.succ_mul] at hi
    rw [sweep g slope m o fit]
    exact_mod_cast hi


end WilsonTicks
end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
