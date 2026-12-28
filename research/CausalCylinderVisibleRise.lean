import research.CausalCylinderRankDrop

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open UV.Recut UV.Recut.SpectralBalance
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {hm : StrictMono m} {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)

theorem omitted_order : AntitoneOn (Source.omitted B Q hg hs) (Set.Ioi 0) := by
  have sub := hidden_le B Q hg hs
  have int {t : ℝ} (p : 0 < t) := (energyRead_integrable B.E.cut p).mono_measure sub
  intro s sp t tp le
  apply integral_mono_ae (int tp) (int sp)
  have pos : ∀ᵐ e ∂hidden B Q hg hs, 0 ≤ e := by
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  filter_upwards [pos] with e he
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) he)

include B Q hs hg in
theorem visible_step {n : ℕ} (sm : radius n ≤ traceRadius) :
    reading g slope m o (n+1) - reading g slope m o n ≤ 1024 * radius n := by
  have p := radius_positive (n+1)
  have q := radius_positive n
  have le := radius_anti (Nat.le_succ n)
  have eq : radius (n+1) + radius (n+1) * radius n = radius n := by
    rw [mul_comm,← tick_eq,tick,add_sub_cancel]
  have step := physical_step hg hs S.pair.axial q.le p (eq.trans_le sm)
  rw [eq] at step
  have sub : limitPair S (n+1) - limitPair S n ≤ S.timeRead (radius (n+1)) - S.timeRead (radius n) := by
    rw [physical_pair B Q hs hg,physical_pair B Q hs hg,
      ← Source.clock_identity B Q hg hs p,← Source.clock_identity B Q hg hs q]
    conv_rhs => rw [add_sub_add_comm]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (omitted_order B Q hg hs p q le))
  have s := (mul_le_mul_of_nonneg_left sub (zoomWeight_pos p (le.trans_lt (sm.trans_lt radius_lt))).le).trans step
  rw [mul_sub] at s
  have nn : 0 ≤ limitPair S n := by rw [modal B Q hs];exact sq_nonneg _
  rw [exact_value B Q hs,price,price]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (zoomWeight_mono p le sm) nn) _).trans s

def adjusted (x : ℕ → ℝ) (n : ℕ) := x n * Real.exp (10 * radius n)

/-- The visible pair clears every previous eligible birth at this same cut. -/
def clearAt (S : Row g slope m o hm F) (n : ℕ) :=
  1 < limitPair S n ∧ ∀ b ≤ n, radius b ≤ traceRadius →
    Real.exp (threshold (b+1)*tick n) * limitPair S n < limitPair S (n+1)

theorem clear_of_jump {n : ℕ} (sm : radius n ≤ traceRadius)
    (vis : 1 < limitPair S n) (jump : adjusted (price S) n < adjusted (price S) (n+1)) :
    clearAt S n := by
  have p := zero_lt_one.trans vis
  have wp := zoomWeight_pos (radius_positive n) (sm.trans_lt radius_lt)
  have wq := zoomWeight_pos (radius_positive (n+1))
    ((radius_anti (Nat.le_succ n)).trans_lt (sm.trans_lt radius_lt))
  unfold adjusted price at jump
  have jp := mul_pos (mul_pos wp p) (Real.exp_pos (10*radius n))
  have q := pos_of_mul_pos_right (pos_of_mul_pos_left (jp.trans jump) (Real.exp_pos _).le) wq.le
  have diff := Real.log_lt_log jp jump
  rw [Real.log_mul (mul_pos wp p).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos wq q).ne' (Real.exp_pos _).ne',
      Real.log_mul wp.ne' p.ne',Real.log_mul wq.ne' q.ne',Real.log_exp,Real.log_exp] at diff
  have lo : tick n * threshold n ≤ clockPrice n := by
    rw [tick_eq,threshold,mul_comm (radius _),mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',mul_comm]
    exact clock_lower sm
  refine ⟨vis,?_⟩
  intro b le fit
  have bound : threshold (b+1) ≤ threshold n + 10 := by
    have earlier : threshold b ≤ threshold n := by
      exact (le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Nat.cast_le.mpr le)))).trans (Waiting.threshold_span fit le).1
    exact (entry_cost fit).trans (add_le_add_left earlier _)
  rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) p) q,
    Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_exp,mul_comm]
  have need := (mul_le_mul_of_nonneg_left bound (tick_pos _).le).trans
    (show tick n * (threshold n+10) ≤ clockPrice n + tick n*10 by
      rw [mul_add]; exact add_le_add_left lo _)
  refine (add_le_add_left need _).trans_lt ?_
  rw [clockPrice,tick,← sub_pos]
  exact (sub_pos.mpr diff).trans_eq (by ring)

#print axioms visible_step
#print axioms clear_of_jump

def heights (S : Row g slope m o hm F) :=
  {c : ℝ | ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
    (∀ᶠ n in (V : Filter ℕ), clearAt S n) ∧ Tendsto (price S) (V : Filter ℕ) (𝓝 c)}

def marks (x : ℕ → ℝ) :=
  {c : ℝ | ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧ Tendsto x (V : Filter ℕ) (𝓝 c)}

theorem adjusted_marks {x : ℕ → ℝ} {a : ℝ} (mem : a ∈ marks x) :
    a ∈ marks (adjusted x) := by
  obtain ⟨U,fine,lim⟩ := mem
  have h := lim.mul ((radius_small.mono_left fine).const_mul 10).rexp
  rw [mul_zero,Real.exp_zero,mul_one] at h
  exact ⟨U,fine,h⟩

theorem passage {x : ℕ → ℝ} {a b c : ℝ} (lo : a ∈ marks x) (hi : b ∈ marks x)
    (inside : c ∈ Set.Ioo a b) :
    ∃ᶠ n in atTop, adjusted x n < c ∧ c ≤ adjusted x (n+1) := by
  obtain ⟨U,fu,u⟩ := adjusted_marks lo
  obtain ⟨V,fv,v⟩ := adjusted_marks hi
  intro no
  obtain ⟨N,avoid⟩ := eventually_atTop.mp no
  obtain ⟨k,late,below⟩ := ((show ∀ᶠ k in (U : Filter ℕ), N ≤ k from
    fu (eventually_ge_atTop N)).and (u.eventually (gt_mem_nhds inside.1))).exists
  obtain ⟨r,kr,above⟩ := ((show ∀ᶠ r in (V : Filter ℕ), k ≤ r from
    fv (eventually_ge_atTop k)).and (v.eventually (lt_mem_nhds inside.2))).exists
  apply above.not_ge
  apply le_of_lt
  clear above
  induction r,kr using Nat.le_induction with
  | base => exact below
  | succ r hr ih => exact lt_of_not_ge fun h => avoid r (late.trans hr) ⟨ih,h⟩

include B Q hs hg in
theorem visited : ∀ᶠ n in atTop, price S n ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with n hn
  exact ⟨(ordered B Q hs n).1,(ordered B Q hs n).2.trans
    ((UV.trace_shape hg hs S.pair.axial S.pair.spectral).2.2.2 _ (radius_positive n) hn.le)⟩

include B Q hs hg in
theorem visible_interval {a b : ℝ} (lo : a ∈ marks (price S)) (hi : b ∈ marks (price S)) :
    Set.Ioo a b ⊆ heights S := by
  intro c inside
  have cp : 0 < c := by
    obtain ⟨U,fu,u⟩ := lo
    have nn : ∀ᶠ n in (U : Filter ℕ), 0 ≤ price S n := fu ((visited B Q hg hs).mono fun _ h => h.1)
    exact (ge_of_tendsto u nn).trans_lt inside.1
  let E := {n | adjusted (price S) n < c ∧ c ≤ adjusted (price S) (n+1)}
  let J := (atTop : Filter ℕ) ⊓ 𝓟 E
  have live : NeBot J := frequently_iff_neBot.mp (passage lo hi inside)
  let V := Ultrafilter.of J
  have fine : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le J).trans inf_le_left
  have cross : ∀ᶠ n in (V : Filter ℕ), adjusted (price S) n < c ∧ c ≤ adjusted (price S) (n+1) :=
    le_principal_iff.mp ((Ultrafilter.of_le J).trans inf_le_right)
  have fits := radius_small.eventually (gt_mem_nhds radius_pos)
  have low := ((tendsto_const_nhds (x := c)).div
    (((radius_small.comp (tendsto_add_atTop_nat 1)).const_mul 10).rexp) (Real.exp_pos _).ne').sub
      (radius_small.const_mul 1024)
  rw [mul_zero,Real.exp_zero,div_one,mul_zero,sub_zero] at low
  have lim : Tendsto (price S) (V : Filter ℕ) (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.mono_left fine) tendsto_const_nhds ?_ ?_
    · filter_upwards [cross,fine fits] with n h sm
      have s := visible_step B Q hg hs sm.le
      rw [exact_value B Q hs] at s
      have l := (div_le_iff₀ (Real.exp_pos (10 * radius (n+1)))).mpr h.2
      exact (sub_le_sub l le_rfl).trans (sub_le_comm.mp s)
    filter_upwards [cross] with n h
    exact (le_mul_of_one_le_right (ordered B Q hs n).1 (Real.one_le_exp
      (mul_nonneg (by norm_num) (radius_positive n).le))).trans h.1.le
  refine ⟨V,fine,?_,lim⟩
  have fineRad : Tendsto radius (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left fine,Eventually.of_forall radius_positive⟩
  have quiet := (Source.constant_limit 1).comp fineRad
  filter_upwards [cross,fine fits,quiet.eventually (gt_mem_nhds (half_pos cp)),
    lim.eventually (lt_mem_nhds (half_lt_self cp))] with n h sm q high
  apply clear_of_jump sm.le _ (h.1.trans_le h.2)
  exact lt_of_mul_lt_mul_left (q.trans high) (zoomWeight_pos (radius_positive n)
    (sm.trans radius_lt)).le

#print axioms visible_interval

include B Q hs hg in
theorem converge_iff : (heights S).Countable ↔
    ∃ c ∈ Set.Icc (0:ℝ) 1, Tendsto (price S) atTop (𝓝 c) := by
  constructor
  · intro few
    have uniq {a b : ℝ} (lo : a ∈ marks (price S)) (hi : b ∈ marks (price S)) : a = b :=
      le_antisymm
        (Cardinal.Real.Ioo_countable_iff.mp (few.mono (visible_interval B Q hg hs hi lo)))
        (Cardinal.Real.Ioo_countable_iff.mp (few.mono (visible_interval B Q hg hs lo hi)))
    have cluster (V : Ultrafilter ℕ) (fine : (V : Filter ℕ) ≤ atTop) :
        ∃ c ∈ Set.Icc (0:ℝ) 1, Tendsto (price S) (V : Filter ℕ) (𝓝 c) :=
      isCompact_Icc.ultrafilter_le_nhds (V.map (price S)) (by
        change Filter.map _ (V : Filter ℕ) ≤ 𝓟 _
        exact le_principal_iff.mpr (eventually_map.mpr (fine (visited B Q hg hs))))
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have fine : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨c,mem,lim⟩ := cluster U fine
    refine ⟨c,mem,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
    intro V below
    obtain ⟨a,_,hit⟩ := cluster V below
    rw [← uniq (a := a) (b := c) ⟨V,below,hit⟩ ⟨U,fine,lim⟩]
    exact hit
  rintro ⟨c,_,lim⟩
  refine (Set.countable_singleton c).mono ?_
  rintro a ⟨U,fine,_,hit⟩
  exact tendsto_nhds_unique hit (lim.mono_left fine)

def signalPresent (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, b ≤ reading g slope m o n

include B Q hs hg in
theorem positive_iff :
    (heights S).Countable ∧ signalPresent g slope m o ↔
      ∃ a : ℝ, 0 < a ∧ Tendsto (price S) atTop (𝓝 a) := by
  rw [converge_iff B Q hg hs,signalPresent,exact_value B Q hs]
  constructor
  · rintro ⟨⟨c,_,lim⟩,b,bp,high⟩
    exact ⟨c,bp.trans_le (isClosed_Ici.mem_of_frequently_of_tendsto high lim),lim⟩
  rintro ⟨a,ap,lim⟩
  have mem := isClosed_Icc.mem_of_tendsto lim (visited B Q hg hs)
  exact ⟨⟨a,mem,lim⟩,a/2,half_pos ap,(lim.eventually
    (le_mem_nhds (half_lt_self ap))).frequently⟩

#print axioms converge_iff
#print axioms positive_iff
end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section
open SpaceTime.Source LocalHull LocalHull.Tangent

theorem joint_from_clearance
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ slope : ℝ, ∃ hs : 0 < slope,
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        ((heights S).Countable ∧ signalPresent g slope m o) ∧
        ∀ c, ∀ pos : 0 < c, UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) →
          ReadingsAt B Q hg hs L pos) :
    JointExistence := by
  apply joint_from_pairs
  intro g hg
  obtain ⟨s,hs,A,W,h⟩ := input g hg
  refine ⟨s,hs,A,W,?_⟩
  intro m o r hm F S row base rows K B Q L
  obtain ⟨pay,trace,build⟩ := h K B Q L
  exact ⟨pay,(positive_iff B Q hg hs).mp trace,build⟩

#print axioms joint_from_clearance
end
end NativePisotInterface.Singular.Past.Wilson
