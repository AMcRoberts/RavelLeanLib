import research.CausalCylinderReturns

/-! Decay of motion across native returns on the selected Wilson record. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {s : Set ℝ}

open UV.Recut UV.Recut.SpectralBalance Waiting

open PisotSpec.AdelicSadic
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {d : ℕ} [NeZero d] {E : Family d} (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
local notation "C" => canonicalCtx E

variable {y : (canonicalCtx E).GroupSpace} {i : ℕ}
    (T : ReturnClock seq hd axis y i)

theorem visit_order : Monotone T.visit := by
  intro a b le
  obtain ⟨n,bn,nt,hit⟩ := (T.first b (T.visit b)).mp le_rfl
  refine (T.first a (T.visit b)).mpr ⟨n,le.trans_lt bn,nt,?_⟩
  rintro ⟨v,bad,eq⟩
  exact hit ⟨v,fun h => bad (nested seq _ (T.order le) h),eq⟩

def waitPrice (j : ℕ) := tick (i+j) * ((T.visit j - j : ℕ) : ℝ)

theorem lag_square (j : ℕ) :
    lag (i+j) (i+T.visit j) ^ 2 ≤ 2 * ∑' k, waitPrice seq hd axis T (k+j) := by
  let n := T.visit j - j
  let r := radius (i+T.visit j)
  let H (k : ℕ) := (((n-k : ℕ) : ℝ)*r)^2
  have ej : j+n = T.visit j := Nat.add_sub_of_le (T.later j).le
  have e : lag (i+j) (i+T.visit j) ^ 2 = ∑ k ∈ Finset.range n, (H k - H (k+1)) := by
    rw [Finset.sum_range_sub',lag_eq,← ej]
    unfold H
    rw [Nat.sub_self,Nat.cast_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,
      Nat.sub_zero,← Nat.add_assoc,Nat.cast_add,add_sub_cancel_left,Nat.add_assoc,ej]
  have nn (k : ℕ) : 0 ≤ waitPrice seq hd axis T (k+j) :=
    mul_nonneg (tick_pos _).le (Nat.cast_nonneg _)
  have s : Summable (fun k => waitPrice seq hd axis T (k+j)) :=
    (summable_nat_add_iff j).mpr T.paid
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.sum_le_tsum (Finset.range n)
    (fun k _ => nn k)) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have kn := Finset.mem_range.mp hk
  have last : i+(k+j)+1 ≤ i+T.visit j := by omega
  have hr : r^2 ≤ tick (i+(k+j)) := by
    rw [tick_eq,sq]
    exact mul_le_mul (radius_anti ((Nat.le_succ _).trans last)) (radius_anti last)
      (radius_positive _).le (radius_positive _).le
  have moved := visit_order seq hd axis T (Nat.le_add_left j k)
  have len : n-k ≤ T.visit (k+j) - (k+j) := by omega
  have a : H k - H (k+1) ≤ 2 * (r^2 * ((n-k : ℕ) : ℝ)) := by
    unfold H
    rw [show n-k = n-(k+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    apply sub_nonneg.mp
    ring_nf
    exact sq_nonneg r
  exact a.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hr (Nat.cast_le.mpr len) (Nat.cast_nonneg _) (tick_pos _).le) zero_le_two)


theorem relative_delay :
    Tendsto (fun j => ((T.visit j - j : ℕ) : ℝ) * radius (i+j)) atTop (𝓝 0) := by
  have tail := (tendsto_sum_nat_add (waitPrice seq hd axis T)).const_mul 2
  rw [mul_zero] at tail
  have sq0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail
    (fun j => sq_nonneg (lag (i+j) (i+T.visit j))) (lag_square seq hd axis T)
  have h := sq0.sqrt
  rw [Real.sqrt_zero] at h
  have z : Tendsto (fun j => lag (i+j) (i+T.visit j)) atTop (𝓝 0) :=
    h.congr fun j => Real.sqrt_sq (lag_nn (Nat.add_le_add_left (T.later j).le i))
  have v := z.div (z.const_sub 1) (by rw [sub_zero]; exact one_ne_zero)
  rw [zero_div] at v
  apply v.congr
  intro j
  rw [Pi.div_apply,show 1 - lag (i+j) (i+T.visit j) = radius (i+T.visit j) / radius (i+j) by
    rw [lag,sub_sub_cancel],lag_eq,Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub,
    Nat.cast_sub (T.later j).le,div_div_eq_mul_div,mul_right_comm,
    mul_div_cancel_right₀ _ (radius_positive _).ne']

theorem motion_tail (P : Schedule g slope m o) (S : Row g slope m o hm F)
    (hg : g.IsSimple) (hs : 0 < slope) (b l : ℕ) (fit : radius b ≤ traceRadius) :
    (∑ k ∈ Finset.range l, |P.motion (b+k)|)^2 ≤
      (l:ℝ) * (2*(1026^2+16^2)*radius b) := by
  let f := fun k => |P.motion (b+k)|
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range l) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans ?_ (P.square_tail hg hs S.pair.axial b fit)
  refine le_trans ?_ ((P.finite_variation_sq hg hs S.pair.axial b fit).sum_le_tsum
    (Finset.range l) (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine Finset.sum_le_sum fun k _ => ?_
  have pos := P.nonnegative hs S.pair.axial (b+k) ((radius_anti (Nat.le_add_right b k)).trans fit)
  dsimp only [f,Schedule.motion]
  rw [sq_abs,sub_sq,add_le_add_iff_right]
  exact sub_le_self _ (mul_nonneg (mul_nonneg zero_le_two pos.1) pos.2)


theorem return_motion (P : Schedule g slope m o) (S : Row g slope m o hm F)
    (hg : g.IsSimple) (hs : 0 < slope) :
    Tendsto (fun j => ∑ k ∈ Finset.range (T.visit j - j), |P.motion (i+j+k)|)
      atTop (𝓝 0) := by
  have lim := (relative_delay seq hd axis T).mul_const (2*(1026^2+16^2))
  rw [zero_mul] at lim
  have fit := radius_small.eventually (gt_mem_nhds radius_pos)
  have h := lim.sqrt
  rw [Real.sqrt_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [fit] with j small
  apply Real.le_sqrt_of_sq_le
  rw [mul_assoc,mul_comm (radius _)]
  exact motion_tail P S hg hs _ _ ((radius_anti (Nat.le_add_left j i)).trans small.le)

theorem return_difference (P : Schedule g slope m o) (S : Row g slope m o hm F)
    (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Tendsto (fun j => P.diagonal (i+T.visit j) - P.diagonal (i+j)) atTop (𝓝 0) := by
  have mono : Tendsto T.visit atTop atTop :=
    tendsto_atTop_mono (fun j => (T.later j).le) tendsto_id
  have e := (P.exchange_tail S.pair.axial i fit).1.of_abs.hasSum.tendsto_sum_nat
  have ex := (e.comp mono).sub e
  rw [sub_self] at ex
  have mot := return_motion seq hd axis T P S hg hs
  have inc : Tendsto (fun j => ∑ k ∈ Finset.range (T.visit j - j), P.motion (i+j+k))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mot
      (fun _ => norm_nonneg _) (fun j => norm_sum_le _ _)
  have total := ex.add inc
  rw [zero_add] at total
  apply total.congr
  intro j
  have eq := P.across (i+j) (T.visit j - j)
  rw [Nat.add_assoc i j, Nat.add_sub_of_le (T.later j).le] at eq
  rw [eq,add_left_inj]
  simp only [Function.comp_apply]
  conv_lhs =>
    lhs
    rw [← Nat.add_sub_of_le (T.later j).le,Finset.sum_range_add]
  rw [add_sub_cancel_left]
  simp only [Nat.add_assoc]


theorem return_uv (P : Schedule g slope m o) (S : Row g slope m o hm F)
    (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius) (b : ℝ) :
    Tendsto (fun j => P.diagonal (i+T.visit j)) atTop (𝓝 b) ↔ UVRead S.timeRead b := by
  rw [P.diagonal_law hg hs S.pair.axial,← tendsto_add_atTop_iff_nat (f := P.diagonal) i]
  have diff := return_difference seq hd axis T P S hg hs fit
  constructor
  · intro h
    have lim := h.sub diff
    rw [sub_zero] at lim
    exact lim.congr fun j => by rw [sub_sub_cancel,Nat.add_comm i j]
  · intro h
    have lim := diff.add h
    rw [zero_add] at lim
    exact lim.congr fun j => by rw [Nat.add_comm j i,sub_add_cancel]

theorem return_diagonal (K : Record (allWords D A) W S row base rows)
    (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Tendsto (fun j => diagonal K.law (i+T.visit j) - diagonal K.law (i+j))
      atTop (𝓝 0) := by
  obtain ⟨P⟩ := schedules hg hs S.pair.axial S.pair.spectral
  have e : Tendsto (fun j => P.diagonal j - diagonal K.law j) atTop (𝓝 0) := by
    simp_rw [exact_diagonal K]
    exact P.diagonal_error S.pair.axial
  have deep : Tendsto (fun j => i+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j i) tendsto_id
  have late := deep.comp (show Tendsto T.visit atTop atTop from
    tendsto_atTop_mono (fun j => (T.later j).le) tendsto_id)
  have h := ((return_difference seq hd axis T P S hg hs fit).sub (e.comp late)).add (e.comp deep)
  rw [sub_zero,add_zero] at h
  apply h.congr
  intro j
  simp only [Function.comp_apply]
  abel


/-- Every first-return clock on the record tests exactly the same
coefficient, including zero. No assumption about the sign of the
individual increments or summability of the Wilson cost is used. -/
theorem return_coefficient (K : Record (allWords D A) W S row base rows)
    (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius) (b : ℝ) :
    Tendsto (fun j => diagonal K.law (i+T.visit j)) atTop (𝓝 b) ↔ UVRead S.timeRead b := by
  rw [← diagonal_law K hg hs b,← tendsto_add_atTop_iff_nat (f := diagonal K.law) i]
  have diff := return_diagonal seq hd axis T K hg hs fit
  constructor
  · intro h
    have lim := h.sub diff
    rw [sub_zero] at lim
    exact lim.congr fun j => by rw [sub_sub_cancel,Nat.add_comm i j]
  · intro h
    have lim := diff.add h
    rw [zero_add] at lim
    exact lim.congr fun j => by rw [Nat.add_comm j i,sub_add_cancel]

theorem return_calibration (K : Record (allWords D A) W S row base rows)
    (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {b : ℝ} (bp : 0 < b)
    (reading : Tendsto (fun j => diagonal K.law (i+T.visit j)) atTop (𝓝 b)) :
    ∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / b) :=
  record_calibration K hg hs bp ((diagonal_law K hg hs b).mpr
    ((return_coefficient seq hd axis T K hg hs fit b).mp reading))

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.visit_order
#print axioms NativePisotInterface.Singular.Past.Wilson.lag_square
#print axioms NativePisotInterface.Singular.Past.Wilson.relative_delay
#print axioms NativePisotInterface.Singular.Past.Wilson.motion_tail
#print axioms NativePisotInterface.Singular.Past.Wilson.return_motion
#print axioms NativePisotInterface.Singular.Past.Wilson.return_difference
#print axioms NativePisotInterface.Singular.Past.Wilson.return_uv
#print axioms NativePisotInterface.Singular.Past.Wilson.return_diagonal
#print axioms NativePisotInterface.Singular.Past.Wilson.return_coefficient
#print axioms NativePisotInterface.Singular.Past.Wilson.return_calibration
