import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingWindows

/-! # Payment across disjoint Wilson windows by the logarithmic collar

The estimate includes windows longer than every fixed power D^(1-ε)
at sufficiently large denominators D. All prices are on the original row.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open MeasureTheory YangMills Bands.Wordwise
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
variable {ν : History.Law} {i a d K : ℕ} {M : ℝ}

theorem width_clock (cap : d ≤ i+a+1) :
    0 ≤ width i a d ∧ width i a d ≤ 1 ∧
    width i a d ≤ 2*(SpectralBalance.depth (i+(a+d)) - SpectralBalance.depth (i+a)) ∧
    SpectralBalance.depth (i+(a+d)) - SpectralBalance.depth (i+a) ≤ width i a d := by
  let x := (↑(i+a:ℕ):ℝ)+1
  have xp : 0 < x := by unfold x; positivity
  have nn : 0 ≤ (d:ℝ) := by positivity
  have y := add_pos_of_pos_of_nonneg xp nn
  have le : (d:ℝ) ≤ x := by unfold x; exact_mod_cast cap
  have e : (↑(i+(a+d):ℕ):ℝ)+1 = x+d := by unfold x; push_cast; ring
  have u := Real.log_le_sub_one_of_pos (div_pos y xp)
  have l := Real.log_le_sub_one_of_pos (div_pos xp y)
  rw [Real.log_div y.ne' xp.ne',show (x+d)/x = 1+d/x by field_simp] at u
  rw [Real.log_div xp.ne' y.ne',show x/(x+d) = 1-d/(x+d) by field_simp; ring] at l
  have cmp : (d:ℝ)/x ≤ 2*(d/(x+d)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left le nn]
  unfold SpectralBalance.depth width radius
  simp only [inv_inv,e,← div_eq_mul_inv]
  change 0 ≤ (d:ℝ)/x ∧ (d:ℝ)/x ≤ 1 ∧
    (d:ℝ)/x ≤ 2*(Real.log (x+d) - Real.log x) ∧
    Real.log (x+d) - Real.log x ≤ (d:ℝ)/x
  exact ⟨div_nonneg nn xp.le,(div_le_one xp).mpr le,by linarith,by linarith⟩

theorem log_collar (fit : radius i ≤ traceRadius)
    (cap : d ≤ i+a+1) (mp : 0 ≤ M)
    (small : width i a d * SpectralBalance.depth (i+a)^2 ≤ M) :
    width i a d ^ 2 ≤ 4*M*((SpectralBalance.depth (i+a))⁻¹ - (SpectralBalance.depth (i+(a+d)))⁻¹) := by
  obtain ⟨wp,one,lo,hi⟩ := width_clock cap
  have p := depth_one ((radius_anti (Nat.le_add_right i a)).trans fit)
  have xp := zero_lt_one.trans_le p
  have yp := xp.trans_le (depth_mono (show i+a ≤ i+(a+d) by omega))
  have yy : SpectralBalance.depth (i+(a+d)) ≤ 2*SpectralBalance.depth (i+a) := by linarith
  have b := mul_le_mul_of_nonneg_left yy (mul_nonneg (sq_nonneg (width i a d)) xp.le)
  have c := mul_le_mul_of_nonneg_left small wp
  have f := mul_le_mul_of_nonneg_left lo mp
  field_simp
  linarith only [b,c,f]

abbrev Ordered (L : List (ℕ × ℕ)) :=
  L.Pairwise (fun w z => w.1+w.2 ≤ z.1)

def bill (i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map (fun w => width i w.1 w.2 ^ 2)).sum

theorem pay_collar (i : ℕ) (P : ℕ → ℝ) (mono : Antitone P)
    (L : List (ℕ × ℕ)) (order : Ordered L) (le : a ≤ K)
    (pay : ∀ w ∈ L, a ≤ w.1 ∧ w.1+w.2 ≤ K ∧
      width i w.1 w.2 ^ 2 ≤ P w.1 - P (w.1+w.2)) :
    bill i L ≤ P a - P K := by
  induction L generalizing a with
  | nil => simpa [bill] using sub_nonneg.mpr (mono le)
  | cons w L ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨start,stop,price⟩ := pay w List.mem_cons_self
    have tail := ih rest stop (fun z hz =>
      ⟨before z hz,(pay z (List.mem_cons_of_mem _ hz)).2⟩)
    change width i w.1 w.2 ^ 2 + bill i L ≤ _
    linarith only [tail,price,mono start]

theorem all_windows (i : ℕ) (L : List (ℕ × ℕ)) (order : Ordered L)
    (inside : ∀ w ∈ L, w.1+w.2 ≤ K ∧ w.2 ≤ i+w.1+1) :
    bill i L ≤ 2*(SpectralBalance.depth (i+K) - SpectralBalance.depth i) := by
  let P := fun n => -2*SpectralBalance.depth (i+n)
  have mono : Antitone P := by
    intro j k le
    unfold P
    linarith only [depth_mono (Nat.add_le_add_left le i)]
  have e : 2*(SpectralBalance.depth (i+K) - SpectralBalance.depth i) = P 0 - P K := by unfold P; rw [Nat.add_zero]; ring
  rw [e]
  refine pay_collar i P mono L order (Nat.zero_le K) ?_
  intro w hw
  obtain ⟨stop,cap⟩ := inside w hw
  obtain ⟨wp,one,lo,_⟩ := width_clock cap
  refine ⟨Nat.zero_le _,stop,?_⟩
  unfold P
  nlinarith only [lo,mul_le_mul_of_nonneg_left one wp]

theorem log_windows (fit : radius i ≤ traceRadius) (mp : 0 ≤ M)
    (L : List (ℕ × ℕ)) (order : Ordered L)
    (inside : ∀ w ∈ L, w.1+w.2 ≤ K ∧ w.2 ≤ i+w.1+1 ∧
      width i w.1 w.2 * SpectralBalance.depth (i+w.1)^2 ≤ M) :
    bill i L ≤ 4*M*((SpectralBalance.depth i)⁻¹ - (SpectralBalance.depth (i+K))⁻¹) := by
  let P := fun n => 4*M*(SpectralBalance.depth (i+n))⁻¹
  have mono : Antitone P := by
    intro j k le
    have jp := zero_lt_one.trans_le (depth_one ((radius_anti (Nat.le_add_right i j)).trans fit))
    exact mul_le_mul_of_nonneg_left (inv_anti₀ jp (depth_mono (Nat.add_le_add_left le i)))
      (by positivity)
  have e : 4*M*((SpectralBalance.depth i)⁻¹ - (SpectralBalance.depth (i+K))⁻¹) = P 0 - P K := by
    unfold P
    rw [Nat.add_zero,mul_sub]
  rw [e]
  refine pay_collar i P mono L order (Nat.zero_le K) ?_
  intro w hw
  obtain ⟨stop,cap,small⟩ := inside w hw
  refine ⟨Nat.zero_le _,stop,?_⟩
  unfold P
  rw [← mul_sub]
  exact log_collar fit cap mp small


theorem bill_split (i : ℕ) (L : List (ℕ × ℕ)) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    bill i L = bill i (L.filter fun w => decide (p w)) +
      bill i (L.filter fun w => !decide (p w)) := by
  unfold bill
  induction L with
  | nil => simp
  | cons w L ih =>
    by_cases hw : p w <;> simp [hw,ih] <;> ring

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}

/-- A window witnesses a failure of the physical secant test on each of
its internal edges. The final edge can pay and is excluded here. -/
theorem window_reads (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (win : window C.law i a d)
    {k : ℕ} (lo : a ≤ k) (hi : k+1 < a+d) :
    observed C.law i k ≤ threshold (i+a+1) := by
  apply le_of_not_gt
  intro h
  obtain ⟨b,bk,hit⟩ := (last_edge C hs fit).mpr ⟨lo,h⟩
  exact (free_iff.mp win.2.2).2 ⟨b,by omega,hit⟩

theorem actual_payment (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (mp : 0 ≤ M) (K : ℕ) :
    ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧
        M < width i w.1 w.2 * SpectralBalance.depth (i+w.1)^2 ∧
        ∀ k, w.1 ≤ k → k+1 < w.1+w.2 →
          observed C.law i k ≤ threshold (i+w.1+1)) ∧
      bill i L ≤ 2*(SpectralBalance.depth (i+K) - SpectralBalance.depth i) ∧
      costAt C.law i K ≤ radius i ^ 2 +
        24*M*((SpectralBalance.depth i)⁻¹ - (SpectralBalance.depth (i+K))⁻¹) +
        6*bill i L := by
  classical
  obtain ⟨T,mem,ord,cost⟩ := disjoint_payment C fit (le_refl (0:ℝ)) K 0 (Nat.zero_le _)
  let small (w : ℕ × ℕ) := width i w.1 w.2 * SpectralBalance.depth (i+w.1)^2 ≤ M
  let short := T.filter fun w => decide (small w)
  let long := T.filter fun w => !decide (small w)
  have so : Ordered short := ord.filter _
  have lo : Ordered long := ord.filter _
  have paid : bill i short ≤ 4*M*((SpectralBalance.depth i)⁻¹ -
      (SpectralBalance.depth (i+K))⁻¹) := by
    apply log_windows fit mp short so
    intro w hw
    obtain ⟨h,p⟩ := List.mem_filter.mp hw
    obtain ⟨_,endpt,win,_⟩ := mem w h
    exact ⟨endpt,win.2.1,of_decide_eq_true p⟩
  refine ⟨long,lo,?_,all_windows i long lo ?_,?_⟩
  · intro w hw
    obtain ⟨h,p⟩ := List.mem_filter.mp hw
    obtain ⟨_,endpt,win,_⟩ := mem w h
    have large : ¬ small w := by simpa using p
    exact ⟨endpt,win,lt_of_not_ge large,fun _ l r => window_reads C hs fit win l r⟩
  · intro w hw
    obtain ⟨_,endpt,win,_⟩ := mem w (List.mem_filter.mp hw).1
    exact ⟨endpt,win.2.1⟩
  · have initial : potential C.law i 0 ≤ radius i ^ 2 := by
      have h := elementary C.law i 0
      simp only [Nat.cast_zero,zero_add] at h
      have nn : 0 ≤ count C.law i 0 :=
        Finset.sum_nonneg fun j _ => (bounds C.law i j 0).1
      simp only [potential,Nat.add_zero]
      exact pow_le_pow_left₀ (mul_nonneg nn (radius_positive _).le)
        (mul_le_of_le_one_left (radius_positive _).le h) _
    have split : bill i T = bill i short + bill i long := bill_split i T small
    have z : costAt C.law i 0 = 0 := by simp [costAt]
    rw [z,sub_zero,mul_zero,zero_mul,add_zero] at cost
    change costAt C.law i K ≤ potential C.law i 0 + 6 * bill i T at cost
    linarith only [cost,initial,split,paid]

theorem triangle_population (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (win : window C.law i a d) {h : ℕ} (lt : h < d) :
    (h:ℝ)+1 ≤ count C.law i (a+h) := by
  have sub : Finset.Icc a (a+h) ⊆ free C.law i (a+h) := by
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    refine free_iff.mpr ⟨hi,?_⟩
    intro hit
    have atEnd : caught C.law i j (j+(a+d-1-j)) := by
      obtain ⟨n,nk,hp⟩ := hit
      exact ⟨n,by omega,hp⟩
    have paid := earlier C fit lo atEnd
    rw [show j+(a+d-1-j)=a+d-1 by omega] at paid
    exact (free_iff.mp win.2.2).2 paid
  have sz := Finset.card_le_card sub
  rw [Nat.card_Icc] at sz
  rw [population]
  exact_mod_cast (show h+1 ≤ (free C.law i (a+h)).card by omega)

theorem triangle_price (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (win : window C.law i a d) :
    width i a d ^ 2 ≤ 8 * (costAt C.law i (a+d) - costAt C.law i a) := by
  let R := radius (i+a)
  have rp : 0 < R := radius_positive _
  have rad (j : ℕ) (hj : j ≤ i+a+d) : R/2 ≤ radius j := by
    have cap := win.2.1
    have le : (j:ℝ)+1 ≤ 2*(↑(i+a:ℕ)+1:ℝ) := by
      exact_mod_cast (show j+1 ≤ 2*(i+a+1) by omega)
    unfold R radius
    field_simp
    linarith
  have each (h : ℕ) (hh : h ∈ Finset.range d) :
      (R/2)^2*((h:ℝ)+1) ≤ tick (i+(a+h))*count C.law i (a+h) := by
    have lt := Finset.mem_range.mp hh
    have t : (R/2)^2 ≤ tick (i+(a+h)) := by
      rw [sq,tick_eq]
      exact mul_le_mul (rad _ (by omega)) (rad _ (by omega)) (by positivity)
        (radius_positive _).le
    exact mul_le_mul t (triangle_population C fit win lt) (by positivity) (tick_pos _).le
  have tri (n : ℕ) : (n:ℝ)^2 ≤ 2 * ∑ h ∈ Finset.range n, ((h:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have p := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at p
  change ((d:ℝ)*R)^2 ≤ 8*((∑ k ∈ Finset.range (a+d), tick (i+k) * count C.law i k) -
    (∑ k ∈ Finset.range a, tick (i+k) * count C.law i k))
  rw [Finset.sum_range_add,add_sub_cancel_left]
  linarith only [p,mul_le_mul_of_nonneg_left (tri d) (sq_nonneg R)]

theorem disjoint_lower (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (L : List (ℕ × ℕ)) (ord : Ordered L)
    (inside : ∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2) :
    bill i L ≤ 8 * costAt C.law i K := by
  let P := fun n => -8*costAt C.law i n
  have mono : Antitone P := by
    intro x y xy
    have s : costAt C.law i x ≤ costAt C.law i y := by
      change (∑ k ∈ Finset.range x, tick (i+k) * count C.law i k) ≤
        ∑ k ∈ Finset.range y, tick (i+k) * count C.law i k
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono xy)
        (fun k _ _ => mul_nonneg (tick_pos _).le
          (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1))
    exact mul_le_mul_of_nonpos_left s (by norm_num)
  have e : 8 * costAt C.law i K = P 0 - P K := by
    have z : costAt C.law i 0 = 0 := by simp [costAt]
    unfold P
    rw [z]
    ring
  rw [e]
  refine pay_collar i P mono L ord (Nat.zero_le K) ?_
  intro w hw
  obtain ⟨stop,win⟩ := inside w hw
  refine ⟨Nat.zero_le _,stop,?_⟩
  unfold P
  linarith only [triangle_price C fit win]

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
