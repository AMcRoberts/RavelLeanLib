import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingDisplacements

/-! # Disjoint first-passage windows on the original history -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open UV.Recut UV.Recut.SpectralBalance
noncomputable section

def potential (ν : History.Law) (i a : ℕ) :=
  (count ν i a * radius (i+a))^2

def width (i a d : ℕ) := (d:ℝ) * radius (i+a)

def window (ν : History.Law) (i a d : ℕ) :=
  0 < d ∧ d ≤ i+a+1 ∧ a ∈ free ν i (a+d-1)

variable {ν : History.Law} {i a d K : ℕ}

theorem choose_window (ν : History.Law) (i : ℕ) (lt : a < K) :
    ∃ d, window ν i a d ∧ a+d ≤ K ∧
      (a+d < K → d = i+a+1 ∨ caught ν i a (a+d)) := by
  classical
  let w := (Finset.range (K+1)).filter (fun n => window ν i a n ∧ a+n ≤ K)
  have one : 1 ∈ w := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by omega,by omega,free_iff.mpr ⟨by omega,?_⟩⟩,by omega⟩
    rintro ⟨h,hk,ah,_⟩
    omega
  let d := w.max' ⟨1,one⟩
  obtain ⟨_,win,le⟩ := Finset.mem_filter.mp (show d ∈ w from Finset.max'_mem _ _)
  refine ⟨d,win,le,?_⟩
  intro more
  by_cases full : d = i+a+1
  · exact Or.inl full
  right
  by_contra miss
  have cap := win.2.1
  have next : d+1 ∈ w := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by omega,by omega,free_iff.mpr ⟨by omega,?_⟩⟩,by omega⟩
    rwa [show a+(d+1)-1=a+d by omega]
  exact Nat.not_succ_le_self d (Finset.le_max' w _ next)

theorem potential_after
    (stop : d = i+a+1 ∨ caught ν i a (a+d))
    (paidBefore : ∀ j ≤ a, caught ν i a (a+d) → caught ν i j (a+d)) :
    potential ν i (a+d) ≤ 4 * width i a d ^ 2 := by
  have pop : count ν i (a+d) ≤ 2*(d:ℝ) := by
    rcases stop with full|hit
    · apply (elementary ν i (a+d)).trans
      exact_mod_cast (show a+d+1 ≤ 2*d by omega)
    · have zero : inherited ν i a d = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [live,if_pos (paidBefore j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hit)]
      have b := fresh ν i a d
      rw [zero] at b
      linarith [Nat.cast_nonneg (α := ℝ) d]
  have nn : 0 ≤ count ν i (a+d) :=
    Finset.sum_nonneg fun j _ => (bounds ν i j (a+d)).1
  have p := radius_positive (i+(a+d))
  have b := mul_le_mul pop (radius_anti (show i+a ≤ i+(a+d) by omega)) p.le
    (by positivity)
  unfold potential width
  apply (pow_le_pow_left₀ (mul_nonneg nn p.le) b 2).trans
  exact le_of_eq (by ring)

theorem window_cost (ν : History.Law) (i a d : ℕ) :
    costAt ν i (a+d) - costAt ν i a ≤ potential ν i a + 2 * width i a d ^ 2 := by
  change (∑ k ∈ Finset.range (a+d), tick (i+k) * count ν i k) -
    (∑ k ∈ Finset.range a, tick (i+k) * count ν i k) ≤ _
  rw [Finset.sum_range_add,add_sub_cancel_left]
  let R := radius (i+a)
  have rp : 0 < R := radius_positive _
  have cn : 0 ≤ count ν i a := Finset.sum_nonneg fun j _ => (bounds ν i j a).1
  have b (h : ℕ) (hh : h ∈ Finset.range d) :
      tick (i+(a+h)) * count ν i (a+h) ≤ R^2 * (count ν i a + d) := by
    have hd : (h:ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hh).le
    have t : tick (i+(a+h)) ≤ R^2 := by
      rw [tick_eq,sq]
      exact mul_le_mul (radius_anti (by omega)) (radius_anti (by omega))
        (radius_positive _).le rp.le
    have c := (fresh ν i a h).trans (add_le_add (inherited_bound ν i a h) hd)
    exact mul_le_mul t c (Finset.sum_nonneg fun j _ => (bounds ν i j (a+h)).1)
      (sq_nonneg _)
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (d:ℝ) * (R^2 * (count ν i a + d)) ≤
    (count ν i a * R)^2 + 2 * ((d:ℝ)*R)^2
  nlinarith only [sq_nonneg ((count ν i a - d)*R),
    sq_nonneg (count ν i a*R),sq_nonneg ((d:ℝ)*R)]

/-- The price of every window of depth at most C times the square root
of its starting denominator comes from a single telescoping collar. -/
theorem root_collar {C : ℝ} (cp : 0 ≤ C) (cap : d ≤ i+a+1)
    (depth : (d:ℝ) ≤ C * Real.sqrt ((i+a:ℕ)+1:ℝ)) :
    width i a d ^ 2 ≤ 4*C*(Real.sqrt (radius (i+a)) -
      Real.sqrt (radius (i+(a+d)))) := by
  let x : ℝ := ↑(i+a:ℕ)+1
  let u := Real.sqrt x
  let v := Real.sqrt (x+d)
  have xp : 0 < x := by unfold x; positivity
  have up : 0 < u := Real.sqrt_pos.mpr xp
  have vp : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have uu : u^2 = x := Real.sq_sqrt xp.le
  have vv : v^2 = x+d := Real.sq_sqrt (by positivity)
  have dx : (d:ℝ) ≤ x := by unfold x; exact_mod_cast cap
  have cmp : v*(u+v) ≤ 4*x := by nlinarith [sq_nonneg (v-u)]
  have diff : (v-u)*(u+v) = (d:ℝ) := by nlinarith
  have vu : u ≤ v := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have p : (d:ℝ)^2 ≤ C*u*(v-u)*(u+v) := by
    rw [mul_assoc (C*u),diff,sq]
    exact mul_le_mul_of_nonneg_right depth (by positivity)
  have q := mul_le_mul_of_nonneg_left cmp (show 0 ≤ C*u*u*(v-u) from
    mul_nonneg (by positivity) (sub_nonneg.mpr vu))
  have e : (↑(i+(a+d):ℕ):ℝ)+1 = x+d := by unfold x; push_cast; ring
  unfold width radius
  rw [e,Real.sqrt_inv,Real.sqrt_inv]
  change ((d:ℝ)*x⁻¹)^2 ≤ 4*C*(u⁻¹-v⁻¹)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right p (mul_nonneg up.le vp.le),q,
    congrArg (fun y => 4*C*y*(v-u)*x) uu]

open MeasureTheory YangMills Bands.Wordwise
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}

theorem earlier (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) {j : ℕ} (ja : j ≤ a)
    (h : caught C.law i a (a+d)) : caught C.law i j (a+d) := by
  obtain ⟨k,hk,ak,vis,hit⟩ := h
  have le : i+j+1 ≤ i+a+1 := by omega
  have b := (threshold_span ((radius_anti (show i ≤ i+j+1 by omega)).trans fit) le).1
  have nn : (↑(i+j+1:ℕ):ℝ) ≤ ↑(i+a+1:ℕ) := by exact_mod_cast le
  have t : threshold (i+j+1) ≤ threshold (i+a+1) := by linarith
  refine ⟨k,hk,ja.trans ak,vis,lt_of_le_of_lt ?_ hit⟩
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right t (tick_pos _).le))
    ((radius_positive _).trans vis).le

/-- The long windows are selected by the construction, with no prescribed
matching schedule. Their indices represent actual unpaid histories. -/
theorem disjoint_payment (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) {M : ℝ} (mp : 0 ≤ M) (K a : ℕ) (le : a ≤ K) :
    ∃ L : List (ℕ × ℕ),
      (∀ w ∈ L, a ≤ w.1 ∧ w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧
        M * Real.sqrt ((i+w.1:ℕ)+1:ℝ) < w.2) ∧
      L.Pairwise (fun w z => w.1+w.2 ≤ z.1) ∧
      costAt C.law i K - costAt C.law i a ≤ potential C.law i a +
        24*M*(Real.sqrt (radius (i+a)) - Real.sqrt (radius (i+K))) +
        6*(L.map (fun w => width i w.1 w.2 ^ 2)).sum := by
  by_cases same : a = K
  · subst a
    refine ⟨[],by simp,by simp,?_⟩
    simp [potential,sq_nonneg]
  obtain ⟨d,win,bound,stop⟩ := choose_window C.law i (show a < K by omega)
  have pos := win.1
  obtain ⟨L,mem,order,tail⟩ := disjoint_payment C fit mp K (a+d) bound
  have base := window_cost C.law i a d
  have mid : costAt C.law i K - costAt C.law i a ≤ potential C.law i a +
      6*width i a d ^ 2 + 24*M*(Real.sqrt (radius (i+(a+d))) -
        Real.sqrt (radius (i+K))) + 6*(L.map (fun w => width i w.1 w.2 ^ 2)).sum := by
    rcases bound.eq_or_lt with eq|lt
    · rw [eq] at base ⊢
      have nn : 0 ≤ (L.map (fun w => width i w.1 w.2 ^ 2)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
        exact sq_nonneg _
      linarith only [base,nn,sq_nonneg (width i a d)]
    · have p := potential_after (ν := C.law) (i := i) (a := a) (d := d) (stop lt) (fun _ h => earlier C fit h)
      linarith only [base,tail,p]
  have rest (w) (hw : w ∈ L) := mem w hw
  by_cases short : (d:ℝ) ≤ M * Real.sqrt ((i+a:ℕ)+1:ℝ)
  · refine ⟨L,?_,order,?_⟩
    · intro w hw
      exact ⟨(Nat.le_add_right a d).trans (rest w hw).1,(rest w hw).2⟩
    · have small := root_collar mp win.2.1 short
      linarith only [mid,small]
  · refine ⟨(a,d)::L,?_,List.pairwise_cons.mpr ⟨fun w hw => (rest w hw).1,order⟩,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨le_rfl,bound,win,lt_of_not_ge short⟩
      · exact ⟨(Nat.le_add_right a d).trans (rest w hw).1,(rest w hw).2⟩
    · simp only [List.map_cons,List.sum_cons]
      have step := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (radius_anti (show i+a ≤ i+(a+d) by omega))) mp
      linarith only [mid,step]
termination_by K-a
decreasing_by omega

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
