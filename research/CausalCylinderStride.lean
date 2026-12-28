import research.CausalCylinderSweep
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordAxisBound
import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonStride

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half stride stride_bound)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k b n d M i : ℕ}
local notation "L" => ravelLattice g slope N p

theorem stride_small (f : ℕ → ℝ) (a d i : ℕ) {K : ℝ}
    (h : ∀ j ≤ d, |f (i+j*a)| ≤ K) : |stride f a d i| ≤ 2^d*K := by
  induction d generalizing i with
  | zero => simpa only [stride,Nat.zero_mul,Nat.add_zero,pow_zero,one_mul] using h 0 le_rfl
  | succ d ih =>
    rw [stride.eq_2,pow_succ',mul_assoc,two_mul]
    refine (abs_sub _ _).trans (add_le_add (ih i fun j hj => h j (Nat.le_succ_of_le hj))
      (ih (i+a) ?_))
    intro j hj
    have q := h (j+1) (Nat.succ_le_succ hj)
    rwa [Nat.succ_mul,add_comm (j*a),← add_assoc] at q

theorem stride_recover (f : ℕ → ℝ) (a d i : ℕ) {K : ℝ} (kp : 0 ≤ K)
    (h : ∀ j, 1 ≤ j → j ≤ d → |f (i+j*a)| ≤ K) :
    |f i| ≤ |stride f a d i| + 2^d*K := by
  induction d generalizing i with
  | zero => exact le_add_of_nonneg_right (mul_nonneg (by norm_num) kp)
  | succ d ih =>
    have right : |stride f a d (i+a)| ≤ 2^d*K := by
      apply stride_small
      intro j hj
      have q := h (j+1) (Nat.succ_pos _) (Nat.succ_le_succ hj)
      rwa [Nat.succ_mul,add_comm (j*a),← add_assoc] at q
    have tri := abs_add_le (stride f a (d+1) i) (stride f a d (i+a))
    rw [stride.eq_2,sub_add_cancel] at tri
    refine (ih i fun j jp le => h j jp (Nat.le_succ_of_le le)).trans ?_
    rw [pow_succ',mul_assoc,two_mul,← add_assoc]
    exact add_le_add_left (tri.trans (add_le_add le_rfl right)) _

/-- If every stride meets an exceptional index, assign it the first
available multiplier and the corresponding exceptional site. -/
theorem free_stride {Y : Type} (A : Finset Y) (z : ℕ → Y)
    (inj : ∀ u ≤ d*M, ∀ v ≤ d*M, z u = z v → u = v)
    (small : d*A.card < M) :
    ∃ a ∈ Finset.Icc 1 M, ∀ j, 1 ≤ j → j ≤ d → z (j*a) ∉ A := by
  by_contra! bad
  let S := Finset.Icc 1 M
  have hits (a : ↥S) : ∃ j : Fin d, z ((j.val+1)*a.val) ∈ A := by
    obtain ⟨j,jp,le,h⟩ := bad a.val a.property
    exact ⟨⟨j-1,by omega⟩,by simpa only [Nat.sub_add_cancel jp] using h⟩
  choose j mark using hits
  let f : ↥S → Fin d × ↥A := fun a => (j a,⟨_,mark a⟩)
  have bound (a : ↥S) : ((j a).val+1)*a.val ≤ d*M :=
    Nat.mul_le_mul (j a).isLt (Finset.mem_Icc.mp a.property).2
  have fi : Function.Injective f := by
    intro a b eq
    have left : j a = j b := congrArg Prod.fst eq
    have same := inj _ (bound a) _ (bound b) (congrArg (fun x => x.2.val) eq)
    rw [left] at same
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) same)
  have le := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at le
  unfold S at le
  rw [Nat.card_Icc] at le
  omega


def movingSites (x : Sites g slope N p n) (y : Sites g slope N p (b+1)) (i : ℕ) :=
  CloverNative.join (CloverNative.advance x i) y

def coordinates (x : Sites g slope N p n) (y : Sites g slope N p (b+1)) (i : ℕ) :=
  ((tracePlacement L (n+b)).symm (movingSites (n := n) (b := b) x y i)).1

theorem coordinate_injective (x : Sites g slope N p n) (y : Sites g slope N p (b+1))
    (np : 0 < n) {i j R : ℕ} (room : Room g slope N p x R)
    (hi : i ≤ R) (hj : j ≤ R) (eq : coordinates x y i = coordinates x y j) : i = j := by
  let u := movingSites x y i
  let v := movingSites x y j
  have rel (a : Fin (n+b+1)) : u a - u 0 = v a - v 0 := by
    cases a using Fin.cases with
    | zero => rw [sub_self,sub_self]
    | succ l => exact congrFun eq l
  have anchor := rel (Fin.natAdd n (0 : Fin (b+1)))
  unfold u v movingSites CloverNative.join at anchor
  rw [Fin.append_right,Fin.append_right] at anchor
  have same : u 0 = v 0 := sub_right_inj.mp anchor
  let a : Fin n := ⟨0,np⟩
  have part := rel (Fin.castAdd (b+1) a)
  rw [same] at part
  have diff := sub_left_inj.mp part
  unfold u v movingSites CloverNative.join at diff
  rw [Fin.append_left,Fin.append_left] at diff
  have clock : tsite L i = tsite L j := add_left_cancel diff
  have len : (L).val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
  have limit := (room a).2
  have time := congrArg siteTime clock
  rw [siteTime_tsite (by omega),siteTime_tsite (by omega)] at time
  exact time

theorem coordinate_value (hs : 0 < slope) (x : Sites g slope N p n)
    (y : Sites g slope N p (b+1)) (i : ℕ) :
    |sweepingRead g slope N p x y i| ≤
      ‖entry g slope (pureWord (n+b+1)) N p (traceOffsets (coordinates x y i))‖ := by
  let z := movingSites x y i
  have eq : tracePlacement L (n+b) (coordinates x y i,z 0) = z :=
    (tracePlacement L (n+b)).apply_symm_apply z
  have shift : entry g slope (pureWord (n+b+1)) N p
      (tracePlacement L (n+b) (coordinates x y i,z 0)) =
      entry g slope (pureWord (n+b+1)) N p (traceOffsets (coordinates x y i)) :=
    moment_translate hs N p (basis ∘ pureWord (n+b+1)) _ _
  rw [← shift,eq]
  exact Complex.abs_re_le_norm _

def heavySteps (x : Sites g slope N p n) (y : Sites g slope N p (b+1)) (K R : ℕ) :=
  (Finset.range (R+1)).filter fun j => (K:ℝ) < |sweepingRead g slope N p x y j|

theorem stride_estimate
    {x : Sites g slope N p n} {y : Sites g slope N p (b+1)}
    {R K : ℕ}
    (fit : i+d*M ≤ R) (few : d*(heavySteps x y K R).card < M)
    {B : ℝ} (bp : 0 ≤ B)
    (dif : ∀ j ≤ d*M, |traceDiff (sweepingRead g slope N p x y) d (i+j)| ≤ B) :
    |sweepingRead g slope N p x y i| ≤ (M:ℝ)^d*B + 2^d*(K:ℝ) := by
  let a := heavySteps x y K R
  let z := fun u => i+u
  have inj : ∀ u ≤ d*M, ∀ v ≤ d*M, z u = z v → u = v :=
    fun _ _ _ _ eq => Nat.add_left_cancel eq
  obtain ⟨s,mem,safe⟩ := free_stride a z inj few
  have le := (Finset.mem_Icc.mp mem).2
  have low (j : ℕ) (jp : 1 ≤ j) (jd : j ≤ d) :
      |sweepingRead g slope N p x y (i+j*s)| ≤ (K:ℝ) := by
    have within := (Nat.add_le_add_left (Nat.mul_le_mul jd le) i).trans fit
    exact le_of_not_gt fun high => safe j jp jd (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le within),high⟩)
  refine (stride_recover _ s d i (Nat.cast_nonneg K) low).trans (add_le_add_left ?_ _)
  exact (stride_bound s d i fun j hj => dif j (hj.trans (Nat.mul_le_mul_left d le))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) d) bp)


def PowerSparse (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (k K s p : ℕ) :=
  let d := 4*(k+1)+s
  ∃ W : ℕ → ℕ, (∃ A > (0:ℝ), ∀ᶠ j in atTop,
    (W j : ℝ)^d * ((m j:ℝ)+2) ≤ A * ((m j:ℝ)+2)^s) ∧
    ∀ᶠ j in atTop, ∀ n b, n+b = k → 0 < n →
      ∀ x : Sites g slope (m j) p n, ∀ y : Sites g slope (m j) p (b+1),
      Function.Injective x → Function.Injective y →
      ∀ R, Room g slope (m j) p x R → Fits g slope (m j) p y →
      d*(heavySteps x y K R).card < W j

variable {m : ℕ → ℕ} {K s : ℕ}

theorem width_limit (hm : StrictMono m) {W : ℕ → ℕ} (thin : ∃ B > (0:ℝ), ∀ᶠ j in atTop,
      (W j : ℝ)^(4*(k+1)+s) * ((m j:ℝ)+2) ≤ B * ((m j:ℝ)+2)^s)
    (δ A : ℝ) (dp : 0 < δ) (ap : 0 < A) :
    let d := 4*(k+1)+s
    ∀ᶠ j in atTop, let N := m j
                    let M := W j
                    M ≤ ⌈δ * ((N:ℝ)+2)⌉₊ ∧
                    (M:ℝ)^d * (A * (family g slope).mesh N ^ s) ≤ 1 := by
  let d := 4*(k+1)+s
  obtain ⟨B,bp,small⟩ := thin
  have far : Tendsto (fun j : ℕ => (m j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
  filter_upwards [small,far.eventually_ge_atTop (B*A),far.eventually_ge_atTop (B/δ^d)]
    with j bound high large
  let D := (m j:ℝ)+2
  let M := W j
  have one : 1 ≤ D := le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two
  have pos := zero_lt_one.trans_le one
  have bd : (M:ℝ)^d * D ≤ B * D^s := bound
  constructor
  · have le : (M:ℝ) ≤ δ * D := by
      apply le_of_not_gt
      intro gt
      have strict := pow_lt_pow_left₀ gt (mul_nonneg dp.le pos.le) (show d ≠ 0 by unfold d; omega)
      apply (mul_lt_mul_of_pos_right strict pos).not_ge
      rw [mul_pow,mul_right_comm]
      have b : B ≤ δ^d * D := ((div_le_iff₀ (pow_pos dp d)).mp large).trans_eq (mul_comm _ _)
      exact bd.trans (mul_le_mul b (pow_le_pow_right₀ one (by unfold d; omega))
        (pow_nonneg pos.le _) (by positivity))
    exact Nat.cast_le.mp (le.trans (Nat.le_ceil _))
  · have mesh : (family g slope).mesh (m j) = D⁻¹ := by
      change ((↑(m j+2:ℕ) : ℝ))⁻¹ = _
      unfold D
      push_cast
      rfl
    rw [mesh,inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_one (pow_pos pos _)]
    apply le_of_mul_le_mul_right _ pos
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right bd ap.le).trans
      (by rw [mul_comm B, mul_assoc]; exact mul_le_mul_of_nonneg_left high (pow_nonneg pos.le _))

/-- The length of the chosen stride can depend on the large readings along
the actual translated line. The final cap is independent of the physical clearance. -/
theorem cut_cap (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (thin : PowerSparse g slope m k K s p) {δ : ℝ} (dp : 0 < δ) :
    let d := 4*(k+1)+s
    ∀ᶠ j in atTop, ∀ n b, n+b = k → 0 < n →
      ∀ x : Sites g slope (m j) p n, ∀ y : Sites g slope (m j) p (b+1),
      Function.Injective x → Function.Injective y →
      ∀ R i, Room g slope (m j) p x R → Fits g slope (m j) p y →
      let L₀ := ⌈δ*((m j:ℝ)+2)⌉₊
      L₀*d < i → i+2*(L₀*d) < R →
      |sweepingRead g slope (m j) p x y i| ≤ 1+2^d*(K:ℝ) := by
  obtain ⟨W,thin,lines⟩ := thin
  obtain ⟨C,cp,est⟩ := fixed_order_gain hg hs
  let d := 4*(k+1)+s
  let A := Real.sqrt (2*C^(k+1)) / δ^d
  have pos := zero_lt_one.trans_le cp
  have ap : 0 < A := by unfold A; positivity
  filter_upwards [hm.tendsto_atTop.eventually est,width_limit (k := k) (s := s) hm thin δ A dp ap,lines]
    with j cap ready line n b eq np x y xi yi R i room fit L₀ lo hi
  let M := W j
  have reach : d*M ≤ L₀*d :=
    (Nat.mul_comm d M).trans_le (Nat.mul_le_mul_right d ready.1)
  have gain := cap p n (b+1) R x y room fit δ dp s (by omega)
  simp only [← Nat.add_assoc n b 1,eq] at gain
  let B := A * (family g slope).mesh (m j) ^ s
  have nn : 0 ≤ B := mul_nonneg ap.le (pow_nonneg (by unfold WilsonFamily.mesh; positivity) _)
  have few : d*(heavySteps x y K R).card < M := line n b eq np x y xi yi R room fit
  have span : i+d*M ≤ R := by change i+2*(L₀*d) < R at hi; omega
  have dif : ∀ a ≤ d*M, |traceDiff (sweepingRead g slope (m j) p x y) d (i+a)| ≤ B := by
    intro a ha
    apply gain (i+a) (lo.trans_le (Nat.le_add_right _ _))
    change i+a+L₀*d < R
    change i+2*(L₀*d) < R at hi
    omega
  exact (stride_estimate span few nn dif).trans (add_le_add_left ready.2 _)


variable {l : ℕ+} {h : ℕ}

def middle (h b t : ℕ) := b+1 ≤ t ∧ t+b+2 ≤ h

def edgeClock (h b : ℕ) (e : Fin 4) (r : Fin (b+2)) :=
  ![r.val,h-1-r.val,h+r.val,2*h-1-r.val] e

theorem clock_class {u : ℕ} (lim : u < 2*h)
    (bad : ¬ middle h b u ∧ ¬ middle h b (2*h-1-u)) :
    ∃ e : Fin 4, ∃ r : Fin (b+2), u = edgeClock h b e r := by
  unfold middle at bad
  by_cases right : u < h
  · by_cases first : u < b+1
    · exact ⟨0,⟨u,by omega⟩,rfl⟩
    refine ⟨1,⟨h-1-u,by omega⟩,?_⟩
    change u = h-1-(h-1-u)
    omega
  by_cases last : 2*h-1-u < b+1
  · refine ⟨3,⟨2*h-1-u,by omega⟩,?_⟩
    change u = 2*h-1-(2*h-1-u)
    omega
  refine ⟨2,⟨u-h,by omega⟩,?_⟩
  change u = h+(u-h)
  omega

/-- A common translation places every slot in the interior of one
of the two halves, with at least one slot in each half. -/
theorem specified_plane (len : l.val = 2*h) (z : Fin d → Site l)
    {i j : Fin d} (gap : d*(4*(b+2)) < tickDistance (z i - z j)) :
    ∃ w : Site l, siteTime (z i + w) < h ∧ h ≤ siteTime (z j + w) ∧
      ∀ a, middle h b (siteTime (z a+w)) ∨ middle h b (siteTime (reflSite (z a+w))) := by
  let t := siteTime (z i - z j)
  let B := d*(4*(b+2))
  have lo : B < t := gap.trans_le (min_le_left _ _)
  have hi : B < l.val-t := gap.trans_le (min_le_right _ _)
  let s := fun a : Fin (B+1) => t-h+a.val
  have bounds (a : Fin (B+1)) : s a < h ∧ s a < t ∧ t ≤ s a+h := by
    unfold s
    omega
  let w := fun a => reflSite (tsite l (s a)) - z j
  have inj (u : Fin d) (a c : Fin (B+1))
      (eq : siteTime (z u+w a) = siteTime (z u+w c)) : a = c := by
    have same : (z u+w a) timeAxis = (z u+w c) timeAxis := ZMod.val_injective _ eq
    simp only [w,Pi.add_apply,Pi.sub_apply,reflSite_time,tsite,Pi.single_eq_same,
      add_right_inj,sub_left_inj,sub_right_inj] at same
    have q := congrArg ZMod.val same
    rw [ZMod.val_natCast_of_lt ((bounds a).1.trans_le (by omega)),
      ZMod.val_natCast_of_lt ((bounds c).1.trans_le (by omega))] at q
    exact Fin.ext (Nat.add_left_cancel q)
  have ok : ∃ a, ∀ u, middle h b (siteTime (z u+w a)) ∨
      middle h b (siteTime (reflSite (z u+w a))) := by
    by_contra! no
    have codes (a : Fin (B+1)) :
        ∃ u : Fin d, ∃ e : Fin 4, ∃ r : Fin (b+2), siteTime (z u+w a) = edgeClock h b e r := by
      obtain ⟨u,bad⟩ := no a
      rw [siteTime_refl,show l.val - 1 = 2*h - 1 from congrArg (· - 1) len] at bad
      exact ⟨u,clock_class ((siteTime_lt (z u+w a)).trans_eq len) bad⟩
    choose u e r read using codes
    let f := fun a => (u a,e a,r a)
    have fi : Function.Injective f := by
      intro a c eq
      obtain ⟨eu,ee,er⟩ := (show u a = u c ∧ e a = e c ∧ r a = r c from by
        simpa only [f,Prod.mk.injEq] using eq)
      apply inj (u a)
      rw [read,eu,ee,er,read]
    have card := Fintype.card_le_of_injective f fi
    simp only [Fintype.card_fin,Fintype.card_prod] at card
    exact Nat.not_succ_le_self B card
  obtain ⟨a,all⟩ := ok
  obtain ⟨sh,st,th⟩ := bounds a
  refine ⟨w a,?_,?_,all⟩
  · have eq : (z i+w a) timeAxis = ((t-s a-1:ℕ) : ZMod l.val) := by
      rw [show z i+w a = (z i-z j)+reflSite (tsite l (s a)) from by unfold w; abel,
        Pi.add_apply,reflSite_time,tsite,Pi.single_eq_same,← ZMod.natCast_zmod_val ((z i-z j) timeAxis),
        Nat.cast_sub (by omega : 1 ≤ t-s a),Nat.cast_sub st.le,Nat.cast_one]
      change (t : ZMod l.val) + _ = _
      abel
    rw [siteTime,eq,ZMod.val_natCast_of_lt (by omega)]
    omega
  rw [show z j+w a = reflSite (tsite l (s a)) from by unfold w; abel,
    siteTime_refl,siteTime_tsite (by omega)]
  omega


theorem common_plane (len : l.val = 2*h) (z : Fin d → Site l)
    {i j : Fin d} (gap : d*(4*(b+2)) < tickDistance (z i - z j)) :
    ∃ w : Site l, (∃ a, siteTime (z a + w) < h) ∧ (∃ a, h ≤ siteTime (z a + w)) ∧
      ∀ a, middle h b (siteTime (z a+w)) ∨ middle h b (siteTime (reflSite (z a+w))) := by
  obtain ⟨w,lo,hi,all⟩ := specified_plane len z gap
  exact ⟨w,⟨i,lo⟩,⟨j,hi⟩,all⟩

theorem divide_sites (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    (z : Sites g slope N p (k+1)) (inj : Function.Injective z) (σ : Equiv.Perm Axis) {i j : Fin (k+1)}
    (gap : (k+1)*(4*(M+2)) < tickDistance (permuteSite σ (z i) - permuteSite σ (z j))) :
    ∃ n b, n+b = k ∧ 0 < n ∧ ∃ x : Sites g slope N p n, ∃ y : Sites g slope N p (b+1),
      Function.Injective x ∧ Function.Injective y ∧ Room g slope N p x (2*M) ∧ Fits g slope N p y ∧
      ‖entry g slope (pureWord (k+1)) N p z‖ = |sweepingRead g slope N p x y M| := by
  have len : (L).val = 2*half N p := ravel_lattice_even slope N p
  obtain ⟨w,⟨a,ha⟩,⟨c,hc⟩,all⟩ := common_plane (b := M) len (fun i => permuteSite σ (z i)) gap
  let u := fun i => permuteSite σ (z i) + w
  let P := fun i => siteTime (u i) < half N p
  let n := Fintype.card {i // P i}
  let q := Fintype.card {i // ¬ P i}
  have np : 0 < n := Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
  have qp : 0 < q := Fintype.card_pos_iff.mpr ⟨⟨c,not_lt.mpr hc⟩⟩
  have total : n+q = k+1 := by
    unfold n q
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl P)).trans (Fintype.card_fin _)
  let b := q-1
  let A : Fin n ≃ {i // P i} := (Fintype.equivFin _).symm
  let B : Fin (b+1) ≃ {i // ¬ P i} :=
    (finCongr (show b+1=q by unfold b; omega)).trans (Fintype.equivFin _).symm
  let X := fun i => u (A i).val
  let Y := fun i => reflSite (u (B i).val)
  have pad : Padded g slope N p M X := by
    intro i
    have low : siteTime (u (A i).val) < half N p := (A i).property
    rcases all (A i).val with good|bad
    · exact good
    change middle (half N p) M (siteTime (reflSite (u (A i).val))) at bad
    rw [siteTime_refl] at bad
    unfold middle at bad
    omega
  have fy : Fits g slope N p Y := by
    intro i
    have high : ¬ siteTime (u (B i).val) < half N p := (B i).property
    have far : middle (half N p) M (siteTime (Y i)) := by
      apply (all (B i).val).resolve_left
      change ¬ middle (half N p) M (siteTime (u (B i).val))
      unfold middle
      omega
    unfold middle at far
    change 1 ≤ siteTime (Y i) ∧ siteTime (Y i)+2 ≤ half N p
    omega
  have ui : Function.Injective u := fun _ _ eq =>
    inj ((permuteSite σ).injective (add_right_cancel eq))
  have xi : Function.Injective (retreat X M) := fun _ _ eq =>
    A.injective (Subtype.ext (ui (sub_left_inj.mp eq)))
  have yi : Function.Injective Y := by
    intro i j eq
    have h := congrArg reflSite eq
    unfold Y at h
    rw [reflSite_reflSite,reflSite_reflSite] at h
    exact B.injective (Subtype.ext (ui h))
  refine ⟨n,b,by unfold b; omega,np,retreat X M,Y,xi,yi,pad.room,fy,?_⟩
  have eq : entry g slope (pureWord (k+1)) N p z =
      CloverNative.moment g slope N p (CloverNative.join X Y) := by
    rw [moved_entry hs _ z σ w]
    unfold CloverNative.moment WilsonFamily.finiteMoment
    apply integral_congr_ae
    filter_upwards with U
    let f := fun i => (family g slope).insertion N p (basis none) (u i) U
    simp only [pureWord,rotated_anchor hz]
    change (∏ i, f i) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype P f,← Equiv.prod_comp A (fun i => f i.val),
      ← Equiv.prod_comp B (fun i => f i.val)]
    conv_rhs => rw [Fin.prod_univ_add]
    simp only [CloverNative.join,Fin.append_left,Fin.append_right,Y,reflSite_reflSite]
    rfl
  rw [eq,sweepingRead,CloverNative.centered,joined_moment hz pad.fits fy,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]


def pairOf (e : Fin 2 → Fin d) (x : Points d) : Points 2 :=
  WithLp.toLp 2 (x.ofLp ∘ e)

theorem pair_clearance (e : Fin 2 → Fin d) (ne : e 1 ≠ e 0)
    {t : WilsonFamily.SeparatedTest d} (box : (family g slope).suitable p t) :
    ∃ s > (0:ℝ), ∀ N, ∀ z : Sites g slope N p d,
      t (locate (family g slope) N p z) ≠ 0 →
      ∃ σ : Equiv.Perm Axis, s * (2*((N:ℝ)+2)) ≤
        (tickDistance (permuteSite σ (z (e 1)) - permuteSite σ (z (e 0))) : ℝ) := by
  have c : Continuous (pairOf e) := by
    unfold pairOf
    simp only [Function.comp_def]
    fun_prop
  have nz (x : Points d) (hx : x ∈ tsupport t) :
      (boxWeight p (pairOf e x) : ℂ) ≠ 0 := by
    have diff : ∃ a, x (e 1) a ≠ x (e 0) a := by
      by_contra! same
      exact ne (t.tsupport_subset hx (by ext a; exact same a))
    obtain ⟨a,ha⟩ := diff
    have hi := (box_iff g slope t p).mp box x hx
    let H := (p:ℝ)+1
    have upper (i j : Fin d) : x i a - x j a < 2*H := by
      rw [two_mul,← sub_neg_eq_add]
      exact sub_lt_sub (hi i a).2 (hi j a).1
    have width : axisGap (pairOf e x) a < 2*H :=
      abs_lt.mpr ⟨neg_lt.mp (by rw [neg_sub]; exact upper _ _),upper _ _⟩
    have pos : 0 < axisGap (pairOf e x) a := abs_pos.mpr (sub_ne_zero.mpr ha)
    apply Complex.ofReal_ne_zero.mpr
    unfold boxWeight
    exact (Finset.sum_pos' (fun i _ => by positivity) ⟨a,Finset.mem_univ _,
      pow_pos (lt_min one_pos (lt_min pos (abs_pos.mpr (sub_pos.mpr width).ne'))) _⟩).ne'
  obtain ⟨B,bp,low⟩ := weight_floor t _
    (Complex.continuous_ofReal.comp ((boxWeight_cont p).comp c)) nz
  have ct : ContinuousAt (fun z : ℝ => 4*(2*z)^8) 0 := by fun_prop
  have near := (ct.continuousWithinAt (s := Set.Ioi 0)).tendsto.eventually
    (gt_mem_nhds (by simpa using bp : 4*(2*(0:ℝ))^8 < B))
  obtain ⟨s,sp,small⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and near).exists
  refine ⟨s,sp,fun N z live => ?_⟩
  let x := locate (family g slope) N p z
  have h : B ≤ ‖(boxWeight p (pairOf e x) : ℂ)‖ := low x (subset_tsupport _ live)
  rw [Complex.norm_real,Real.norm_of_nonneg (boxWeight_bounds _ _).1] at h
  obtain ⟨a,big⟩ := support_axis (g := g) (slope := slope) (N := N) (p := p)
    (s := s) (z ∘ e) (small.trans_le h)
  refine ⟨Equiv.swap timeAxis a,?_⟩
  have eq : (permuteSite (Equiv.swap timeAxis a) (z (e 1)) -
      permuteSite (Equiv.swap timeAxis a) (z (e 0))) timeAxis = (z (e 1) - z (e 0)) a := by
    change z (e 1) ((Equiv.swap timeAxis a).symm timeAxis) -
      z (e 0) ((Equiv.swap timeAxis a).symm timeAxis) = _
    simp
  unfold tickDistance siteTime
  rw [eq]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2*((N:ℝ)+2))).mp big


def paddingFactor (k d : ℕ) : ℝ := ((k:ℝ)+1)*(4*(8*d+2))

theorem pad_width {δ D : ℝ} (wide : 1 ≤ δ*D) (k d : ℕ) :
    let l := ⌈δ*D⌉₊
    (((k+1)*(4*(4*(l*d)+2)) : ℕ):ℝ) ≤ paddingFactor k d * (δ*D) := by
  have le : (⌈δ*D⌉₊:ℝ) ≤ 2*(δ*D) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans wide)).le.trans
      ((add_le_add_right wide _).trans_eq (two_mul _).symm)
  dsimp only
  push_cast
  unfold paddingFactor
  rw [mul_assoc,mul_assoc (4:ℝ),add_mul (8*(d:ℝ)) 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg d)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    ring
  exact le_mul_of_one_le_right zero_le_two wide

theorem separated_cap (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (kp : 0 < k) (thin : PowerSparse g slope m k K s p)
    {t : WilsonFamily.SeparatedTest (k+1)} (box : (family g slope).suitable p t) :
    ∀ᶠ j in atTop, ∀ z : Sites g slope (m j) p (k+1),
      t (locate (family g slope) (m j) p z) ≠ 0 →
      ‖entry g slope (pureWord (k+1)) (m j) p z‖ ≤ 1+2^(4*(k+1)+s)*(K:ℝ) := by
  let e := Fin.castLE (show 2 ≤ k+1 by omega)
  obtain ⟨a,ap,separation⟩ := pair_clearance e
    (fun eq => one_ne_zero (congrArg Fin.val eq : (1:ℕ) = 0)) box
  let d := 4*(k+1)+s
  let δ := a / paddingFactor k d
  have pos : 0 < paddingFactor k d := by unfold paddingFactor; positivity
  have dp : 0 < δ := div_pos ap pos
  have far : Tendsto (fun j : ℕ => (m j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [(far.const_mul_atTop dp).eventually_ge_atTop 1,
    hm.tendsto_atTop.eventually env,cut_cap hg hs hm thin dp] with j wide ready cap z live
  obtain ⟨σ,dist⟩ := separation (m j) z live
  let D := (m j:ℝ)+2
  let l := ⌈δ*D⌉₊
  let M := 4*(l*d)
  have gap : (k+1)*(4*(M+2)) < tickDistance
      (permuteSite σ (z (e 1)) - permuteSite σ (z (e 0))) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    refine (pad_width wide k d).trans_lt (lt_of_lt_of_le ?_ dist)
    rw [← mul_assoc,show paddingFactor k d * δ = a from mul_div_cancel₀ _ pos.ne']
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (by positivity) one_lt_two) ap
  have inj : Function.Injective z := by
    intro u v eq
    apply t.tsupport_subset (subset_tsupport _ live)
    exact congrArg ((family g slope).place (m j) p) eq
  obtain ⟨n,b,eq,np,x,y,xi,yi,room,fit,read⟩ := divide_sites hs ready.2.2.1 z inj σ gap
  have lp : 0 < l := Nat.ceil_pos.mpr (zero_lt_one.trans_le wide)
  have posd : 0 < d := by unfold d; omega
  have both := Nat.mul_pos lp posd
  rw [read]
  apply cap n b eq np x y xi yi _ M room fit
  · change l*d < 4*(l*d)
    omega
  change 4*(l*d)+2*(l*d) < 2*(4*(l*d))
  omega



variable {o : ℕ → ℕ}

theorem stride_tight (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (kp : 0 < k) (t : WilsonFamily.SeparatedTest (k+1))
    (thin : ∀ p, (family g slope).suitable p t → PowerSparse g slope m k K s p) :
    Tight g slope m o (pureWord (k+1)) t := by
  let C := 1+2^(4*(k+1)+s)*(K:ℝ)
  have zero (p : ℕ) (box : (family g slope).suitable p t) (J : ℕ) (hi : C ≤ J) :
      ∀ᶠ j in atTop, tailMass g slope (pureWord (k+1)) t J (m j) p = 0 := by
    filter_upwards [separated_cap hg hs hm kp (thin p box) box] with j cap
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next hot =>
      have vanish : t (locate (family g slope) (m j) p z) = 0 :=
        Classical.byContradiction fun nz => hot.not_ge ((cap z nz).trans hi)
      rw [contribution,Recut.testWeights]
      change ‖_ * t (locate (family g slope) (m j) p z) * _‖ = 0
      rw [vanish,mul_zero,zero_mul,norm_zero]
    rfl
  have high := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  constructor
  · exact fun p box ε ep => high.mono fun J hi =>
      (zero p box J hi).mono fun _ h => h.trans_le ep.le
  intro ε ep
  filter_upwards [high] with J hi
  filter_upwards [box_eventually (Bands.probe t) ho] with l box
  exact (zero _ ((box_iff g slope t _).mpr box) J hi).mono fun _ h => h.trans_le ep.le

theorem stride_bands (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (kp : 0 < k) (t : WilsonFamily.SeparatedTest (k+1))
    (thin : ∀ p, (family g slope).suitable p t → PowerSparse g slope m k K s p) :
    WordBudget.ScalarTails g slope m o (pureWord (k+1)) t ∧
    WordBudget.GroupedBands g slope m o (pureWord (k+1)) t :=
  tight_bands (stride_tight hg hs hm ho kp t thin)

theorem active_line (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {t : WilsonFamily.SeparatedTest (k+1)}
    (h : Active g slope m o (pureWord (k+1)) t) (K s : ℕ) :
    ∃ p, (family g slope).suitable p t ∧ ¬ PowerSparse g slope m k K s p := by
  have miss := (lose_iff hm (Nat.succ_pos k)).mpr h.2.2.2.2.1
  have kp : 0 < k := by have := h.1; omega
  by_contra! all
  exact miss (stride_tight hg hs hm ho kp t all)


/-- The number of exceptional translates along one common motion.
Both halves have distinct sites before motion. -/
def Attained (g : GaugeGroup) (slope : ℝ) (k K N p c : ℕ) :=
  ∃ n b, n+b = k ∧ 0 < n ∧
    ∃ x : Sites g slope N p n, ∃ y : Sites g slope N p (b+1),
      Function.Injective x ∧ Function.Injective y ∧ ∃ R,
        Room g slope N p x R ∧ Fits g slope N p y ∧ (heavySteps x y K R).card = c

def peak (g : GaugeGroup) (slope : ℝ) (k K N p : ℕ) :=
  Nat.findGreatest (fun c => c = 0 ∨ Attained g slope k K N p c) (half N p+1)

theorem peak_spec (g : GaugeGroup) (slope : ℝ) (k K N p : ℕ) :
    peak g slope k K N p = 0 ∨ Attained g slope k K N p (peak g slope k K N p) :=
  Nat.findGreatest_spec (P := fun c => c = 0 ∨ Attained g slope k K N p c) (Nat.zero_le (half N p + 1)) (Or.inl rfl)

theorem le_peak {c : ℕ} (h : Attained g slope k K N p c) :
    c ≤ peak g slope k K N p := by
  refine Nat.le_findGreatest ?_ (Or.inr h)
  obtain ⟨n,b,_,np,x,y,_,_,R,room,_,rfl⟩ := h
  have bound := (room ⟨0,np⟩).2
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_range]
  unfold half
  omega

theorem peak_power {a : ℕ} {B : ℝ} (bp : 0 < B)
    (growth : ∀ᶠ j in atTop,
      ((peak g slope k K (m j) p : ℝ)+1)^(a+1) ≤ B * ((m j:ℝ)+2)^a) :
    PowerSparse g slope m k K ((4*(k+1)+1)*a+1) p := by
  let q := 4*(k+1)+1
  let d := 4*(k+1)+(q*a+1)
  have de : d = (a+1)*q := by unfold d q; ring
  let W := fun j => (d+1)*(peak g slope k K (m j) p + 1)
  refine ⟨W,⟨((d:ℝ)+1)^d * B^q,by positivity,?_⟩,?_⟩
  · filter_upwards [growth] with j bound
    change (W j:ℝ)^d * ((m j:ℝ)+2) ≤ _ * ((m j:ℝ)+2)^(q*a+1)
    unfold W
    push_cast
    rw [mul_pow,pow_succ ((m j:ℝ)+2) (q*a),← mul_assoc _ _ ((m j:ℝ)+2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [de,pow_mul, Nat.mul_comm q a,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) bound q).trans_eq (mul_pow B _ _)
  refine Eventually.of_forall fun j n b eq np x y xi yi R room fit => ?_
  have le := le_peak (g := g) (slope := slope) (k := k) (K := K) (N := m j) (p := p)
    ⟨n,b,eq,np,x,y,xi,yi,R,room,fit,rfl⟩
  exact (Nat.mul_le_mul_left d le).trans_lt
    (show d * peak g slope k K (m j) p < W j by unfold W; rw [Nat.succ_mul,Nat.mul_succ]; omega)

theorem distinct_motion {R : ℕ} {x : Sites g slope N p n} {y : Sites g slope N p (b+1)}
    (np : 0 < n) (xi : Function.Injective x) (yi : Function.Injective y)
    (room : Room g slope N p x R) (fit : Fits g slope N p y) :
    (∀ j ≤ R, Function.Injective (movingSites x y j)) ∧
    Function.Injective (fun j : Fin (R+1) => coordinates x y j.val) := by
  refine ⟨fun j le => Recut.join_injective (room.fits le) fit ?_ yi,?_⟩
  · exact fun u v eq => xi (add_right_cancel eq)
  exact fun u v eq => Fin.ext (coordinate_injective x y np room
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt) eq)

/-- For any exponent a/(a+1), even with an arbitrary constant, a
persistent pure word forces a line exceeding that growth repeatedly. -/
theorem forced_lines (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {t : WilsonFamily.SeparatedTest (k+1)}
    (h : Active g slope m o (pureWord (k+1)) t) (K a : ℕ) :
    ∃ p, (family g slope).suitable p t ∧ ∀ B > (0:ℝ), ∃ᶠ j in atTop,
      ∃ c, Attained g slope k K (m j) p c ∧ B * ((m j:ℝ)+2)^a < (c:ℝ)^(a+1) := by
  obtain ⟨p,fit,bad⟩ := active_line hg hs hm ho h K ((4*(k+1)+1)*a+1)
  refine ⟨p,fit,fun B bp no => bad ?_⟩
  apply peak_power (a := a) (B := 2^(a+1) * (B+1)) (by positivity)
  filter_upwards [no] with j small
  let c := peak g slope k K (m j) p
  let D := (m j:ℝ)+2
  have one : 1 ≤ D := le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two
  have power := one_le_pow₀ (n := a) one
  have le : (max (c:ℝ) 1)^(a+1) ≤ (B+1) * D^a := by
    rw [add_mul,one_mul]
    rcases peak_spec g slope k K (m j) p with zero|yes
    · rw [show c = 0 from zero,Nat.cast_zero,max_eq_right zero_le_one,one_pow]
      exact power.trans (le_add_of_nonneg_left (mul_nonneg bp.le (zero_le_one.trans power)))
    have bounded : (c:ℝ)^(a+1) ≤ B*D^a :=
      le_of_not_gt fun high => small ⟨c,yes,high⟩
    rcases le_total (c:ℝ) 1 with low|high
    · rw [max_eq_right low,one_pow]
      exact power.trans (le_add_of_nonneg_left (mul_nonneg bp.le (zero_le_one.trans power)))
    rw [max_eq_left high]
    exact bounded.trans (le_add_of_nonneg_right (zero_le_one.trans power))
  have add : (c:ℝ)+1 ≤ 2 * max (c:ℝ) 1 := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (pow_le_pow_left₀ (by positivity) add (a+1)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left le (by positivity)

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.free_stride

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.coordinate_injective

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.stride_estimate

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.cut_cap

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.common_plane

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.divide_sites

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.separated_cap

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.stride_tight

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.stride_bands

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.active_line
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.forced_lines
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.distinct_motion
