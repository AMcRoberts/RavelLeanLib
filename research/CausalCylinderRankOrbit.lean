import research.CausalCylinderFamilyCapacity

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open UV.Recut UV.Recut.SpectralBalance Bands.Wordwise
open MeasureTheory _root_.YangMills Filter Topology
open scoped Classical
noncomputable section
namespace RankOrbit

variable (ν : History.Law) (i : ℕ)

def slots (d : ℕ) := (free ν i d).card

def nextCut (d : ℕ) := d + slots ν i d

def cut (n : ℕ) := (nextCut ν i)^[n] 0

theorem next (n : ℕ) : cut ν i (n+1) = nextCut ν i (cut ν i n) :=
  Function.iterate_succ_apply' _ _ _

theorem positive (d : ℕ) : 0 < slots ν i d := by
  apply Finset.card_pos.mpr
  refine ⟨d,free_iff.mpr ⟨le_rfl,?_⟩⟩
  rintro ⟨h,lt,le,_⟩
  exact lt.not_ge le

theorem strict : StrictMono (cut ν i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [next,nextCut]
  exact Nat.lt_add_of_pos_right (positive ν i _)

theorem growth (a b : ℕ) (le : a ≤ b) :
    slots ν i b ≤ slots ν i a + (b-a) := by
  have h := (fresh ν i a (b-a)).trans
    (add_le_add_left (inherited_bound ν i a (b-a)) _)
  rw [Nat.add_sub_of_le le,population,population,← Nat.cast_add,Nat.cast_le] at h
  exact h

theorem monotone_cost : Monotone (costAt ν i) := by
  apply monotone_nat_of_le_succ
  intro d
  change (∑ k ∈ Finset.range d, tick (i+k) * count ν i k) ≤
    ∑ k ∈ Finset.range (d+1), tick (i+k) * count ν i k
  rw [Finset.sum_range_succ,population]
  exact le_add_of_nonneg_right (mul_nonneg (tick_pos _).le (Nat.cast_nonneg _))

theorem upper (a : ℕ) :
    costAt ν i (nextCut ν i a) - costAt ν i a ≤ 3 * potential ν i a := by
  have h := window_cost ν i a (slots ν i a)
  have eq : width i a (slots ν i a)^2 = potential ν i a := by
    rw [potential,population]
    rfl
  rw [eq] at h
  rw [show (3:ℝ) * potential ν i a = potential ν i a + 2 * potential ν i a by ring]
  exact h

private theorem twice_tick (k : ℕ) : radius k ^ 2 ≤ 2 * tick k := by
  rw [sq,tick_eq,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (radius_positive _).le
  rw [radius,radius,Nat.cast_add,Nat.cast_one,← one_div,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, two_mul]
  exact add_le_add le_rfl (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem lower (a : ℕ) :
    let d := nextCut ν i a
    potential ν i d ≤ 8 * (costAt ν i (d+1) - costAt ν i (a+1)) := by
  intro d
  let h := slots ν i d
  let w := (h+1)/2
  have step : d = a + slots ν i a := rfl
  have size : h ≤ slots ν i a + (d-a) := growth ν i a d (by omega)
  have fit : w ≤ d-a := by unfold w; omega
  let b := d+1-w
  have start : a+1 ≤ b := by unfold b; omega
  have finish : b+w = d+1 := by unfold b; omega
  let f := fun k => tick (i+k) * count ν i k
  have eq : costAt ν i (d+1) - costAt ν i b = ∑ j ∈ Finset.range w, f (b+j) := by
    change (∑ k ∈ Finset.range (d+1), f k) - (∑ k ∈ Finset.range b, f k) = _
    rw [← finish,Finset.sum_range_add,add_sub_cancel_left]
  have each (j : ℕ) (hj : j ∈ Finset.range w) :
      radius (i+d)^2 * (h:ℝ) ≤ 4 * f (b+j) := by
    have small := Finset.mem_range.mp hj
    have le : b+j ≤ d := by omega
    have g : h ≤ slots ν i (b+j) + (d-(b+j)) := growth ν i _ _ le
    have cap : h ≤ 2 * slots ν i (b+j) := by unfold w at *; omega
    have ant : Antitone tick := antitone_nat_of_succ_le fun n => (adjacent_ticks n).1
    have l := (twice_tick (i+d)).trans
      (mul_le_mul_of_nonneg_left (ant (Nat.add_le_add_left le i)) zero_le_two)
    have r : (h:ℝ) ≤ 2 * count ν i (b+j) := by
      rw [population]
      unfold slots at cap
      exact_mod_cast cap
    refine (mul_le_mul l r (Nat.cast_nonneg _) (mul_nonneg zero_le_two (tick_pos _).le)).trans_eq ?_
    unfold f
    ring
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,← eq] at sum
  have hw : h ≤ 2 * w := by unfold w; omega
  have hw' : (h:ℝ) ≤ 2 * (w:ℝ) := by exact_mod_cast hw
  calc
    potential ν i d = (h:ℝ) * (radius (i+d)^2 * (h:ℝ)) := by
      rw [potential,population]
      unfold h slots
      ring
    _ ≤ 2 * (w:ℝ) * (radius (i+d)^2 * (h:ℝ)) :=
      mul_le_mul_of_nonneg_right hw' (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ 8 * (costAt ν i (d+1) - costAt ν i b) := by
      rw [mul_assoc,show (8:ℝ) = 2*4 by norm_num,mul_assoc]
      exact mul_le_mul_of_nonneg_left sum zero_le_two
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (monotone_cost ν i start) _) (by norm_num)

#print axioms lower

def energy (n : ℕ) := potential ν i (cut ν i n)

theorem energy_nn (n : ℕ) : 0 ≤ energy ν i n := sq_nonneg _

theorem exact_payment :
    BddAbove (Set.range (costAt ν i)) ↔ Summable (energy ν i) := by
  constructor
  · rintro ⟨B,cap⟩
    apply (summable_nat_add_iff 1).mp
    apply summable_of_sum_range_le (fun n => energy_nn ν i (n+1))
      (c := 8 * (B - costAt ν i (cut ν i 0 + 1)))
    intro k
    let f := fun n => costAt ν i (cut ν i n + 1)
    have step (n : ℕ) : energy ν i (n+1) ≤ 8 * (f (n+1) - f n) := by
      unfold energy f
      rw [next]
      exact lower ν i _
    have h := Finset.sum_le_sum (s := Finset.range k) fun n _ => step n
    rw [← Finset.mul_sum,Finset.sum_range_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (show f k ≤ B from cap (Set.mem_range_self _)) le_rfl) (by norm_num))
  intro finite
  refine ⟨3 * ∑' n, energy ν i n,?_⟩
  rintro _ ⟨k,rfl⟩
  let f := fun n => costAt ν i (cut ν i n)
  have step (n : ℕ) : f (n+1) - f n ≤ 3 * energy ν i n := by
    unfold f
    rw [next]
    exact upper ν i _
  have h := Finset.sum_le_sum (s := Finset.range k) fun n _ => step n
  have zero : f 0 = 0 := by simp [f,cut,costAt]
  rw [Finset.sum_range_sub,zero,sub_zero,← Finset.mul_sum] at h
  exact ((monotone_cost ν i (strict ν i |>.id_le k)).trans h).trans
    (mul_le_mul_of_nonneg_left (finite.sum_le_tsum _ (fun n _ => energy_nn ν i n)) (by norm_num))

#print axioms exact_payment

def scale (n : ℕ) := radius (i+cut ν i n)

def area (n : ℕ) := scale ν i n * scale ν i (n+1)

def active (n : ℕ) := free ν i (cut ν i n)

theorem area_pos (n : ℕ) : 0 < area ν i n :=
  mul_pos (radius_positive _) (radius_positive _)

theorem diagonal (n : ℕ) :
    ((active ν i n).card:ℝ) * area ν i n = scale ν i n - scale ν i (n+1) := by
  unfold area scale active
  rw [next,nextCut,slots]
  unfold radius
  push_cast
  field_simp
  ring

theorem diagonal_sum :
    HasSum (fun n => ((active ν i n).card:ℝ) * area ν i n) (radius i) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg _) (area_pos ν i n).le) _).mpr
  have lim : Tendsto (scale ν i) atTop (𝓝 0) :=
    radius_small.comp (tendsto_atTop_mono (fun n => Nat.le_add_left (cut ν i n) i) (strict ν i).tendsto_atTop)
  have start : scale ν i 0 = radius i := by simp [scale,cut]
  simp only [diagonal,Finset.sum_range_sub',start]
  simpa only [sub_zero] using (tendsto_const_nhds (x := radius i)).sub lim

theorem comparable (n : ℕ) :
    let a := ((active ν i n).card:ℝ)^2 * area ν i n
    a ≤ energy ν i n ∧ energy ν i n ≤ 2 * a := by
  intro a
  have p : 0 ≤ scale ν i n := (radius_positive _).le
  have le : scale ν i (n+1) ≤ scale ν i n :=
    radius_anti (Nat.add_le_add_left ((strict ν i) (Nat.lt_succ_self n)).le i)
  have size : (active ν i n).card ≤ i + cut ν i n + 1 := by
    have h := elementary ν i (cut ν i n)
    rw [population,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.cast_le] at h
    exact h.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have double : scale ν i n ≤ 2 * scale ν i (n+1) := by
    unfold scale radius
    rw [next,nextCut,slots]
    change _ ≤ 2 * ((↑(i+(cut ν i n + (active ν i n).card):ℕ):ℝ)+1)⁻¹
    rw [← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,two_mul]
    exact_mod_cast (show i + (cut ν i n + (active ν i n).card) + 1 ≤
      i + cut ν i n + 1 + (i + cut ν i n + 1) by omega)
  have eq : energy ν i n = ((active ν i n).card:ℝ)^2 * (scale ν i n * scale ν i n) := by
    rw [energy,potential,population,mul_pow,pow_two (radius _)]
    rfl
  rw [eq]
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le p) (sq_nonneg _)
  unfold a area
  rw [mul_left_comm (2:ℝ),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left double p) (sq_nonneg _)

#print axioms diagonal_sum
#print axioms comparable

theorem pairs_iff :
    BddAbove (Set.range (costAt ν i)) ↔
    Summable (fun n => ((active ν i n).card:ℝ)^2 * area ν i n) := by
  rw [exact_payment]
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (area_pos ν i n).le)
      (fun n => (comparable ν i n).1) h
  intro h
  exact Summable.of_nonneg_of_le (energy_nn ν i) (fun n => (comparable ν i n).2) (h.mul_left 2)

variable {Y : Type*} [Fintype Y]

def fiber (s : Finset ℕ) (f : ℕ → Y) (y : Y) := s.filter (fun b => f b = y)

def collisions (s : Finset ℕ) (f : ℕ → Y) : ℝ :=
  ∑ y, ((fiber s f y).offDiag.card:ℝ)

theorem partition (s : Finset ℕ) (f : ℕ → Y) :
    ∑ y, ((fiber s f y).card:ℝ) = s.card := by
  have h := Finset.sum_fiberwise s f (fun _ => (1:ℝ))
  simpa only [fiber,Finset.sum_const,nsmul_eq_mul,mul_one] using h

theorem pair_split (s : Finset ℕ) (f : ℕ → Y) :
    ∑ y, ((fiber s f y).card:ℝ)^2 = s.card + collisions s f := by
  unfold collisions
  rw [← partition s f,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.offDiag_card]
  have h (k : ℕ) : k ≤ k*k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  rw [Nat.cast_sub (h _),Nat.cast_mul,sq,add_sub_cancel]

theorem pigeonhole (s : Finset ℕ) (f : ℕ → Y) :
    (s.card:ℝ)^2 ≤ (Fintype.card Y:ℝ) * (s.card + collisions s f) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y => (1:ℝ))
    (fun y => ((fiber s f y).card:ℝ))
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    partition,pair_split] using h

#print axioms pigeonhole

theorem collision_nn (s : Finset ℕ) (f : ℕ → Y) : 0 ≤ collisions s f :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem collision_le (s : Finset ℕ) (f : ℕ → Y) : collisions s f ≤ (s.card:ℝ)^2 := by
  refine (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) s.card)).trans ?_
  rw [← pair_split]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun y => ((fiber s f y).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  rwa [partition] at h

variable {Z : ℕ → Type*} [∀ n, Fintype (Z n)]

/-- Each sampled cut may choose its own finite group of labels. -/
theorem changing (f : ∀ n, ℕ → Z n)
    (singles : Summable (fun n => (Fintype.card (Z n):ℝ) *
      ((active ν i n).card * area ν i n)))
    (pairs : Summable (fun n => (Fintype.card (Z n):ℝ) *
      (collisions (active ν i n) (f n) * area ν i n))) :
    BddAbove (Set.range (costAt ν i)) := by
  apply (pairs_iff ν i).mpr
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (area_pos ν i n).le) _
    (singles.add pairs)
  intro n
  have h := mul_le_mul_of_nonneg_right (pigeonhole (active ν i n) (f n)) (area_pos ν i n).le
  rw [mul_assoc,add_mul,mul_add] at h
  exact h

theorem fixed_size (f : ∀ n, ℕ → Z n) {D : ℕ} (cap : ∀ n, Fintype.card (Z n) ≤ D) :
    BddAbove (Set.range (costAt ν i)) ↔
      Summable (fun n => collisions (active ν i n) (f n) * area ν i n) := by
  constructor
  · intro paid
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (collision_nn _ _) (area_pos ν i n).le)
      (fun n => mul_le_mul_of_nonneg_right (collision_le _ _) (area_pos ν i n).le)
      ((pairs_iff ν i).mp paid)
  intro paid
  apply changing ν i f
  · have nn (n) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (active ν i n).card) (area_pos ν i n).le
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (nn n))
      (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap n)) (nn n))
      ((diagonal_sum ν i).summable.mul_left (D:ℝ))
  have nn (n) := mul_nonneg (collision_nn (active ν i n) (f n)) (area_pos ν i n).le
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (nn n))
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap n)) (nn n))
    (paid.mul_left (D:ℝ))

#print axioms fixed_size
#print axioms changing

def clock (n : ℕ) := SpectralBalance.depth (i+cut ν i n)

theorem clock_one (fit : radius i ≤ traceRadius) (n : ℕ) : 1 ≤ clock ν i n :=
  depth_one ((radius_anti (Nat.le_add_right i _)).trans fit)

theorem step_clock (fit : radius i ≤ traceRadius) (n : ℕ) :
    scale ν i n - scale ν i (n+1) ≤
      scale ν i n * (clock ν i (n+1) - clock ν i n) ∧
    clock ν i (n+1) ≤ 2 * clock ν i n := by
  have p : 0 < scale ν i n := radius_positive _
  have q : 0 < scale ν i (n+1) := radius_positive _
  have h := Real.log_le_sub_one_of_pos (div_pos q p)
  rw [Real.log_div q.ne' p.ne'] at h
  constructor
  · have l : 1 - scale ν i (n+1) / scale ν i n ≤ clock ν i (n+1) - clock ν i n := by
      change _ ≤ Real.log (scale ν i (n+1))⁻¹ - Real.log (scale ν i n)⁻¹
      rw [Real.log_inv,Real.log_inv,neg_sub_neg]
      simpa only [neg_sub] using neg_le_neg h
    have g := mul_le_mul_of_nonneg_left l p.le
    rwa [mul_sub,mul_one,mul_div_cancel₀ _ p.ne'] at g
  have cap : slots ν i (cut ν i n) ≤ i + cut ν i n + 1 := by
    have a := elementary ν i (cut ν i n)
    rw [population,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.cast_le] at a
    exact a.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have diff : clock ν i (n+1) - clock ν i n ≤ 1 := by
    unfold clock
    rw [next,nextCut]
    exact (width_clock cap).2.2.2.trans (width_clock cap).2.1
  rw [two_mul]
  exact sub_le_iff_le_add.mp (diff.trans (clock_one ν i fit n))

theorem log_step (D : ℕ → ℕ) (fit : radius i ≤ traceRadius) {M : ℝ}
    (cap : ∀ n, (D n:ℝ) * scale ν i n * clock ν i n ^ 2 ≤ M) :
    ∀ n, (D n:ℝ) * ((active ν i n).card * area ν i n) ≤
      2*M*(clock ν i n)⁻¹ - 2*M*(clock ν i (n+1))⁻¹ := by
  let P := fun n => 2*M*(clock ν i n)⁻¹
  have pos (n) := zero_lt_one.trans_le (clock_one ν i fit n)
  have step (n) : (D n:ℝ) * ((active ν i n).card * area ν i n) ≤
      P n - P (n+1) := by
    obtain ⟨diff,twice⟩ := step_clock ν i fit n
    have x := pos n
    have y := pos (n+1)
    have mono : 0 ≤ clock ν i (n+1) - clock ν i n :=
      sub_nonneg.mpr (depth_mono (Nat.add_le_add_left ((strict ν i) (Nat.lt_succ_self n)).le _))
    have bound := mul_le_mul_of_nonneg_left twice
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (D n))
        (show 0 ≤ scale ν i n from (radius_positive _).le)) x.le)
    have c : ((D n:ℝ)*scale ν i n)*(clock ν i n*clock ν i (n+1)) ≤ 2*M := by
      rw [← mul_assoc]
      refine bound.trans ?_
      rw [mul_left_comm _ (2:ℝ),mul_assoc _ (clock ν i n),← sq]
      exact mul_le_mul_of_nonneg_left (cap n) zero_le_two
    rw [diagonal]
    refine (mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg _)).trans ?_
    unfold P
    rw [← mul_assoc,← mul_sub,← one_div,← one_div,div_sub_div _ _ x.ne' y.ne',one_mul,mul_one]
    rw [mul_div_assoc',le_div_iff₀ (mul_pos x y),mul_right_comm]
    exact mul_le_mul_of_nonneg_right c mono
  exact step

theorem log_singles (D : ℕ → ℕ) (fit : radius i ≤ traceRadius) {M : ℝ} (mp : 0 ≤ M)
    (cap : ∀ n, (D n:ℝ) * scale ν i n * clock ν i n ^ 2 ≤ M) :
    Summable (fun n => (D n:ℝ) * ((active ν i n).card * area ν i n)) := by
  let P := fun n => 2*M*(clock ν i n)⁻¹
  have pos (n) := zero_lt_one.trans_le (clock_one ν i fit n)
  have step := log_step ν i D fit cap
  apply summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (area_pos ν i n).le)) (c := P 0)
  intro k
  have h := Finset.sum_le_sum (s := Finset.range k) (fun n _ => step n)
  change _ ≤ ∑ n ∈ Finset.range k, (P n - P (n+1)) at h
  rw [Finset.sum_range_sub'] at h
  exact h.trans (sub_le_self _ (mul_nonneg (mul_nonneg zero_le_two mp) (inv_nonneg.mpr (pos k).le)))

#print axioms log_singles

/-- Compare the actual birth indices, before any quotient by their labels. -/
def distant (s : Finset ℕ) (D : ℕ) :=
  ∑ b ∈ s, (s.filter fun c => D < b-c ∨ D < c-b).card

theorem split (s : Finset ℕ) (D : ℕ) :
    distant s D ≤ s.card^2 ∧ s.card^2 ≤ distant s D + (2*D+1)*s.card := by
  have eq : s.card^2 = ∑ _ ∈ s, s.card := by simp [sq]
  rw [eq, mul_comm (2*D+1),← smul_eq_mul,← Finset.sum_const]
  constructor
  · exact Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
  unfold distant
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  let P := fun c : ℕ => D < b-c ∨ D < c-b
  have sub : (s.filter fun c => ¬ P c) ⊆ Finset.Icc (b-D) (b+D) := by
    intro c hc
    have h := (Finset.mem_filter.mp hc).2
    unfold P at h
    rw [Finset.mem_Icc]
    omega
  have small := Finset.card_le_card sub
  rw [Nat.card_Icc] at small
  exact (Finset.card_filter_add_card_filter_not (s := s) P).symm.trans_le
    (Nat.add_le_add_left (by omega) _)

theorem distant_iff (D : ℕ → ℕ) (fit : radius i ≤ traceRadius) {M : ℝ} (mp : 0 ≤ M)
    (cap : ∀ n, (D n:ℝ) * scale ν i n * clock ν i n ^ 2 ≤ M) :
    BddAbove (Set.range (costAt ν i)) ↔
      Summable (fun n => (distant (active ν i n) (D n) : ℝ) * area ν i n) := by
  rw [pairs_iff]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (area_pos ν i n).le) ?_ h
    intro n
    apply mul_le_mul_of_nonneg_right _ (area_pos ν i n).le
    exact_mod_cast (split (active ν i n) (D n)).1
  intro h
  have localCost := ((log_singles ν i D fit mp cap).mul_left 2).add (diagonal_sum ν i).summable
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (area_pos ν i n).le) ?_
    (h.add localCost)
  intro n
  have bound := Nat.cast_le (α := ℝ) |>.mpr (split (active ν i n) (D n)).2
  push_cast at bound
  refine (mul_le_mul_of_nonneg_right bound (area_pos ν i n).le).trans_eq ?_
  ring

#print axioms distant_iff

def reach (n : ℕ) := ⌊(scale ν i n * clock ν i n ^ 2)⁻¹⌋₊

def crossCost (n : ℕ) := (distant (active ν i n) (reach ν i n) : ℝ) * area ν i n

theorem reach_cap (fit : radius i ≤ traceRadius) :
    ∀ n, (reach ν i n:ℝ) * scale ν i n * clock ν i n ^ 2 ≤ 1 := by
  intro n
  have p : 0 < scale ν i n * clock ν i n ^ 2 :=
    mul_pos (radius_positive _) (pow_pos (zero_lt_one.trans_le (clock_one ν i fit n)) 2)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr p).le) p.le).trans_eq
    (inv_mul_cancel₀ p.ne')

theorem cross_iff (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt ν i)) ↔ Summable (crossCost ν i) := by
  apply distant_iff ν i (reach ν i) fit zero_le_one
  exact reach_cap ν i fit

def nearCost (n : ℕ) :=
  ((active ν i n).card:ℝ)^2 * area ν i n - crossCost ν i n

def reserve (n : ℕ) := 4 * (clock ν i n)⁻¹ + scale ν i n

theorem near_paid (fit : radius i ≤ traceRadius) (n : ℕ) :
    0 ≤ nearCost ν i n ∧ nearCost ν i n ≤ reserve ν i n - reserve ν i (n+1) := by
  obtain ⟨l,r⟩ := split (active ν i n) (reach ν i n)
  unfold nearCost crossCost
  constructor
  · apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_right _ (area_pos ν i n).le
    exact_mod_cast l
  have cast := (Nat.cast_le (α := ℝ)).mpr r
  push_cast at cast
  have g := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr cast) (area_pos ν i n).le
  rw [← sub_mul]
  refine g.trans ?_
  rw [mul_assoc,add_mul,one_mul,mul_assoc]
  have h := log_step ν i (reach ν i) fit (M := 1) (reach_cap ν i fit) n
  refine (add_le_add (mul_le_mul_of_nonneg_left h zero_le_two)
    (diagonal ν i n).le).trans_eq ?_
  unfold reserve
  ring

theorem near_sum (fit : radius i ≤ traceRadius) :
    Summable (nearCost ν i) ∧
    (∑' n, nearCost ν i n) + (∑' n, (reserve ν i n - reserve ν i (n+1) - nearCost ν i n))
      = reserve ν i 0 := by
  have lim : Tendsto (scale ν i) atTop (𝓝 0) :=
    radius_small.comp (tendsto_atTop_mono (fun n => Nat.le_add_left (cut ν i n) i)
      (strict ν i).tendsto_atTop)
  have high : Tendsto (clock ν i) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall fun _ => radius_positive _⟩))
  have drop : Tendsto (reserve ν i) atTop (𝓝 0) := by
    unfold reserve
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      ((tendsto_inv_atTop_zero.comp high).const_mul (4:ℝ)).add lim
  have full : HasSum (fun n => reserve ν i n - reserve ν i (n+1)) (reserve ν i 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg
      (fun n => (near_paid ν i fit n).1.trans (near_paid ν i fit n).2) _).mpr
    simp only [Finset.sum_range_sub']
    simpa only [sub_zero] using (tendsto_const_nhds (x := reserve ν i 0)).sub drop
  have part := Summable.of_nonneg_of_le (fun n => (near_paid ν i fit n).1)
    (fun n => (near_paid ν i fit n).2) full.summable
  refine ⟨part,?_⟩
  rw [(full.sub part.hasSum).tsum_eq,add_sub_cancel]

#print axioms near_sum

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows) (hs : 0 < slope)

open NativePisotInterface.Singular.Past.Wilson

include hs in
theorem cross_trace (hg : g.IsSimple) (fit : radius i ≤ traceRadius)
    (finite : Summable (crossCost C.law i)) :
    PaidSheets C.law ∧ (∃! c, S.Calibrated c) ∧
      ∃ μ, UV.LimitMeasure S.timeRead μ ∧ μ ≠ 0 ∧
        (∀ η, UV.LimitMeasure S.timeRead η → η = μ) ∧
        Tendsto (NativePisotInterface.Singular.Past.Wilson.diagonal C.law) atTop (𝓝 (energyRead μ 1)) := by
  have paid := (cross_iff C.law i fit).mpr finite
  rw [← ReturnPair.price_exact,ReturnPair.price_count] at paid
  refine Horizon.family_trace C hs hg (ATG.census C.law i) id
    (Horizon.native_allocation C.law i) (fun _ => le_rfl) ?_
  simp only [id_eq,Nat.sub_self,Nat.cast_zero,add_zero,ReturnPair.census_count]
  exact paid

#print axioms cross_iff
#print axioms cross_trace
end RankOrbit
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
