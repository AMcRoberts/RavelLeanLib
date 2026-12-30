import Foundations.Substitutions.WilsonTick.RavelWilsonActiveBand

/-! Exact UV normalization from the finite set of occupied odd addresses.
A right edge keeps the address of the cell to its left. Evaluating the
floor again there would change the observable. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UVCells
noncomputable section

def slots (N : ℕ) := Finset.Icc 1 (oddScale traceRadius N)
def edge (N j : ℕ) := (j : ℝ) * 2 / ((N : ℝ) + 2)
def stop (N j : ℕ) := min traceRadius (edge N (j+1))

/-- Both endpoints are required for a signed row. -/
def mark (N : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  if 0 ≤ f (2*j+1) then stop N j else edge N j

def value (N : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  zoomWeight (mark N f j) * f (2*j+1)

def scores (N : ℕ) (f : ℕ → ℝ) := (slots N).image (value N f)
def peak (N : ℕ) (f : ℕ → ℝ) :=
  if h : (scores N f).Nonempty then (scores N f).max' h else 0

variable {N j : ℕ} {r : ℝ} {f : ℕ → ℝ}

theorem address (hr : 0 < r) :
    oddScale r N = j ↔ edge N j ≤ r ∧ r < edge N (j+1) := by
  have dp : 0 < (N:ℝ)+2 := by positivity
  rw [oddScale, Nat.floor_eq_iff (by positivity), edge, edge, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ dp, lt_div_iff₀ dp, le_div_iff₀ zero_lt_two, div_lt_iff₀ zero_lt_two]

theorem endpoints (hj : j ∈ slots N) :
    0 < edge N j ∧ edge N j ≤ stop N j ∧ stop N j ≤ traceRadius ∧
      edge N j < edge N (j+1) := by
  obtain ⟨one,top⟩ := Finset.mem_Icc.mp hj
  have jp : 0 < j := one
  have dp : 0 < (N:ℝ)+2 := by positivity
  have inc : edge N j < edge N (j+1) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self j))
      zero_lt_two) dp
  have low : edge N j ≤ traceRadius := by
    rw [edge, div_le_iff₀ dp, ← le_div_iff₀ zero_lt_two]
    exact (Nat.cast_le.mpr top).trans (Nat.floor_le (div_nonneg
      (mul_nonneg radius_pos.le dp.le) zero_le_two))
  exact ⟨div_pos (mul_pos (Nat.cast_pos.mpr jp) zero_lt_two) dp,
    le_min low inc.le,min_le_left _ _,inc⟩

theorem maximum (h : (slots N).Nonempty) (f : ℕ → ℝ) :
    IsGreatest (↑(scores N f) : Set ℝ) (peak N f) := by
  have h' : (scores N f).Nonempty := h.image _
  rw [peak, dif_pos h']
  exact ⟨Finset.max'_mem _ _,fun _ hx => Finset.le_max' _ _ hx⟩

theorem ceiling (f : ℕ → ℝ) (hr : 0 < r) (fit : r ≤ traceRadius)
    (step : 1 ≤ oddScale r N) :
    zoomWeight r * f (oddAddress N r) ≤ peak N f := by
  let k := oddScale r N
  have top : k ≤ oddScale traceRadius N := Nat.floor_le_floor
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right fit (by positivity)) zero_le_two)
  have mem : k ∈ slots N := Finset.mem_Icc.mpr ⟨step,top⟩
  have cell := (address (N := N) (j := k) hr).mp rfl
  have ends := endpoints mem
  refine le_trans ?_ ((maximum ⟨k,mem⟩ f).2
    (show value N f k ∈ (↑(scores N f) : Set ℝ) from Finset.mem_image_of_mem _ mem))
  change zoomWeight r * f (2*k+1) ≤ zoomWeight (mark N f k) * f (2*k+1)
  unfold mark
  split
  · next pos =>
    exact mul_le_mul_of_nonneg_right
      (zoomWeight_mono hr (le_min fit cell.2.le) ends.2.2.1) pos
  · next neg =>
    exact mul_le_mul_of_nonpos_right (zoomWeight_mono ends.1 cell.1 fit) (le_of_not_ge neg)

/-- Three square roots and one midpoint suffice to test a strict cut. -/
private theorem eighth {b : ℝ} (hb : b < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ b < q^8 := by
  have step (x : ℝ) (h : x < 1) : Real.sqrt x < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact h)
  let t := Real.sqrt (Real.sqrt (Real.sqrt b))
  obtain ⟨q,hq,h1⟩ := exists_between (show t < 1 from step _ (step _ (step _ hb)))
  have pos := (Real.sqrt_nonneg _).trans_lt hq
  have h₂ := (Real.sqrt_lt' pos).mp hq
  have h₄ := (Real.sqrt_lt' (sq_pos_of_pos pos)).mp h₂
  have h₈ := (Real.sqrt_lt' (sq_pos_of_pos (sq_pos_of_pos pos))).mp h₄
  rw [← pow_mul,← pow_mul] at h₈
  exact ⟨q,pos,h1,h₈⟩

/-- A strict cut below a marked value has a witness at the same odd
address, including at the truncated last cell. -/
theorem realize (hj : j ∈ slots N) {b : ℝ} (hb : b < value N f j) :
    ∃ r, 0 < r ∧ r ≤ traceRadius ∧ oddScale r N = j ∧
      b < zoomWeight r * f (2*j+1) := by
  obtain ⟨pos,le,fit,lt⟩ := endpoints hj
  by_cases hp : 0 < f (2*j+1)
  · rw [value,mark,if_pos hp.le] at hb
    let u := stop N j
    have up : 0 < u := pos.trans_le le
    have wp := zoomWeight_pos up (fit.trans_lt radius_lt)
    have total := mul_pos wp hp
    obtain ⟨q,qp,q1,hq⟩ := eighth ((div_lt_one total).mpr hb)
    let s := max (edge N j) (q*u)
    have qu : q*u < u := mul_lt_of_lt_one_left up q1
    have sub : s ≤ u := max_le le qu.le
    have sp : 0 < s := pos.trans_le (le_max_left _ _)
    have inside : s < edge N (j+1) := max_lt lt (qu.trans_le (min_le_right _ _))
    refine ⟨s,sp,sub.trans fit,(address sp).mpr ⟨le_max_left _ _,inside⟩,?_⟩
    have logle := Real.log_le_log (inv_pos.mpr up) (inv_anti₀ sp sub)
    have logpos := Real.log_pos (one_lt_inv_iff₀.mpr ⟨up,fit.trans_lt radius_lt⟩)
    apply ((div_lt_iff₀ total).mp hq).trans_le
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [zoomWeight,zoomWeight,← mul_assoc,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (mul_pos qp up).le (le_max_right _ _) _)
      (pow_le_pow_left₀ logpos.le logle _) (sq_nonneg _) (pow_nonneg sp.le _)
  · refine ⟨edge N j,pos,le.trans fit,(address pos).mpr ⟨le_rfl,lt⟩,?_⟩
    rcases (le_of_not_gt hp).eq_or_lt with zero | neg
    · simpa only [value,zero,mul_zero] using hb
    · rwa [value,mark,if_neg neg.not_ge] at hb

theorem wins (h : (slots N).Nonempty) (f : ℕ → ℝ) :
    ∃ j ∈ slots N, value N f j = peak N f :=
  Finset.mem_image.mp (maximum h f).1

theorem nonempty (hp : 0 < peak N f) : (slots N).Nonempty := by
  by_contra hn
  have he : ¬ (scores N f).Nonempty := fun e => hn (Finset.image_nonempty.mp e)
  rw [peak, dif_neg he] at hp
  exact lt_irrefl _ hp

theorem positive_iff :
    0 < peak N f ↔ ∃ k ∈ slots N, 0 < f (2*k+1) := by
  have weight (k) (hk : k ∈ slots N) : 0 < zoomWeight (mark N f k) := by
    obtain ⟨lo,le,hi,_⟩ := endpoints hk
    unfold mark
    split
    · exact zoomWeight_pos (lo.trans_le le) (hi.trans_lt radius_lt)
    · exact zoomWeight_pos lo ((le.trans hi).trans_lt radius_lt)
  constructor
  · intro hp
    obtain ⟨k,hk,eq⟩ := wins (nonempty hp) f
    exact ⟨k,hk,pos_of_mul_pos_right (hp.trans_eq eq.symm) (weight k hk).le⟩
  · rintro ⟨k,hk,hp⟩
    exact (mul_pos (weight k hk) hp).trans_le
      ((maximum ⟨k,hk⟩ f).2 (show value N f k ∈ (↑(scores N f) : Set ℝ) from
        Finset.mem_image_of_mem _ hk))

theorem peak_congr {f' : ℕ → ℝ} (same : ∀ k ∈ slots N, f (2*k+1) = f' (2*k+1)) :
    peak N f = peak N f' := by
  have eq : scores N f = scores N f' := by
    refine Finset.image_congr ?_
    intro k hk
    rw [value,value,mark,mark,same k hk]
  unfold peak
  rw [eq]

theorem attained (h : 0 < peak N f) :
    IsGreatest ((fun j => value N f j / peak N f) '' (↑(slots N) : Set ℕ)) 1 := by
  have ne := nonempty h
  obtain ⟨j,hj,eq⟩ := wins ne f
  refine ⟨⟨j,hj,by exact (congrArg (· / peak N f) eq).trans (div_self h.ne')⟩,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact (div_le_one h).mpr ((maximum ne f).2 (Finset.mem_image_of_mem _ hk))

theorem below (hne : (slots N).Nonempty) {b : ℝ} (hb : b < peak N f) :
    ∃ r, 0 < r ∧ r ≤ traceRadius ∧ 1 ≤ oddScale r N ∧ b < zoomWeight r * f (oddAddress N r) := by
  obtain ⟨j,hj,eq⟩ := wins hne f
  obtain ⟨r,rp,fit,idx,lt⟩ := realize (f := f) hj (hb.trans_eq eq.symm)
  exact ⟨r,rp,fit,idx.symm ▸ (Finset.mem_Icc.mp hj).1,by rw [oddAddress,idx]; exact lt⟩

/-- The finite constructor uses the marked cell itself for saturation.
An empty or nonpositive table has zero normalized scores. -/
def normalized (N : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  (Real.sqrt (peak N f))⁻¹ ^ 2 * value N f j

theorem saturation (N : ℕ) (f : ℕ → ℝ) :
    (0 < peak N f ∧
      IsGreatest (normalized N f '' (↑(slots N) : Set ℕ)) 1) ∨
    (peak N f ≤ 0 ∧ ∀ j, normalized N f j = 0) := by
  rcases lt_or_ge 0 (peak N f) with pos | zero
  · have eq : normalized N f = fun j => value N f j / peak N f := by
      funext j
      rw [normalized,inv_pow,Real.sq_sqrt pos.le,div_eq_mul_inv,mul_comm]
    exact Or.inl ⟨pos,eq.symm ▸ attained pos⟩
  · refine Or.inr ⟨zero,fun j => ?_⟩
    rw [normalized,Real.sqrt_eq_zero_of_nonpos zero,inv_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]

end
end Foundations.Substitutions.WilsonTick.CloverNative.UVCells
