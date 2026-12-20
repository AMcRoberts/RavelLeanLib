import Foundations.Substitutions.WilsonTick.RavelTraceDifferences

/-! # Recovering the undifferenced Wilson correlation from a common cut -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

/-- Newton expansion read back from the last site of the interval. -/
theorem trace_newton (a : ℕ → ℝ) (n m : ℕ) :
    a n = ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * traceDiff a j (n+(m-j)) := by
  induction m with
  | zero => simp [traceDiff]
  | succ m ih =>
    rw [Finset.sum_choose_succ_mul (fun j k => traceDiff a j (n+k)) m, ← Finset.sum_add_distrib]
    refine ih.trans (Finset.sum_congr rfl fun j hj => ?_)
    have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [traceDiff.eq_2,show n+(m+1-j) = n+(m-j)+1 by omega]
    ring

/-- A fixed endpoint gives one list of coefficients for the full half-period. -/
def traceNewtonWeight (a : ℕ → ℝ) (H n j : ℕ) :=
  ((H-n).choose j : ℝ) * traceDiff a j (H-j)

theorem trace_newton_at_cut (a : ℕ → ℝ) {H n : ℕ} (hn : n ≤ H) :
    a n = ∑ j ∈ Finset.range (H+1), traceNewtonWeight a H n j := by
  rw [trace_newton a n (H-n)]
  calc
    _ = ∑ j ∈ Finset.range (H-n+1), traceNewtonWeight a H n j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [traceNewtonWeight, show n+(H-n-j) = H-j by omega]
    _ = _ := Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => by
      have h : H-n < j := by simp only [Finset.mem_range] at hj; omega
      simp [traceNewtonWeight,Nat.choose_eq_zero_of_lt h]

private theorem choose_transfer (m l j : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hml : m ≤ l) (h : (m : ℝ) ≤ q*l) :
    (m.choose j : ℝ) ≤ q^j * (l.choose j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : m ≤ j
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < j+1),Nat.cast_zero]
      positivity
    have he : ((m-j : ℕ) : ℝ) ≤ q * ((l-j : ℕ) : ℝ) := by
      by_cases hq1 : q ≤ 1
      · rw [Nat.cast_sub (by omega : j ≤ m), Nat.cast_sub (by omega : j ≤ l)]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      · exact (Nat.cast_le.mpr (Nat.sub_le_sub_right hml j)).trans
          (le_mul_of_one_le_left (by positivity) (le_of_not_ge hq1))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j+1 : ℕ) : ℝ))
    rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul, mul_assoc (q^(j+1)),
      ← Nat.cast_mul (l.choose (j+1)) (j+1), Nat.choose_succ_right_eq, Nat.cast_mul]
    exact (mul_le_mul ih he (by positivity) (by positivity)).trans_eq (by rw [pow_succ]; ring)

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (w : SlabWeight l) (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)

include hl hh hβ in
theorem slab_newton_nonneg {H n : ℕ} (hH : H ≤ h) (hn : 1 ≤ n) (j : ℕ) :
    0 ≤ traceNewtonWeight (slabProfile w (wilsonLaw g l β haar)) H n j := by
  by_cases hj : j < H
  · exact mul_nonneg (Nat.cast_nonneg _) (slab_diff_nonneg haar w hl hh hβ (by omega) (by omega))
  · by_cases hpos : 0 < H
    · simp [traceNewtonWeight,Nat.choose_eq_zero_of_lt (by omega : H-n < j)]
    · have hz : H = 0 := by omega
      subst H
      cases j with
      | zero =>
        simp only [traceNewtonWeight, traceDiff, Nat.choose_zero_right, Nat.cast_one, one_mul]
        exact weightedSlabCorr_nonneg haar hl hh w hβ _
      | succ j => simp [traceNewtonWeight]

include hl hh hβ in
/-- For a later separation every omitted order loses a geometric factor.
The earlier correlation pays for the entire tail with constant one. -/
theorem slab_newton_tail {H m n : ℕ} (hH : H ≤ h) (hm : 1 ≤ m)
    (hmn : m ≤ n) (hn : n ≤ H) (J : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ratio : ((H-n : ℕ) : ℝ) ≤ q * ((H-m : ℕ) : ℝ)) :
    let a := slabProfile w (wilsonLaw g l β haar)
    0 ≤ a n - ∑ j ∈ Finset.range J, traceNewtonWeight a H n j ∧
    a n - (∑ j ∈ Finset.range J, traceNewtonWeight a H n j) ≤ q^J * a m := by
  let a := slabProfile w (wilsonLaw g l β haar)
  let A := Finset.range (max J (H+1))
  have full (i : ℕ) (hi : i ≤ H) : a i = ∑ j ∈ A, traceNewtonWeight a H i j := by
    refine (trace_newton_at_cut a hi).trans
      (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [traceNewtonWeight, Nat.choose_eq_zero_of_lt (by omega : H-i < j)]
  have subset : Finset.range J ⊆ A := Finset.range_mono (le_max_left _ _)
  have eq : a n - (∑ j ∈ Finset.range J, traceNewtonWeight a H n j) =
      ∑ j ∈ A \ Finset.range J, traceNewtonWeight a H n j := by
    rw [full n hn,← Finset.sum_sdiff subset]
    ring
  change 0 ≤ a n - _ ∧ a n - _ ≤ _ * a m
  rw [eq,full m (hmn.trans hn), Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun j _ => slab_newton_nonneg haar w hl hh hβ hH (hm.trans hmn) j, ?_⟩
  calc
    _ ≤ ∑ j ∈ A \ Finset.range J, q^J * traceNewtonWeight a H m j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : J ≤ j := Nat.le_of_not_gt (fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr h))
      by_cases hjH : j < H
      · have hc := choose_transfer (H-n) (H-m) j q hq (by omega) ratio
        have cp := pow_le_pow_of_le_one hq hq' hj'
        unfold traceNewtonWeight
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (hc.trans (mul_le_mul_of_nonneg_right cp (Nat.cast_nonneg _)))
          (slab_diff_nonneg haar w hl hh hβ (by omega) (by omega))
      · rw [traceNewtonWeight, Nat.choose_eq_zero_of_lt (by omega : H-n < j),Nat.cast_zero,zero_mul]
        exact mul_nonneg (by positivity) (slab_newton_nonneg haar w hl hh hβ hH hm j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j _ _ => mul_nonneg (by positivity) (slab_newton_nonneg haar w hl hh hβ hH hm j))


/-- The first nine exact endpoint terms of a block with cuts n, 2n, 3n. -/
def traceLowOrders (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 9, traceNewtonWeight a (3*n) (2*n) j

def traceRescaled (a : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)^8 * a n

def traceBlockInput (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((2*n : ℕ) : ℝ)^8 * traceLowOrders a n

include hl hh hβ in
theorem slab_doubling {n : ℕ} (hn : 1 ≤ n) (hfit : 3*n ≤ h) :
    let a := slabProfile w (wilsonLaw g l β haar)
    0 ≤ traceBlockInput a n ∧
      0 ≤ traceRescaled a (2*n) - traceBlockInput a n ∧
      traceRescaled a (2*n) - traceBlockInput a n ≤ traceRescaled a n / 2 := by
  let a := slabProfile w (wilsonLaw g l β haar)
  have ratio : (((3*n - 2*n : ℕ) : ℝ)) ≤ (1/2 : ℝ) * ((3*n - n : ℕ) : ℝ) := by
    rw [show 3*n - 2*n = n by omega,show 3*n-n = 2*n by omega]
    push_cast
    linarith
  obtain ⟨hlo,hhi⟩ := slab_newton_tail haar w hl hh hβ hfit hn
    (show n ≤ 2*n by omega) (by omega) 9 (by norm_num) (by norm_num) ratio
  have hnpos : 0 ≤ traceLowOrders a n :=
    Finset.sum_nonneg fun j _ => slab_newton_nonneg haar w hl hh hβ hfit (by omega : 1 ≤ 2*n) j
  have p : 0 ≤ ((2*n : ℕ) : ℝ)^8 := by positivity
  change 0 ≤ a (2*n) - traceLowOrders a n at hlo
  change a (2*n) - traceLowOrders a n ≤ (1/2 : ℝ)^9 * a n at hhi
  change 0 ≤ traceBlockInput a n ∧ 0 ≤ traceRescaled a (2*n) - traceBlockInput a n ∧
      traceRescaled a (2*n) - traceBlockInput a n ≤ traceRescaled a n / 2
  unfold traceRescaled traceBlockInput
  rw [← mul_sub]
  refine ⟨mul_nonneg p hnpos,mul_nonneg p hlo,(mul_le_mul_of_nonneg_left hhi p).trans_eq ?_⟩
  push_cast
  ring

/-- Discounted sum of the low orders over the exact doubling path. -/
def traceBlockSum (a : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => traceBlockInput a (2^k*n) + traceBlockSum a n k / 2

include hl hh hβ in
theorem slab_all_doublings {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hfit : 3*(2^k*n) ≤ 2*h) :
    let a := slabProfile w (wilsonLaw g l β haar)
    traceRescaled a (2^k*n) ≤ traceBlockSum a n k + traceRescaled a n / (2:ℝ)^k := by
  let a := slabProfile w (wilsonLaw g l β haar)
  induction k with
  | zero => simp [traceBlockSum]
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at hfit
    have step : traceRescaled a (2*(2^k*n)) - traceBlockInput a (2^k*n) ≤
        traceRescaled a (2^k*n)/2 :=
      (slab_doubling haar w hl hh hβ (by exact Nat.mul_pos (by positivity) hn) (by omega)).2.2
    have prev : traceRescaled a (2^k*n) ≤ traceBlockSum a n k + traceRescaled a n / (2:ℝ)^k :=
      ih (by omega)
    change traceRescaled a (2^(k+1)*n) ≤ traceBlockSum a n (k+1) + traceRescaled a n / (2:ℝ)^(k+1)
    rw [pow_succ' (2 : ℕ),Nat.mul_assoc,traceBlockSum,pow_succ,← div_div]
    linarith


/-- Single-site source for an arbitrary field normalization. -/
def tracePointSource (l : ℕ+) (z : ℝ) (t : ZMod l.val) (x : Site l) : ℝ :=
  if x = Pi.single timeAxis t then z else 0

def tracePointWeight (l : ℕ+) (z : ℝ) : SlabWeight l :=
  cellSlice (tracePointSource l z 0) 0

private theorem tracePoint_slice (z : ℝ) (t : ZMod l.val) :
    cellSlice (tracePointSource l z t) t = tracePointWeight l z := by
  have e : copySlice timeAxis t (tracePointSource l z t) =
      copySlice timeAxis 0 (tracePointSource l z 0) := by
    funext x
    have same (u : ZMod l.val) : Function.update x timeAxis u = Pi.single timeAxis u ↔
        ∀ i, i ≠ timeAxis → x i = 0 := by
      constructor
      · intro eq i hi
        simpa [hi] using congrFun eq i
      · intro h
        funext i
        by_cases hi : i = timeAxis
        · subst i; simp
        · simp [hi,h i hi]
    simp only [copySlice,tracePointSource,same]
  unfold tracePointWeight
  rw [← cellSlice_copy t 0,e,cellSlice_copy]

omit [haar.IsHaarMeasure] in
theorem cellPoint_profile (z : ℝ) (n : ℕ) :
    let μ := wilsonLaw g l β haar
    z^2 * cellPair μ (tsite l n) 0 = slabProfile (tracePointWeight l z) μ n := by
  let μ := wilsonLaw g l β haar
  have onS (t : ZMod l.val) : OnSlice (tracePointSource l z t) t := by
    intro x hx
    have ne : x ≠ Pi.single timeAxis t := by
      intro eq
      exact hx (by rw [eq,Pi.single_eq_same])
    simp [tracePointSource,ne]
  have e := cellBilinear_slice (β := β) haar (onS n) (onS 0)
  dsimp only at e
  rw [tracePoint_slice,tracePoint_slice,slabPair,weightedSlabCorr_pair,sub_zero] at e
  refine Eq.trans ?_ e
  simp [cellBilinear,tracePointSource,ite_mul,mul_ite,tsite,pow_two]

def cellMomentProfile (C : WilsonFamily g) (Z : ℕ → ℝ) (N p n : ℕ) : ℝ :=
  ((cellFamily C Z).finiteMoment N p (fun _ : Fin 2 => Sum.inr 1)
    ![tsite (C.period p * C.denominator N) n,0]).re

theorem cellMomentProfile_eq (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ) :
    let L := C.period p * C.denominator N
    cellMomentProfile C Z N p = slabProfile (tracePointWeight L (Z N))
      (wilsonLaw g L (C.beta N p) C.haar) := by
  have : IsProbabilityMeasure C.haar := C.probability
  funext n
  exact (congrArg Complex.re (cellMoment_pair C Z N p (tsite _ n) 0)).trans
    (cellPoint_profile C.haar (Z N) n)

/-- The actual, undifferenced and renormalized Wilson two-point function.
The estimate includes the complete inherited value at the starting scale. -/
theorem cellMoment_doublings (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (he : (C.period p * C.denominator N).val = 2*h) (hh' : 2 ≤ h)
    (hb : 0 ≤ C.beta N p) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (fit : 3*(2^k*n) ≤ 2*h) :
    let a := cellMomentProfile C Z N p
    traceRescaled a (2^k*n) ≤ traceBlockSum a n k + traceRescaled a n / (2:ℝ)^k := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  dsimp only
  rw [cellMomentProfile_eq]
  exact slab_all_doublings C.haar _ he hh' hb hn k fit

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.slab_newton_tail

#print axioms Foundations.Substitutions.WilsonTick.slab_all_doublings

#print axioms Foundations.Substitutions.WilsonTick.cellMoment_doublings
