import Foundations.Substitutions.WilsonTick.RavelTraceNewton

/-! # Transport of the Wilson differences between successive cuts

The flux out of the first k+1 orders is exactly the next difference,
with multiplicity given by the positions in the interval. -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section

def traceCutMass (a : ℕ → ℝ) (n H k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), traceNewtonWeight a H n j

def traceCutFlux (a : ℕ → ℝ) (n H k : ℕ) :=
  ((H-n).choose k : ℝ) * traceDiff a (k+1) (H-k)

/-- Pascal's two terms are the part retained at one order and the part
received from its predecessor. The total change is the single outgoing term. -/
theorem traceCutMass_step (a : ℕ → ℝ) {n H : ℕ} (hn : n ≤ H) (k : ℕ) :
    traceCutMass a n H k - traceCutMass a n (H+1) k = traceCutFlux a n H k := by
  induction k with
  | zero => simp [traceCutMass,traceCutFlux,traceNewtonWeight,traceDiff]
  | succ k ih =>
    have step (m : ℕ) : traceCutMass a n m (k+1) =
        traceCutMass a n m k + traceNewtonWeight a m n (k+1) :=
      Finset.sum_range_succ _ _
    rw [step,step,show ∀ x y z w : ℝ, x+y-(z+w) = x-z+y-w by intros; ring,ih]
    unfold traceCutFlux traceNewtonWeight
    rw [show H+1-n = H-n+1 by omega,Nat.choose_succ_succ',Nat.cast_add,
      show H+1-(k+1) = H-k by omega]
    by_cases hk : k < H
    · conv_rhs => rw [traceDiff.eq_2]
      rw [show H-(k+1)+1 = H-k by omega]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : H-n < k+1)]
      simp

/-- Complete telescoping identity including the initial and final cuts. -/
theorem traceCutMass_between (a : ℕ → ℝ) {n A H : ℕ} (hn : n ≤ A) (hA : A ≤ H) (k : ℕ) :
    traceCutMass a n A k =
      traceCutMass a n H k + ∑ j ∈ Finset.Ico A H, traceCutFlux a n j k := by
  induction H,hA using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    linarith only [ih,traceCutMass_step a (hn.trans hm) k]

theorem traceCutMass_start (a : ℕ → ℝ) (n k : ℕ) : traceCutMass a n n k = a n := by
  unfold traceCutMass
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [traceNewtonWeight,traceDiff]
  · intro j _ hj
    simp [traceNewtonWeight,Nat.choose_eq_zero_of_lt (show 0 < j by omega)]

theorem trace_recover_from_flux (a : ℕ → ℝ) {n H : ℕ} (hn : n ≤ H) (k : ℕ) :
    a n = traceCutMass a n H k + ∑ j ∈ Finset.Ico n H, traceCutFlux a n j k := by
  exact (traceCutMass_start a n k).symm.trans (traceCutMass_between a le_rfl hn k)

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (w : SlabWeight l) (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)

include hl hh hβ in
theorem traceCutFlux_nonneg {n H : ℕ} (hn : 1 ≤ n) (h₀ : n ≤ H) (hH : H < h) (k : ℕ) :
    0 ≤ traceCutFlux (slabProfile w (wilsonLaw g l β haar)) n H k := by
  by_cases hk : k < H
  · exact mul_nonneg (Nat.cast_nonneg _) (slab_diff_nonneg haar w hl hh hβ (by omega) (by omega))
  · by_cases hpos : 0 < H
    · simp [traceCutFlux,Nat.choose_eq_zero_of_lt (by omega : H-n < k)]
    · omega

private theorem choose_compare_cut {H n m k : ℕ} (hfit : 2*m+2*k ≤ H) :
    ∀ j ≤ k, ((H-n).choose j : ℝ) ≤ 2^j * ((H-m).choose j : ℝ) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have e : ((H-n-j : ℕ) : ℝ) ≤ 2 * ((H-m-j : ℕ) : ℝ) := by
      exact_mod_cast (show H-n-j ≤ 2*(H-m-j) by omega)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j+1 : ℕ) : ℝ))
    rw [← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul,mul_assoc (2^(j+1) : ℝ),
      ← Nat.cast_mul ((H-m).choose (j+1)) (j+1),Nat.choose_succ_right_eq,Nat.cast_mul]
    exact (mul_le_mul (ih (by omega)) e (by positivity) (by positivity)).trans_eq
      (by rw [pow_succ]; ring)


include hl hh hβ in
theorem traceCutMass_bound {H m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hH : H ≤ h) (hfit : 2*m+2*k ≤ H) :
    let a := slabProfile w (wilsonLaw g l β haar)
    0 ≤ traceCutMass a n H k ∧ traceCutMass a n H k ≤ (2:ℝ)^k * a m := by
  let a := slabProfile w (wilsonLaw g l β haar)
  refine ⟨Finset.sum_nonneg (fun j _ => slab_newton_nonneg haar w hl hh hβ hH hn j),?_⟩
  change traceCutMass a n H k ≤ (2:ℝ)^k * a m
  rw [trace_newton_at_cut a (show m ≤ H by omega),Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (2:ℝ)^k * traceNewtonWeight a H m j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      unfold traceNewtonWeight
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (slab_diff_nonneg haar w hl hh hβ (by omega) (by omega))
      exact (choose_compare_cut hfit j hj').trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj')
          (Nat.cast_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun j _ _ => mul_nonneg (by positivity) (slab_newton_nonneg haar w hl hh hβ hH hm j)

/-- The ninth differences are summed over the actual ordered addresses.
Their coefficients are integer multiplicities with no spectral input. -/
def traceNinthSum (a : ℕ → ℝ) (n H : ℕ) :=
  ∑ j ∈ Finset.Ico n H, traceCutFlux a n j 8

theorem cellMoment_ninth_sum (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (he : (C.period p * C.denominator N).val = 2*h) (hh' : 2 ≤ h)
    (hb : 0 ≤ C.beta N p) {H m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hnH : n ≤ H) (hH : H ≤ h) (hfit : 2*m+16 ≤ H) :
    let a := cellMomentProfile C Z N p
    (∀ j ∈ Finset.Ico n H, 0 ≤ traceCutFlux a n j 8) ∧
    0 ≤ a n - traceNinthSum a n H ∧ a n - traceNinthSum a n H ≤ 256 * a m := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let a := cellMomentProfile C Z N p
  have terms (j) (hj : j ∈ Finset.Ico n H) : 0 ≤ traceCutFlux a n j 8 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    unfold a
    rw [cellMomentProfile_eq]
    exact traceCutFlux_nonneg C.haar _ he hh' hb hn h₁ (by omega) _
  have b : 0 ≤ traceCutMass a n H 8 ∧ traceCutMass a n H 8 ≤ (2:ℝ)^8 * a m := by
    unfold a
    rw [cellMomentProfile_eq]
    exact traceCutMass_bound C.haar _ he hh' hb hm hn hH hfit
  have e : a n - traceNinthSum a n H = traceCutMass a n H 8 := by
    rw [trace_recover_from_flux a hnH 8,traceNinthSum,add_sub_cancel_right]
  refine ⟨terms,?_⟩
  change 0 ≤ a n - traceNinthSum a n H ∧ a n - traceNinthSum a n H ≤ 256 * a m
  rw [e]
  norm_num at b
  exact b


/-- The discrete comparison kernel of scaling dimension eight, with
natural variable order to keep its successive differences exact. -/
def inverseRising (d n : ℕ) : ℝ := ((n.ascFactorial d : ℕ) : ℝ)⁻¹

theorem inverseRising_step (d n : ℕ) (hn : 1 ≤ n) :
    inverseRising d n - inverseRising d (n+1) = d * inverseRising (d+1) n := by
  have h : 0 < (n.ascFactorial (d+1) : ℝ) := by
    exact_mod_cast (Nat.pow_pos (by omega : 0 < n)).trans_le (Nat.pow_succ_le_ascFactorial n (d+1))
  have h₁ : (n.ascFactorial (d+1) : ℝ) = (n+d : ℝ) * n.ascFactorial d := by
    rw [Nat.ascFactorial_succ]
    push_cast
    ring
  have h₂ : (n.ascFactorial (d+1) : ℝ) = (n : ℝ) * (n+1).ascFactorial d := by
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial,Nat.cast_mul]
  have hp : (n.ascFactorial d : ℝ) ≠ 0 := by intro he; rw [h₁,he,mul_zero] at h; exact lt_irrefl _ h
  have hq : ((n+1).ascFactorial d : ℝ) ≠ 0 := by intro he; rw [h₂,he,mul_zero] at h; exact lt_irrefl _ h
  unfold inverseRising
  apply mul_right_cancel₀ h.ne'
  rw [sub_mul,mul_assoc,inv_mul_cancel₀ h.ne',mul_one]
  conv_lhs =>
    lhs
    rw [h₁,mul_left_comm,inv_mul_cancel₀ hp,mul_one]
  conv_lhs =>
    rhs
    rw [h₂,mul_left_comm,inv_mul_cancel₀ hq,mul_one]
  ring

theorem traceDiff_inverseRising (d k n : ℕ) (hn : 1 ≤ n) :
    traceDiff (inverseRising d) k n =
      (d.ascFactorial k : ℝ) * inverseRising (d+k) n := by
  induction k generalizing n with
  | zero => simp [traceDiff]
  | succ k ih =>
    rw [traceDiff.eq_2, ih n hn, ih (n+1) (by omega),← mul_sub,inverseRising_step _ _ hn,
      Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,← Nat.add_assoc]
    ring

/-- Exact kernel for order nine. -/
theorem inverseRising_flux (n j : ℕ) (hn : 1 ≤ n) :
    traceCutFlux (inverseRising 8) n j 8 =
      ((j-n).choose 8 : ℝ) * ((8 : ℕ).ascFactorial 9 * inverseRising 17 (j-8)) := by
  by_cases h : 8 ≤ j-n
  · rw [traceCutFlux,traceDiff_inverseRising _ _ _ (by omega)]
  · rw [traceCutFlux,Nat.choose_eq_zero_of_lt (by omega : j-n < 8)]
    simp


private theorem rising_pos (d n : ℕ) (hn : 1 ≤ n) : 0 < inverseRising d n := by
  apply inv_pos.mpr
  exact_mod_cast (Nat.pow_pos (by omega : 0 < n)).trans_le (Nat.pow_succ_le_ascFactorial n d)

/-- Relative contribution of one address in the exact comparison kernel. -/
def traceAddressWeight (n j : ℕ) :=
  traceCutFlux (inverseRising 8) n j 8 / inverseRising 8 n

def traceAddressValue (a : ℕ → ℝ) (j : ℕ) :=
  traceDiff a 9 (j-8) / traceDiff (inverseRising 8) 9 (j-8)

theorem traceAddressWeight_nonneg {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    0 ≤ traceAddressWeight n j := by
  unfold traceAddressWeight
  rw [inverseRising_flux _ _ hn]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (inv_nonneg.mpr (Nat.cast_nonneg _)))) (rising_pos _ _ hn).le

theorem traceAddress_reconstruct (a : ℕ → ℝ) {n H : ℕ} (hn : 1 ≤ n) (hH : n ≤ H) :
    a n / inverseRising 8 n = traceCutMass a n H 8 / inverseRising 8 n +
      ∑ j ∈ Finset.Ico n H, traceAddressWeight n j * traceAddressValue a j := by
  rw [trace_recover_from_flux a hH 8,add_div,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold traceAddressWeight traceAddressValue traceCutFlux
  by_cases hj : 8 ≤ j-n
  · have hp : 0 < traceDiff (inverseRising 8) 9 (j-8) := by
      rw [traceDiff_inverseRising _ _ _ (by omega)]
      exact mul_pos (by norm_num [Nat.ascFactorial]) (rising_pos _ _ (by omega))
    change _ = (_ * traceDiff (inverseRising 8) 9 (j-8) / _) * _
    have hpos := rising_pos 8 n hn
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : j-n < 8)]
    simp

theorem traceAddress_mass {n H : ℕ} (hn : 1 ≤ n) (hH : n ≤ H) :
    traceCutMass (inverseRising 8) n H 8 / inverseRising 8 n +
      ∑ j ∈ Finset.Ico n H, traceAddressWeight n j = 1 := by
  unfold traceAddressWeight
  rw [← Finset.sum_div,← add_div,← trace_recover_from_flux _ hH,div_self (rising_pos 8 _ hn).ne']

/-- The total weight remaining past a freely chosen late cut is bounded
by the eighth power of the scale ratio, with the lattice shifts included. -/
theorem traceAddress_tail {n m H : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hfit : 2*m+16 ≤ H) :
    0 ≤ traceCutMass (inverseRising 8) n H 8 / inverseRising 8 n ∧
    traceCutMass (inverseRising 8) n H 8 / inverseRising 8 n ≤
      256 * (inverseRising 8 m / inverseRising 8 n) := by
  let a := inverseRising 8
  have pos (j : ℕ) (hj : j ≤ 8) : 0 ≤ traceDiff a j (H-j) := by
    unfold a
    rw [traceDiff_inverseRising _ _ _ (by omega)]
    exact mul_nonneg (Nat.cast_nonneg _) (rising_pos _ _ (by omega)).le
  have lo : 0 ≤ traceCutMass a n H 8 := Finset.sum_nonneg fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (pos j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have e : traceCutMass a m H 8 ≤ a m := by
    rw [trace_recover_from_flux a (show m ≤ H by omega) 8]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by
      rw [show a = inverseRising 8 from rfl, inverseRising_flux _ _ hm]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))))
  have bound : traceCutMass a n H 8 ≤ 256 * traceCutMass a m H 8 := by
    unfold traceCutMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold traceNewtonWeight
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pos j hj')
    have cmp := choose_compare_cut (n := n) (k := 8) hfit j hj'
    exact cmp.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj').trans (by norm_num)) (Nat.cast_nonneg _))
  rw [← mul_div_assoc]
  exact ⟨div_nonneg lo (rising_pos _ _ hn).le, div_le_div_of_nonneg_right
    (bound.trans (mul_le_mul_of_nonneg_left e (by norm_num))) (rising_pos _ _ hn).le⟩

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.cellMoment_ninth_sum

#print axioms Foundations.Substitutions.WilsonTick.inverseRising_flux

#print axioms Foundations.Substitutions.WilsonTick.traceAddress_reconstruct
#print axioms Foundations.Substitutions.WilsonTick.traceAddress_tail
