import Foundations.Substitutions.WilsonTick.RavelBoundaryAmplitude

/-! # The logarithmic weight under the exact distribution of cut addresses -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section

private theorem rising_positive {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : 0 < inverseRising d n := by
  apply inv_pos.mpr
  exact_mod_cast (Nat.pow_pos (by omega : 0 < n)).trans_le (Nat.pow_succ_le_ascFactorial n d)

private theorem rising_lower {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ((n : ℝ) + d) * inverseRising (d+1) n = inverseRising d n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold inverseRising
  rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,mul_inv]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

/-- Exact one-power transfer at every positive address. -/
private theorem lower_difference {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    7 * ((n : ℝ) + (7+k : ℕ)) * traceDiff (inverseRising 8) k n =
      ((7+k : ℕ) : ℝ) * traceDiff (inverseRising 7) k n := by
  rw [traceDiff_inverseRising _ _ _ hn,traceDiff_inverseRising _ _ _ hn]
  have e : (7 : ℝ) * (Nat.ascFactorial 8 k : ℝ) =
      ((7+k : ℕ) : ℝ) * (Nat.ascFactorial 7 k : ℝ) := by
    exact_mod_cast Nat.succ_ascFactorial 7 k
  rw [show 8+k = 7+k+1 by omega]
  calc
    _ = (7 * (Nat.ascFactorial 8 k : ℝ)) *
        (((n : ℝ)+(7+k : ℕ)) * inverseRising (7+k+1) n) := by ring
    _ = _ := by rw [rising_lower hn,e,mul_assoc]

private theorem flux_lower {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    7 * ((j : ℝ) + 8) * traceCutFlux (inverseRising 8) n j 8 =
      16 * traceCutFlux (inverseRising 7) n j 8 := by
  unfold traceCutFlux
  by_cases hj : 8 ≤ j-n
  · have e := lower_difference (show 1 ≤ j-8 by omega) 9
    rw [show ((j-8 : ℕ) : ℝ) + ((7+9 : ℕ) : ℝ) = (j : ℝ)+8 by
      rw [Nat.cast_sub (by omega : 8 ≤ j)]; norm_num; ring] at e
    rw [mul_left_comm, e, mul_left_comm]
    norm_num
  · simp [Nat.choose_eq_zero_of_lt (show j-n < 8 by omega)]

private theorem endpoint_lower {H : ℕ} (hH : 9 ≤ H) (n : ℕ) :
    7 * ((H : ℝ)+7) * traceCutMass (inverseRising 8) n H 8 ≤
      16 * traceCutMass (inverseRising 7) n H 8 := by
  unfold traceCutMass
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hjH : 1 ≤ H-j := by omega
  have e := lower_difference hjH j
  rw [show ((H-j : ℕ) : ℝ) + ((7+j : ℕ) : ℝ) = (H : ℝ)+7 by
    rw [Nat.cast_sub (by omega : j ≤ H),Nat.cast_add]; norm_num] at e
  have hp : 0 ≤ traceDiff (inverseRising 7) j (H-j) := by
    rw [traceDiff_inverseRising _ _ _ hjH]
    exact mul_nonneg (Nat.cast_nonneg _) (rising_positive hjH _).le
  unfold traceNewtonWeight
  rw [mul_left_comm,e,mul_left_comm (16 : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 7+j ≤ 16 by omega)) hp) (Nat.cast_nonneg _)

def traceEndpointWeight (n H : ℕ) := traceCutMass (inverseRising 8) n H 8 / inverseRising 8 n

/-- The cut weights plus their endpoint atom have a uniform first moment
on the scale n. All constants are independent of the final cut H. -/
theorem traceAddress_first_moment {n H : ℕ} (hn : 1 ≤ n) (hnH : n ≤ H) (hH : 9 ≤ H) :
    ((H : ℝ)+7) * traceEndpointWeight n H +
      ∑ j ∈ Finset.Ico n H, ((j : ℝ)+8) * traceAddressWeight n j ≤
        16 / 7 * ((n : ℝ)+7) := by
  have h := endpoint_lower hH n
  have e := trace_recover_from_flux (inverseRising 7) hnH 8
  have hpos := rising_positive hn 8
  unfold traceEndpointWeight traceAddressWeight
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,← add_div,div_le_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 7)
  rw [mul_add,← mul_assoc (7 : ℝ),Finset.mul_sum]
  have eq (j : ℕ) : 7 * (((j : ℝ)+8) * traceCutFlux (inverseRising 8) n j 8) =
      16 * traceCutFlux (inverseRising 7) n j 8 := by rw [← mul_assoc,flux_lower hn]
  simp_rw [eq]
  rw [← Finset.mul_sum]
  have er := rising_lower hn 7
  norm_num at er
  calc
    _ ≤ 16 * traceCutMass (inverseRising 7) n H 8 +
        16 * ∑ j ∈ Finset.Ico n H, traceCutFlux (inverseRising 7) n j 8 := add_le_add_left h _
    _ = _ := by rw [← mul_add,← e,← er]; ring


private theorem log_ratio_cost {u v : ℝ} (hv : 1 ≤ v) (hu : v ≤ u) :
    0 ≤ (u/v)^2 - 1 ∧ u * ((u/v)^2 - 1) ≤ 14 * Real.exp (u-v) := by
  have vp : 0 < v := by linarith
  have hp : 1 ≤ u/v := (one_le_div vp).mpr hu
  have hd : 0 ≤ u-v := by linarith
  have hf (k : ℕ) : (u-v)^k ≤ (k.factorial : ℝ) * Real.exp (u-v) := by
    have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact ((div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp _ hd k)).trans_eq (mul_comm _ _)
  refine ⟨by nlinarith,?_⟩
  calc
    _ = 2*(u-v) + 3*(u-v)^2/v + (u-v)^3/v^2 := by field_simp; ring
    _ ≤ 2*(u-v) + 3*(u-v)^2 + (u-v)^3 := by
      have h2 : 1 ≤ v^2 := by nlinarith
      exact add_le_add (add_le_add le_rfl (div_le_self (by positivity) hv))
        (div_le_self (by positivity) h2)
    _ ≤ _ := by
      have h1 := hf 1
      have h2 := hf 2
      have h3 := hf 3
      norm_num [Nat.factorial] at h1 h2 h3
      linarith

def traceRunningLog (D : ℝ) (n : ℕ) := Real.log (D/n)

def traceLogMass (D : ℝ) (n H : ℕ) :=
  ∑ j ∈ Finset.Ico n H, traceAddressWeight n j * (traceRunningLog D n / traceRunningLog D j)^2

theorem traceEndpoint_nonneg {n H : ℕ} (hH : 9 ≤ H) :
    0 ≤ traceEndpointWeight n H := by
  have e : 0 ≤ traceCutMass (inverseRising 8) n H 8 := by
    refine Finset.sum_nonneg fun j hj => ?_
    have h := Finset.mem_range.mp hj
    unfold traceNewtonWeight
    rw [traceDiff_inverseRising _ _ _ (by omega)]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (rising_positive (by omega) _).le)
  exact div_nonneg e (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The full error for the logarithm is controlled by the first moment
of the address measure, uniformly in the mesh and the upper cut. -/
theorem traceLogMass_control {D : ℝ} (hD : 0 < D) {n H : ℕ}
    (hn : 1 ≤ n) (hnH : n ≤ H) (hH : 9 ≤ H) (hlog : 1 ≤ traceRunningLog D H) :
    0 ≤ traceLogMass D n H + traceEndpointWeight n H - 1 ∧
    traceRunningLog D n * (traceLogMass D n H + traceEndpointWeight n H - 1) ≤ 256 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  let u := traceRunningLog D n
  have each (j) (hj : j ∈ Finset.Ico n H) :
      0 ≤ (u / traceRunningLog D j)^2 - 1 ∧
      u * ((u / traceRunningLog D j)^2 - 1) ≤ 14 * ((j : ℝ)/n) := by
    obtain ⟨hj₀,hj₁⟩ := Finset.mem_Ico.mp hj
    have le : (n : ℝ) ≤ j := by exact_mod_cast hj₀
    have lt : (j : ℝ) < H := by exact_mod_cast hj₁
    have jp := np.trans_le le
    have hp := jp.trans lt
    have a : 1 ≤ traceRunningLog D j := hlog.trans (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hD.le jp lt.le))
    have b : traceRunningLog D j ≤ u := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hD.le np le)
    have e : u - traceRunningLog D j = Real.log ((j : ℝ)/n) := by
      unfold u traceRunningLog
      rw [Real.log_div hD.ne' np.ne', Real.log_div hD.ne' jp.ne', Real.log_div jp.ne' np.ne']
      ring
    have p := log_ratio_cost a b
    rw [e,Real.exp_log (by positivity)] at p
    exact p
  have e : traceLogMass D n H + traceEndpointWeight n H - 1 =
      ∑ j ∈ Finset.Ico n H, traceAddressWeight n j * ((u / traceRunningLog D j)^2 - 1) := by
    have m := traceAddress_mass hn hnH
    unfold traceLogMass traceEndpointWeight u
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
    linarith
  rw [e]
  have pos := traceEndpoint_nonneg (n := n) hH
  have mom := traceAddress_first_moment hn hnH hH
  refine ⟨Finset.sum_nonneg fun j hj => mul_nonneg (traceAddressWeight_nonneg hn j) (each j hj).1,?_⟩
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.Ico n H, (14/(n : ℝ)) * (((j : ℝ)+8) * traceAddressWeight n j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [mul_left_comm]
      have pw := traceAddressWeight_nonneg hn j
      apply (mul_le_mul_of_nonneg_left (each j hj).2 pw).trans
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mom.trans' (le_add_of_nonneg_left
        (mul_nonneg (by positivity : 0 ≤ (H:ℝ)+7) pos))
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 14/(n:ℝ))).trans
      have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      field_simp
      linarith


/-- Every joint limit with a growing ratio between the endpoint and the
read transmits the logarithmic coefficient with multiplier exactly one. -/
theorem traceLogMass_tendsto {ι : Type*} {L : Filter ι} (D : ι → ℝ) (n H : ι → ℕ)
    (fit : ∀ᶠ i in L, 0 < D i ∧ 1 ≤ n i ∧ n i ≤ H i ∧ 9 ≤ H i ∧
      1 ≤ traceRunningLog (D i) (H i))
    (grow : Tendsto (fun i => (H i : ℝ) / (n i : ℝ)) L atTop) :
    Tendsto (fun i => traceLogMass (D i) (n i) (H i)) L (𝓝 1) := by
  have u : Tendsto (fun i => traceRunningLog (D i) (n i)) L atTop := by
    apply tendsto_atTop_mono' L _ (Real.tendsto_log_atTop.comp grow)
    filter_upwards [fit] with i hi
    obtain ⟨hd,hn,_,hH,hlog⟩ := hi
    have hp : 0 < (H i : ℝ) := by exact_mod_cast (show 0 < H i by omega)
    have np : 0 < (n i : ℝ) := by exact_mod_cast hn
    have h1 : (H i : ℝ) ≤ D i := by
      by_contra! hlt
      have he := Real.log_neg (div_pos hd hp) ((div_lt_one hp).mpr hlt)
      unfold traceRunningLog at hlog
      linarith
    exact Real.log_le_log (div_pos hp np) (div_le_div_of_nonneg_right h1 np.le)
  have endpoint : Tendsto (fun i => traceEndpointWeight (n i) (H i)) L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (32:ℝ))).div_atTop grow) ?_ ?_
    · exact fit.mono fun i hi => traceEndpoint_nonneg hi.2.2.2.1
    filter_upwards [fit] with i hi
    obtain ⟨_,hn,hnH,hH,_⟩ := hi
    have hp : 0 < (H i : ℝ) := by exact_mod_cast (show 0 < H i by omega)
    have h1 : 1 ≤ (n i : ℝ) := by exact_mod_cast hn
    have np : 0 < (n i : ℝ) := by linarith
    have pos := traceEndpoint_nonneg (n := n i) hH
    have mom := traceAddress_first_moment hn hnH hH
    have total := (le_add_of_nonneg_right (Finset.sum_nonneg
      (fun (j : ℕ) _ => mul_nonneg (by positivity : 0 ≤ (j:ℝ)+8) (traceAddressWeight_nonneg hn j)))).trans mom
    rw [le_div_iff₀ (div_pos hp np),← mul_div_assoc,div_le_iff₀ np]
    linarith
  have upper : Tendsto (fun i => 256 / traceRunningLog (D i) (n i)) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop u
  have error : Tendsto (fun i => traceLogMass (D i) (n i) (H i) +
      traceEndpointWeight (n i) (H i) - 1) L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · exact fit.mono fun i hi => (traceLogMass_control hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2).1
    filter_upwards [fit,u.eventually_gt_atTop 0] with i hi hui
    rw [le_div_iff₀ hui,mul_comm]
    exact (traceLogMass_control hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2).2
  have final := (error.sub endpoint).add_const 1
  simp only [sub_zero,zero_add] at final
  exact final.congr fun i => by ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.traceAddress_first_moment

#print axioms Foundations.Substitutions.WilsonTick.traceLogMass_control

#print axioms Foundations.Substitutions.WilsonTick.traceLogMass_tendsto
