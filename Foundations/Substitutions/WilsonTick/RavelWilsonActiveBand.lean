import Foundations.Substitutions.WilsonTick.RavelTraceShellGrowth

/-! # Spectral mass forced by a resolved maximum of the trace envelope -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set
noncomputable section

def oddAddress (N : ℕ) (r : ℝ) := 2*oddScale r N + 1

private theorem half_weight {r : ℝ} (hr : 0 < r) (lt : r < 1) :
    zoomWeight r ≤ 256 * zoomWeight (r/2) := by
  have h := Real.log_le_log (inv_pos.mpr hr) (inv_anti₀ (half_pos hr) (half_le_self hr.le))
  have l := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr,lt⟩)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le h 2) (pow_nonneg hr.le 8)).trans_eq
  unfold zoomWeight
  ring

theorem twice_weight {r : ℝ} (hr : 0 < r) (lt : 4*r ≤ 1) :
    64 * zoomWeight r ≤ zoomWeight (2*r) := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < 4) ((le_div_iff₀ hr).mpr lt)
  rw [one_div,Real.log_inv,show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  norm_num at h
  have b : Real.log r⁻¹ ≤ 2 * Real.log (2*r)⁻¹ := by
    rw [Real.log_inv r,Real.log_inv,Real.log_mul (by norm_num) hr.ne']
    linarith
  have e := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr,by linarith⟩)
  have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le b 2) (pow_nonneg hr.le 8)
  unfold zoomWeight
  linarith

theorem address_fit {N : ℕ} {r : ℝ} (hr : 0 < r) (lt : r ≤ traceRadius) :
    oddAddress N r ≤ N+2 := by
  have h := (oddScale_bounds hr.le N).2
  have e : r < 1 := lt.trans_lt radius_lt
  have f : ((oddAddress N r : ℕ) : ℝ) < ((N+2+1:ℕ):ℝ) := by
    unfold oddAddress
    apply h.trans_lt
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast f)

theorem address_gaps {N : ℕ} {r : ℝ} (hr : 0 < r) (h : 2 ≤ oddScale r N) :
    let a := ((N:ℝ)+2)⁻¹
    let s := oddAddress N (r/2)
    let t := oddAddress N r
    let u := oddAddress N (2*r)
    3 ≤ s ∧ s < t ∧ t ≤ u ∧ r/4 ≤ ((t:ℝ)-s)*a ∧ ((u:ℝ)-t)*a ≤ 2*r := by
  let D := (N:ℝ)+2
  have hd : 0 < D := by unfold D; positivity
  let j := oddScale r N
  let k := oddScale (r/2) N
  have j0 : (j:ℝ) ≤ r*D/2 := Nat.floor_le (by positivity)
  have j1 : r*D/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have k0 : (k:ℝ) ≤ r/2*D/2 := Nat.floor_le (by positivity)
  have h2 : (2:ℝ) ≤ j := by exact_mod_cast h
  have jk : 2*k ≤ j := by
    change 2*k ≤ ⌊r*D/2⌋₊
    exact Nat.le_floor (by push_cast; linarith)
  have hk : 1 ≤ k := Nat.le_floor (by change ((1:ℕ):ℝ) ≤ r/2*D/2; norm_num; linarith)
  have jle : j ≤ oddScale (2*r) N :=
    Nat.floor_le_floor (by change r*D/2 ≤ 2*r*D/2; nlinarith)
  have hj : 2 ≤ j := h
  dsimp only
  refine ⟨show 3 ≤ 2*k+1 by omega,show 2*k+1 < 2*j+1 by omega,
    show 2*j+1 ≤ 2*oddScale (2*r) N+1 by omega,?_,?_⟩
  · change r/4 ≤ (((2*j+1:ℕ):ℝ)-((2*k+1:ℕ):ℝ))*D⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ hd]
    have h' : (2:ℝ)*k ≤ j := by exact_mod_cast jk
    push_cast
    linarith
  · rw [← div_eq_mul_inv,div_le_iff₀ hd]
    have d : 4 ≤ r*((N:ℝ)+2) := by change 4 ≤ r*D; linarith
    unfold oddAddress
    linarith [(oddScale_bounds (by positivity : 0 ≤ 2*r) N).2,(oddScale_bounds hr.le N).1]

def bandRead {d : ℕ} (E w : Fin d → ℝ) (L N : ℕ) (r : ℝ) :=
  ∑ i, if (2*r)⁻¹ < E i ∧ E i ≤ 4*Real.log 2048/r then
    w i * periodMode L ((N:ℝ)+2)⁻¹ (E i) (oddAddress N r) else 0

theorem resolved_peak {L N d : ℕ} {r : ℝ} (hr : 0 < r) (small : 2*r ≤ traceRadius)
    (early : 4*r ≤ 1) (hj : 2 ≤ oddScale r N) (len : 2*(N+2) ≤ L)
    (E w : Fin d → ℝ) (he : ∀ i, 0 ≤ E i) (hw : ∀ i, 0 ≤ w i)
    (C : ℕ → ℝ)
    (eq : ∀ n, 3 ≤ n → n+3 ≤ L → C n = ∑ i, w i * periodMode L ((N:ℝ)+2)⁻¹ (E i) n)
    (px : 0 < C (oddAddress N (r/2)))
    (peak : 1/2 < zoomWeight r * C (oddAddress N r))
    (left : zoomWeight (r/2) * C (oddAddress N (r/2)) ≤ 1)
    (right : zoomWeight (2*r) * C (oddAddress N (2*r)) ≤ 1) :
    1/8 ≤ zoomWeight r * bandRead E w L N r := by
  let a := ((N:ℝ)+2)⁻¹
  let s := oddAddress N (r/2)
  let t := oddAddress N r
  let u := oddAddress N (2*r)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨ls,st,tu,g₁,g₂⟩ := address_gaps hr hj
  have fit : 2*u ≤ L := (Nat.mul_le_mul_left _ (address_fit (N := N) (by positivity) small)).trans len
  change 3 ≤ s at ls
  change s < t at st
  change t ≤ u at tu
  change r/4 ≤ ((t:ℝ)-s)*a at g₁
  change ((u:ℝ)-t)*a ≤ 2*r at g₂
  change 1/2 < zoomWeight r * C t at peak
  change 0 < C s at px
  change zoomWeight (r/2) * C s ≤ 1 at left
  change zoomWeight (2*r) * C u ≤ 1 at right
  have wr := zoomWeight_pos hr (by linarith)
  have py : 0 < C t := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1/2).trans peak) wr.le
  let R := windowEnergy a s t (C s) (C t)
  have top : R ≤ 4*Real.log 2048/r := by
    have b := mul_le_mul_of_nonneg_right (half_weight hr (by linarith)) px.le
    have ratio : 4*C s/C t ≤ 2048 := by
      rw [div_le_iff₀ py]
      apply le_of_mul_le_mul_left _ wr
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < 4*C s/C t) ratio
    have pos : 0 < ((t:ℝ)-s)*a := (by positivity : 0 < r/4).trans_le g₁
    unfold R windowEnergy
    rw [div_le_iff₀ pos]
    apply hlog.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left g₁
      (by have := Real.log_pos (by norm_num : (1:ℝ) < 2048); positivity :
        0 ≤ 4*Real.log 2048/r))
    field_simp
    exact le_rfl
  let M := fun i => periodMode L a (E i)
  have nn (i n) : 0 ≤ w i * M i n :=
    mul_nonneg (hw i) (by unfold M periodMode; positivity)
  have nonneg : 0 ≤ C u := (Finset.sum_nonneg (fun i _ => nn i u)).trans_eq
    (eq u (by omega) (by omega)).symm
  have weak (i) (lo : E i ≤ (2*r)⁻¹) : M i t ≤ 3*M i u := by
    have e := low_mode (L := L) ap (he i) tu lo
    have arg : -(((u:ℝ)-t)*a)*(2*r)⁻¹ ≥ -1 := by
      rw [ge_iff_le,neg_mul,← div_eq_mul_inv,neg_le_neg_iff]
      exact (div_le_one (by positivity)).mpr g₂
    have low : 1 ≤ 3 * Real.exp (-(((u:ℝ)-t)*a)*(2*r)⁻¹) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr arg) (by norm_num : (0:ℝ) ≤ 3))
      rw [Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
      exact Real.exp_one_lt_three.le
    have mp : 0 ≤ M i t := by unfold M periodMode; positivity
    exact (le_mul_of_one_le_left mp low).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e (by norm_num))
  have keep := (window_retention ap E w he hw C eq ls st (by omega) px py).1
  have reduce : C t/2 ≤ bandRead E w L N r + 3*C u := by
    apply keep.trans
    rw [eq u (by omega) (by omega),bandRead,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change (if E i ≤ R then w i * M i t else 0) ≤
      (if (2*r)⁻¹ < E i ∧ E i ≤ 4*Real.log 2048/r then w i*M i t else 0) + 3*(w i*M i u)
    have np := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (nn i u)
    by_cases h : E i ≤ R
    · rw [if_pos h]
      by_cases lo : (2*r)⁻¹ < E i
      · rw [if_pos ⟨lo,h.trans top⟩]
        exact le_add_of_nonneg_right np
      rw [if_neg (fun k => lo k.1),zero_add,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (weak i (not_lt.mp lo)) (hw i)
    · rw [if_neg h]
      split_ifs
      · exact add_nonneg (nn i t) np
      · exact add_nonneg le_rfl np
  linarith [mul_le_mul_of_nonneg_left reduce wr.le,
    mul_le_mul_of_nonneg_right (twice_weight hr early) nonneg]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.resolved_peak
