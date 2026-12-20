import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSignedBudget

/-! # Summing the nonlinear remainder without a trace coefficient

The physical envelope bounds the growth of the tilted first moment.
Monotonicity transfers the entire nonlinear correction to the difference
of a bounded potential. The resulting estimate is uniform in the last
radius and tends to zero when the initial radius tends to zero.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {s t : ℝ} {ρ : Measure ℝ}

def anchor (ρ : Measure ℝ) :=
  64 + 2*|Real.log (energyRead ρ traceRadius)|

theorem anchor_pos (ρ : Measure ℝ) : 0 < anchor ρ := by unfold anchor; positivity

theorem mean_nonnegative (hn : ρ (Iio 0) = 0) (s : ℝ) : 0 ≤ mean ρ s := by
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  apply div_nonneg _ (integral_nonneg fun _ => (Real.exp_pos _).le)
  exact integral_nonneg_of_ae (pos.mono fun E ep => mul_nonneg ep (Real.exp_pos _).le)

theorem log_bound (cap : TraceControlled ρ) (pos : 0 < energyRead ρ t)
    (tp : 0 < t) (fit : t ≤ traceRadius) :
    Real.log (energyRead ρ t) ≤ 8*Real.log t⁻¹ := by
  have b : 1 ≤ Real.log t⁻¹ := by
    have a := Real.log_le_log (inv_pos.mpr radius_pos) (inv_anti₀ tp fit)
    rw [Real.log_inv,traceRadius,Real.log_exp,neg_neg] at a
    exact a
  have c : t^8 * energyRead ρ t ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (pow_nonneg tp.le 8) (one_le_pow₀ b)) pos.le).trans (cap t tp fit)
  have e := Real.log_nonpos (mul_pos (pow_pos tp 8) pos).le c
  rw [Real.log_mul (pow_pos tp 8).ne' pos.ne',Real.log_pow] at e
  rw [Real.log_inv]
  push_cast at e
  linarith only [e]

theorem log_small (sp : 0 < s) :
    Real.sqrt s * Real.log (s/2)⁻¹ ≤ 4 := by
  let z := Real.sqrt s
  have zp : 0 < z := Real.sqrt_pos.mpr sp
  have zz : z^2 = s := Real.sq_sqrt sp.le
  have ht : (s/2)⁻¹ ≤ (2/z)^2 := by
    rw [div_pow,zz]
    field_simp
    norm_num
  have a := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at a
  push_cast at a
  have b := Real.log_le_sub_one_of_pos (show 0 < 2/z by positivity)
  have d := mul_le_mul_of_nonneg_left (a.trans
    (mul_le_mul_of_nonneg_left b (by norm_num))) zp.le
  have e : z*(2/z) = 2 := mul_div_cancel₀ _ zp.ne'
  change z * _ ≤ _
  linarith only [d,e,zp]

theorem moment_control (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0) (sp : 0 < s)
    (fit : s ≤ traceRadius) :
    s^2 * mean ρ s ≤ anchor ρ * Real.sqrt s := by
  obtain ⟨cut,hn,_,_,eq,cap,_⟩ := R
  have q := tangent cut hn nz sp (half_pos sp)
  have a := log_bound cap (read_pos cut nz (half_pos sp)) (half_pos sp)
    ((half_lt_self sp).le.trans fit)
  have low := (limit_order L hs sp fit).2
  rw [eq _ radius_pos,eq _ sp] at low
  have b := Real.log_le_log (read_pos cut nz radius_pos) low
  let M := |Real.log (energyRead ρ traceRadius)|
  have h : s*mean ρ s ≤ 16 * Real.log (s/2)⁻¹ + 2*M := by
    unfold M
    linarith only [q,a,b,neg_le_abs (Real.log (energyRead ρ traceRadius))]
  have sm := fit.trans radius_lt.le
  have z := Real.sqrt_nonneg s
  have z1 : Real.sqrt s ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using sm⟩)
  have mn : 0 ≤ M := abs_nonneg _
  have u : Real.sqrt s * (s*mean ρ s) ≤ anchor ρ := by
    change _ ≤ 64 + 2*M
    linarith only [mul_le_mul_of_nonneg_left h z,log_small sp,
      mul_le_mul_of_nonneg_right z1 mn]
  have e := mul_le_mul_of_nonneg_right u z
  rw [mul_comm (Real.sqrt s * _),← mul_assoc,← sq,Real.sq_sqrt sp.le] at e
  simpa only [sq,mul_assoc] using e

def potential (ρ : Measure ℝ) (i : ℕ) :=
  radius i ^ 2 * mean ρ (radius i) - 12*anchor ρ * Real.sqrt (radius i)

theorem step_algebra {x y C : ℝ} (cp : 0 < C)
    (sp : 0 < s) (tp : 0 < t) (sm : s ≤ 1)
    (e : s-t = s*t) (xy : x ≤ y) (yp : 0 ≤ y)
    (price : t^2*y ≤ C*Real.sqrt t) :
    (s-t)*(y-x) ≤
      (t^2*y-12*C*Real.sqrt t) - (s^2*x-12*C*Real.sqrt s) := by
  have ts : t ≤ s := by linarith only [e,mul_pos sp tp]
  have ratio : s ≤ 2*t := by nlinarith only [e,mul_le_mul_of_nonneg_right sm tp.le]
  have st : s-t ≤ s^2 := by nlinarith only [e,mul_le_mul_of_nonneg_left ts sp.le]
  have q : s^2-t^2 ≤ 3*s*t^2 := by
    rw [sq_sub_sq, e]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [ratio] : s+t ≤ 3*t)
      (mul_pos sp tp).le]
  have r : s*Real.sqrt t ≤ 4*(Real.sqrt s - Real.sqrt t) := by
    have b : Real.sqrt s ≤ 2*Real.sqrt t := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt tp.le]
      exact ⟨by positivity,by linarith only [ratio,tp]⟩
    have a := Real.sqrt_le_sqrt ts
    have v := mul_le_mul_of_nonneg_right
      (by linarith only [b,Real.sqrt_nonneg t] : Real.sqrt s+Real.sqrt t ≤ 4*Real.sqrt t)
      (sub_nonneg.mpr a)
    rw [← sq_sub_sq,Real.sq_sqrt sp.le,Real.sq_sqrt tp.le,e] at v
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr tp)
    rw [mul_assoc,← sq,Real.sq_sqrt tp.le]
    linarith only [v]
  linarith only [mul_le_mul_of_nonneg_right st (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_right q yp,mul_le_mul_of_nonneg_left price sp.le,
    mul_le_mul_of_nonneg_left r cp.le]

theorem payment (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0) {i : ℕ} (fit : radius i ≤ traceRadius) :
    0 ≤ reserve ρ i ∧ reserve ρ i ≤ potential ρ (i+1) - potential ρ i := by
  have H := R
  obtain ⟨cut,hn,_⟩ := H
  obtain ⟨p,b⟩ := reserve_bounds cut hn nz fit
  have r := radius_anti (Nat.le_succ i)
  have e : radius i - radius (i+1) = radius i * radius (i+1) := by
    unfold radius
    push_cast
    field_simp
    ring
  exact ⟨p,b.trans (step_algebra (anchor_pos ρ) (radius_positive i) (radius_positive _)
    (fit.trans radius_lt.le) e (mean_order cut hn nz (radius_positive _) r)
    (mean_nonnegative hn _) (moment_control hs L R nz (radius_positive _) (r.trans fit)))⟩

theorem reserve_tail (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0) {i : ℕ} (fit : radius i ≤ traceRadius) :
    Summable (fun j => reserve ρ (i+j)) ∧
    (∑' j, reserve ρ (i+j)) ≤ 12*anchor ρ*Real.sqrt (radius i) := by
  have a (k) := payment hs L R nz ((radius_anti (Nat.le_add_right i k)).trans fit)
  have b (k) : (∑ j ∈ Finset.range k, reserve ρ (i+j)) ≤
      potential ρ (i+k) - potential ρ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc]
      linarith only [(a k).2,ih]
  have d (k) : (∑ j ∈ Finset.range k, reserve ρ (i+j)) ≤ 12*anchor ρ*Real.sqrt (radius i) := by
    have h := moment_control hs L R nz (radius_positive _) ((radius_anti (Nat.le_add_right i k)).trans fit)
    obtain ⟨_,hn,_⟩ := R
    have u := b k
    unfold potential at u
    linarith only [u,h,mul_nonneg (anchor_pos ρ).le (Real.sqrt_nonneg (radius (i+k))),
      mul_nonneg (sq_nonneg (radius i)) (mean_nonnegative hn (radius i))]
  have h := summable_of_sum_range_le (fun k => (a k).1) d
  exact ⟨h,le_of_tendsto h.hasSum.tendsto_sum_nat (Eventually.of_forall d)⟩

/-- The signed moment is the integral of the surplus above the
break-even energy, after matching the common tilted density. -/
def breakEven (i : ℕ) := clockPrice i / (radius i-radius (i+1))

theorem signed_integral (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) (nz : ρ ≠ 0)
    (i : ℕ) :
    signed ρ i = (radius i-radius (i+1)) / energyRead ρ (radius i) *
      ∫ E, (E-breakEven i)*Real.exp (-radius i*E) ∂ρ := by
  have rp := radius_positive i
  have pos := read_pos cut nz rp
  have le : 0 < radius i - radius (i+1) := by
    apply sub_pos.mpr
    unfold radius
    apply inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
    push_cast
    linarith
  simp_rw [sub_mul]
  rw [integral_sub (first_integrable cut hn rp) ((energyRead_integrable cut rp).const_mul _),
    integral_const_mul]
  change signed ρ i = _ * (first ρ (radius i) - breakEven i * energyRead ρ (radius i))
  unfold signed mean breakEven
  field_simp

theorem exact_evolution (ρ : Measure ℝ) (i k : ℕ) :
    Real.log (tilt ρ (i+k)) = Real.log (tilt ρ i) + signedTotal ρ i k +
        ∑ j ∈ Finset.range k, reserve ρ (i+j) := by
  induction k with
  | zero => simp [signedTotal]
  | succ k ih =>
    unfold signedTotal at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← Nat.add_assoc,reserve]
    linarith only [ih]

theorem coefficient_formula (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {i : ℕ} (fit : radius i ≤ traceRadius) {B : ℝ}
    (h : Tendsto (signedTotal ρ i) atTop (𝓝 B)) :
    let A := tilt ρ i * Real.exp (B + ∑' j, reserve ρ (i+j))
    UVRead G A ∧ 0 < A ∧ tilt ρ i * Real.exp B ≤ A ∧
    A ≤ tilt ρ i * Real.exp (B + 12*anchor ρ*Real.sqrt (radius i)) := by
  have nz : ρ ≠ 0 := by
    rintro rfl
    exact not_tendsto_atBot_of_tendsto_nhds h (zero_cannot_balance i)
  obtain ⟨summ,upper⟩ := reserve_tail hs L R nz fit
  obtain ⟨cut,hn,_,_,eq,_⟩ := R
  have pos := tilt_pos cut nz fit
  have lower : 0 ≤ ∑' j, reserve ρ (i+j) := tsum_nonneg (fun j =>
    (reserve_bounds cut hn nz ((radius_anti (Nat.le_add_right i j)).trans fit)).1)
  refine ⟨(all_times hg hs L).mpr ?_,mul_pos pos (Real.exp_pos _),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right lower)) pos.le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl upper)) pos.le⟩
  apply (tendsto_add_atTop_iff_nat i).mp
  have v := (h.const_add (Real.log (tilt ρ i))).add summ.hasSum.tendsto_sum_nat
  have w := (Real.continuous_exp.tendsto _).comp v
  rw [add_assoc,Real.exp_add,Real.exp_log pos] at w
  refine w.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← exact_evolution ρ i k,Real.exp_log
    (tilt_pos cut nz ((radius_anti (Nat.le_add_right i k)).trans fit)),Nat.add_comm i k,
    tilt,eq _ (radius_positive _)]

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.reserve_tail
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.coefficient_formula
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.signed_integral

