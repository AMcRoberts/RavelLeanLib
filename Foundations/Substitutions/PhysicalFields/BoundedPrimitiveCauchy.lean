import Mathlib

/-! Cauchy curvature estimates from a bounded spatial primitive.
The original boundary curvature must be connected by integration by parts;
this file does not assert that an unbounded entire multiplier preserves
this bound. -/
namespace BoundedPrimitiveCauchy
noncomputable section
open MeasureTheory
open scoped Topology

def unitPoisson (x : ℝ) : ℝ := (1+x^2)⁻¹

def poisson (a y x : ℝ) : ℝ := ((x-a)^2+y^2)⁻¹

theorem poisson_normalize (a y x : ℝ) (hy : y ≠ 0) :
    poisson a y x = (y^2)⁻¹ * unitPoisson ((x-a)/y) := by
  unfold poisson unitPoisson
  field_simp
  <;> ring

theorem poisson_integrable (a y : ℝ) (hy : y ≠ 0) : Integrable (poisson a y) := by
  have hbase : Integrable unitPoisson := integrable_inv_one_add_sq
  have hscaled : Integrable (fun x : ℝ => unitPoisson (x/y)) := by
    simpa only [div_eq_mul_inv,mul_comm] using
      hbase.comp_mul_left' (inv_ne_zero hy)
  have hshifted : Integrable (fun x : ℝ => unitPoisson ((x-a)/y)) := by
    simpa only [sub_eq_add_neg] using hscaled.comp_add_right (-a)
  change Integrable (fun x => poisson a y x)
  simp_rw [poisson_normalize a y _ hy]
  exact hshifted.const_mul ((y^2)⁻¹)

theorem poisson_integral (a y : ℝ) (hy : 0 < y) :
    (∫ x, poisson a y x) = Real.pi / y := by
  have hshift : (∫ x : ℝ, unitPoisson ((x-a)/y)) = ∫ x : ℝ, unitPoisson (x/y) := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (fun x : ℝ => unitPoisson (x/y)) (-a)
  simp_rw [poisson_normalize a y _ hy.ne']
  rw [integral_const_mul,hshift,Measure.integral_comp_div]
  have hunit : (∫ x : ℝ, unitPoisson x) = Real.pi := integral_univ_inv_one_add_sq
  rw [hunit,abs_of_pos hy]
  simp only [smul_eq_mul]
  field_simp
  <;> ring

def zPoint (a y : ℝ) : ℂ := (a:ℂ)+(y:ℂ)*Complex.I

theorem norm_squared (a y x : ℝ) :
    ‖zPoint a y-(x:ℂ)‖^2 = (x-a)^2+y^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [zPoint,pow_two]
  <;> ring

theorem height_le_norm (a y x : ℝ) (hy : 0 < y) : y ≤ ‖zPoint a y-(x:ℂ)‖ := by
  have hs := norm_squared a y x
  nlinarith [sq_nonneg (x-a),norm_nonneg (zPoint a y-(x:ℂ))]

theorem point_ne_zero (a y x : ℝ) (hy : 0 < y) : zPoint a y-(x:ℂ) ≠ 0 := by
  intro h
  have := height_le_norm a y x hy
  rw [h,norm_zero] at this
  linarith

def integrand (H : ℝ → ℂ) (a y x : ℝ) : ℂ :=
  2 * H x / (zPoint a y-(x:ℂ))^3

theorem integrand_bound (H : ℝ → ℂ) (a y B x : ℝ) (hy : 0 < y)
    (hB : 0 ≤ B) (hH : ‖H x‖ ≤ B) :
    ‖integrand H a y x‖ ≤ (2*B/y) * poisson a y x := by
  have hn := height_le_norm a y x hy
  have hp : 0 < ‖zPoint a y-(x:ℂ)‖ := lt_of_lt_of_le hy hn
  have hs := norm_squared a y x
  rw [integrand,norm_div,norm_mul,norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (2*B)/‖zPoint a y-(x:ℂ)‖^3 := by
      apply div_le_div_of_nonneg_right
      · linarith
      · positivity
    _ ≤ (2*B)/(y*‖zPoint a y-(x:ℂ)‖^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    _ = _ := by
      rw [hs]
      unfold poisson
      field_simp
      <;> ring

theorem integrand_integrable (H : ℝ → ℂ) (hH : AEStronglyMeasurable H)
    (a y B : ℝ) (hy : 0 < y) (hB : 0 ≤ B) (hbound : ∀ x, ‖H x‖ ≤ B) :
    Integrable (integrand H a y) := by
  have hk : Continuous (fun x : ℝ => ((zPoint a y-(x:ℂ))^3)⁻¹) :=
    ((continuous_const.sub Complex.continuous_ofReal).pow 3).inv₀
      (fun x => pow_ne_zero 3 (point_ne_zero a y x hy))
  have hmeas : AEStronglyMeasurable (integrand H a y) := by
    change AEStronglyMeasurable (fun x => integrand H a y x)
    simp only [integrand,div_eq_mul_inv]
    have hc : AEStronglyMeasurable (fun _ : ℝ => (2 : ℂ)) := aestronglyMeasurable_const
    have hm := (hc.mul hH).mul hk.aestronglyMeasurable
    convert hm using 1
    funext x
    rfl
  exact ((poisson_integrable a y hy.ne').const_mul (2*B/y)).mono' hmeas
    (ae_of_all _ fun x => integrand_bound H a y B x hy hB (hbound x))

def primitiveIntegral (H : ℝ → ℂ) (a y : ℝ) : ℂ := ∫ x, integrand H a y x

theorem primitiveIntegral_bound (H : ℝ → ℂ) (hH : AEStronglyMeasurable H)
    (a y B : ℝ) (hy : 0 < y) (hB : 0 ≤ B) (hbound : ∀ x, ‖H x‖ ≤ B) :
    ‖primitiveIntegral H a y‖ ≤ 2*Real.pi*B/y^2 := by
  have hi := integrand_integrable H hH a y B hy hB hbound
  calc
    _ ≤ ∫ x, ‖integrand H a y x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2*B/y)*poisson a y x := by
      apply integral_mono hi.norm ((poisson_integrable a y hy.ne').const_mul _)
      intro x
      exact integrand_bound H a y B x hy hB (hbound x)
    _ = _ := by
      rw [integral_const_mul,poisson_integral a y hy]
      field_simp
      <;> ring

def cauchy2 (a y x : ℝ) : ℂ := ((zPoint a y-(x:ℂ))^2)⁻¹

theorem cauchy2_hasDeriv (a y x : ℝ) (hy : 0 < y) :
    HasDerivAt (cauchy2 a y) (2/(zPoint a y-(x:ℂ))^3) x := by
  have hd : HasDerivAt (fun t : ℝ => zPoint a y-(t:ℂ)) (-1) x := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,zero_sub] using
      (hasDerivAt_const x (zPoint a y)).fun_sub Complex.ofRealCLM.hasDerivAt
  let u : ℂ := zPoint a y-(x:ℂ)
  have hu : u ≠ 0 := point_ne_zero a y x hy
  have hcoeff : -((2:ℂ)*u^(2-1)*(-1))/(u^2)^2 = 2/u^3 := by
    field_simp [hu]
    <;> ring
  unfold cauchy2
  convert! (hd.fun_pow 2).fun_inv (pow_ne_zero 2 (point_ne_zero a y x hy)) using 1
  exact hcoeff.symm

theorem kernel3_continuous (a y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => (2 : ℂ)/(zPoint a y-(x:ℂ))^3) :=
  continuous_const.div ((continuous_const.sub Complex.continuous_ofReal).pow 3)
    (fun x => pow_ne_zero 3 (point_ne_zero a y x hy))

theorem cell_integral_exact (h : ℂ) (a y u v : ℝ) (hy : 0 < y) :
    (∫ x in u..v, integrand (fun _ => h) a y x) =
      h*(cauchy2 a y v-cauchy2 a y u) := by
  calc
    _ = ∫ x in u..v, h*((2 : ℂ)/(zPoint a y-(x:ℂ))^3) := by
      congr 1
      funext x
      unfold integrand
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => cauchy2_hasDeriv a y x hy) ((kernel3_continuous a y hy).intervalIntegrable _ _)

def finiteCurvature (h : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ) (a y : ℝ) : ℂ :=
  ∑ i ∈ Finset.range n, (h i-h (i+1))*cauchy2 a y (x (i+1))

def finiteIntegral (h : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ) (a y : ℝ) : ℂ :=
  ∑ i ∈ Finset.range n, ∫ t in x i..x (i+1), integrand (fun _ => h i) a y t

/-- Exact finite signed ATOM curvature, with both endpoint terms present.
The charges are the actual jumps of the primitive. -/
theorem finite_curvature_exact (h : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ)
    (a y : ℝ) (hy : 0 < y) :
    finiteCurvature h x n a y = finiteIntegral h x n a y -
      h n*cauchy2 a y (x n) + h 0*cauchy2 a y (x 0) := by
  have hterm (i : ℕ) : h i*(cauchy2 a y (x (i+1))-cauchy2 a y (x i)) =
      (h (i+1)*cauchy2 a y (x (i+1))-h i*cauchy2 a y (x i)) +
        (h i-h (i+1))*cauchy2 a y (x (i+1)) := by ring
  have he : finiteIntegral h x n a y = h n*cauchy2 a y (x n)-h 0*cauchy2 a y (x 0)+
      finiteCurvature h x n a y := by
    unfold finiteIntegral
    simp_rw [cell_integral_exact _ a y _ _ hy,hterm]
    rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => h i*cauchy2 a y (x i))]
    rfl
  rw [he]
  ring

theorem endpoint_bound (h : ℂ) (a y B x : ℝ) (hy : 0 < y) (hB : 0 ≤ B)
    (hh : ‖h‖ ≤ B) : ‖h*cauchy2 a y x‖ ≤ B/y^2 := by
  have hn := height_le_norm a y x hy
  have hp : 0 < ‖zPoint a y-(x:ℂ)‖ := hy.trans_le hn
  rw [cauchy2,norm_mul,norm_inv,norm_pow,← div_eq_mul_inv]
  calc
    _ ≤ B/‖zPoint a y-(x:ℂ)‖^2 := div_le_div_of_nonneg_right hh (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hB (by positivity) (by nlinarith)

theorem finiteIntegral_bound (h : ℕ → ℂ) (x : ℕ → ℝ) (hx : Monotone x) (n : ℕ)
    (a y B : ℝ) (hy : 0 < y) (hB : 0 ≤ B) (hh : ∀ i ≤ n, ‖h i‖ ≤ B) :
    ‖finiteIntegral h x n a y‖ ≤ 2*Real.pi*B/y^2 := by
  have hmajor : Integrable (fun t => (2*B/y)*poisson a y t) :=
    (poisson_integrable a y hy.ne').const_mul _
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖∫ t in x i..x (i+1), integrand (fun _ => h i) a y t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, ∫ t in x i..x (i+1), (2*B/y)*poisson a y t := by
      apply Finset.sum_le_sum
      intro i hi
      apply intervalIntegral.norm_integral_le_of_norm_le (hx (Nat.le_succ i))
      · exact ae_of_all _ fun t _ => integrand_bound (fun _ => h i) a y B t hy hB
          (hh i (Finset.mem_range.mp hi).le)
      · exact hmajor.intervalIntegrable
    _ = ∫ t in x 0..x n, (2*B/y)*poisson a y t :=
      intervalIntegral.sum_integral_adjacent_intervals (fun i hi => hmajor.intervalIntegrable)
    _ ≤ ∫ t : ℝ, (2*B/y)*poisson a y t := by
      rw [intervalIntegral.integral_of_le (hx (Nat.zero_le n))]
      exact setIntegral_le_integral hmajor (ae_of_all _ fun t => by unfold poisson; positivity)
    _ = _ := by
      rw [integral_const_mul,poisson_integral a y hy]
      field_simp
      <;> ring

/-- A uniform large-height bound for finite signed boundary sums, not only
for a surrogate integral. All jumps and both endpoint terms are retained. -/
theorem finiteCurvature_bound (h : ℕ → ℂ) (x : ℕ → ℝ) (hx : Monotone x) (n : ℕ)
    (a y B : ℝ) (hy : 0 < y) (hB : 0 ≤ B) (hh : ∀ i ≤ n, ‖h i‖ ≤ B) :
    ‖finiteCurvature h x n a y‖ ≤ (2*Real.pi+2)*B/y^2 := by
  rw [finite_curvature_exact h x n a y hy]
  have hi := finiteIntegral_bound h x hx n a y B hy hB hh
  have hn := endpoint_bound (h n) a y B (x n) hy hB (hh n le_rfl)
  have hz := endpoint_bound (h 0) a y B (x 0) hy hB (hh 0 (Nat.zero_le n))
  have ht := (norm_add_le
    (finiteIntegral h x n a y-h n*cauchy2 a y (x n)) (h 0*cauchy2 a y (x 0))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
  calc
    _ ≤ ‖finiteIntegral h x n a y‖ + ‖h n*cauchy2 a y (x n)‖ + ‖h 0*cauchy2 a y (x 0)‖ := ht
    _ ≤ 2*Real.pi*B/y^2 + B/y^2 + B/y^2 := add_le_add (add_le_add hi hn) hz
    _ = _ := by ring

/-- Arbitrary moving finite patches may exhaust BOTH tails. A convergent
actual atomic exhaustion inherits the SAME bound, without assuming the
completed field has such a limit or inherits its regularity. -/
theorem moving_patch_limit_bound
    (h : ℕ → ℕ → ℂ) (x : ℕ → ℕ → ℝ) (size : ℕ → ℕ)
    (hx : ∀ m, Monotone (x m)) (a y B : ℝ) (hy : 0 < y) (hB : 0 ≤ B)
    (hh : ∀ m i, i ≤ size m → ‖h m i‖ ≤ B) (D : ℂ)
    (hlimit : Filter.Tendsto (fun m => finiteCurvature (h m) (x m) (size m) a y)
      Filter.atTop (𝓝 D)) : ‖D‖ ≤ (2*Real.pi+2)*B/y^2 := by
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlimit)
    (Filter.Eventually.of_forall fun m => finiteCurvature_bound (h m) (x m) (hx m)
      (size m) a y B hy hB (hh m))

theorem moving_patch_energy_bound
    (h : ℕ → ℕ → ℂ) (x : ℕ → ℕ → ℝ) (size : ℕ → ℕ)
    (hx : ∀ m, Monotone (x m)) (a y B : ℝ) (hy : 0 < y) (hB : 0 ≤ B)
    (hh : ∀ m i, i ≤ size m → ‖h m i‖ ≤ B) (D : ℂ)
    (hlimit : Filter.Tendsto (fun m => finiteCurvature (h m) (x m) (size m) a y)
      Filter.atTop (𝓝 D)) : ‖D‖^2 ≤ ((2*Real.pi+2)*B)^2/y^4 := by
  have hb := moving_patch_limit_bound h x size hx a y B hy hB hh D hlimit
  calc
    _ ≤ (((2*Real.pi+2)*B)/y^2)^2 :=
      (sq_le_sq₀ (norm_nonneg D) (by positivity)).mpr hb
    _ = _ := by rw [div_pow]; congr 1; ring

#print axioms poisson_integrable
#print axioms poisson_integral
#print axioms integrand_integrable
#print axioms primitiveIntegral_bound
#print axioms finite_curvature_exact
#print axioms finiteIntegral_bound
#print axioms finiteCurvature_bound
#print axioms moving_patch_limit_bound
#print axioms moving_patch_energy_bound
end
end BoundedPrimitiveCauchy
