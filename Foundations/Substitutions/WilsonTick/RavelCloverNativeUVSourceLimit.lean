import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVResolvent

/-! # Bounded time differences of the Wilson source isolate the trace -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

def cooled (t E : ℝ) := Real.exp (-t*(1+|E|))
def block (d : ℝ) (j : ℕ) (t E : ℝ) :=
  cooled t E * (1-cooled d E)^j * inverseMass E

def difference (f : ℝ → ℝ) (d : ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun t => difference f d k t - difference f d k (t+d)

def sourceRead (ρ : Measure ℝ) (t : ℝ) :=
  ∫ E, cooled t E * inverseMass E ∂ρ

theorem cooled_bounds (ht : 0 ≤ t) (E : ℝ) : cooled t E ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity))⟩

theorem block_integrable (h : Integrable inverseMass ρ) (ht : 0 ≤ t)
    {d : ℝ} (hd : 0 ≤ d) (j : ℕ) : Integrable (block d j t) ρ := by
  have c : Continuous inverseMass := by
    unfold inverseMass
    exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  have u : Continuous (block d j t) := by unfold block cooled; fun_prop
  apply h.mono' u.aestronglyMeasurable
  filter_upwards with E
  obtain ⟨a,b⟩ := cooled_bounds ht E
  obtain ⟨p,q⟩ := cooled_bounds hd E
  have v := sub_nonneg.mpr q
  have nn : 0 ≤ inverseMass E := by unfold inverseMass; positivity
  rw [block,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left nn
    (mul_le_one₀ b (by positivity) (pow_le_one₀ v (by linarith)))

theorem source_differences (h : Integrable inverseMass ρ)
    {d : ℝ} (hd : 0 ≤ d) (j : ℕ) (ht : 0 ≤ t) :
    difference (sourceRead ρ) d j t = ∫ E, block d j t E ∂ρ := by
  induction j generalizing t with
  | zero => simp [difference,block,sourceRead]
  | succ j ih =>
    simp only [difference]
    rw [ih ht,ih (add_nonneg ht hd),← integral_sub
      (block_integrable h ht hd j) (block_integrable h (add_nonneg ht hd) hd j)]
    apply integral_congr_ae
    filter_upwards with E
    have e : cooled (t+d) E = cooled t E * cooled d E := by
      unfold cooled
      rw [← Real.exp_add]
      ring_nf
    rw [block,block,block,e,pow_succ]
    ring

theorem source_correlation (h : Integrable inverseMass ρ) (hn : ρ (Iio 0) = 0)
    (ht : 0 ≤ t) : sourceRead ρ t =
      Real.exp (-t) * (⟪source h,evolve hn ht (source h)⟫_ℂ).re := by
  have i := L2.integrable_inner (𝕜 := ℂ) (source h) (evolve hn ht (source h))
  rw [sourceRead,L2.inner_def,← RCLike.re_to_complex,← integral_re i,← integral_const_mul]
  apply integral_congr_ae
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  filter_upwards [evolve_ae hn ht (source h),source_ae h,pos] with E a b ep
  rw [a,b,← smul_eq_mul (timeFactor t E),inner_smul_right,inner_self_eq_norm_sq_to_K]
  change _ = _ * RCLike.re (timeFactor t E * (Complex.ofReal ‖kernelFour E‖)^2)
  rw [← Complex.ofReal_pow,kernelFour_norm,timeFactor,← Complex.ofReal_mul,
    RCLike.re_to_complex,Complex.ofReal_re,← mul_assoc,← Real.exp_add,
    cooled,abs_of_nonneg ep]
  ring_nf

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.source_correlation
