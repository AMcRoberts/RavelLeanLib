import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVReadout

/-! # Positive Hilbert realization of the eight-step extraction -/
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

variable {d : ℝ}

def damp (hn : ρ (Iio 0) = 0) (ht : 0 ≤ t) (x : TraceSpace ρ) :=
  (Real.exp (-t) : ℂ) • evolve hn ht x

def cancel (hn : ρ (Iio 0) = 0) (hd : 0 ≤ d) (x : TraceSpace ρ) : ℕ → TraceSpace ρ
  | 0 => x
  | k+1 => cancel hn hd x k - damp hn hd (cancel hn hd x k)

theorem damp_ae (hn : ρ (Iio 0) = 0) (ht : 0 ≤ t) (x : TraceSpace ρ) :
    ⇑(damp hn ht x) =ᵐ[ρ] fun E => (cooled t E : ℂ)*x E := by
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  unfold damp
  filter_upwards [Lp.coeFn_smul (Real.exp (-t) : ℂ) (evolve hn ht x),
    evolve_ae hn ht x,pos] with E a b ep
  rw [a,Pi.smul_apply,b,smul_eq_mul,← mul_assoc,timeFactor,← Complex.ofReal_mul,← Real.exp_add,
    cooled,abs_of_nonneg ep]
  ring_nf

theorem cancel_ae (hn : ρ (Iio 0) = 0) (hd : 0 ≤ d) (x : TraceSpace ρ) (k : ℕ) :
    ⇑(cancel hn hd x k) =ᵐ[ρ] fun E => (((1-cooled d E)^k:ℝ) : ℂ)*x E := by
  induction k with
  | zero => simp [cancel]
  | succ k ih =>
    rw [cancel]
    filter_upwards [Lp.coeFn_sub (cancel hn hd x k) (damp hn hd (cancel hn hd x k)),
      damp_ae hn hd (cancel hn hd x k),ih] with E a b c
    rw [a,Pi.sub_apply,b,c,pow_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring

theorem cancellation_norm (h : Integrable inverseMass ρ) (hn : ρ (Iio 0) = 0)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (k : ℕ) :
    ‖cancel hn hd (damp hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (source h)) k‖^2 =
      difference (sourceRead ρ) d (k*2) t := by
  rw [trace_norm_integral,source_differences h hd _ ht]
  apply integral_congr_ae
  filter_upwards [cancel_ae hn hd (damp hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (source h)) k,
    damp_ae hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (source h),source_ae h] with E a b c
  have e : cooled (t/2) E ^2 = cooled t E := by
    unfold cooled
    rw [sq,← Real.exp_add]
    ring_nf
  rw [a,b,c,norm_mul,norm_mul,mul_pow,mul_pow,kernelFour_norm,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,e,block,pow_mul]
  ring

def response (h : Integrable inverseMass ρ) (hn : ρ (Iio 0) = 0) (sp : 0 < s) : TraceSpace ρ :=
  let d := s^2/8
  ((Real.sqrt (zoomWeight s) / d^4 : ℝ) : ℂ) •
    cancel hn (by unfold d; positivity : 0 ≤ d) (damp hn (half_pos sp).le (source h)) 4

theorem response_norm (h : Integrable inverseMass ρ) (hn : ρ (Iio 0) = 0) (sp : 0 < s) :
    ‖response h hn sp‖^2 = extract ρ s := by
  have hd : 0 ≤ s^2/8 := by positivity
  have wp : 0 ≤ zoomWeight s := by unfold zoomWeight; positivity
  simp only [response,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    div_pow,Real.sq_sqrt wp,cancellation_norm h hn sp.le hd 4]
  rw [← pow_mul,extract]
  ring

theorem positive_extraction (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    ∃ h : Integrable inverseMass ρ, ∃ hn : ρ (Iio 0) = 0,
      ∀ s : ℝ, ∀ sp : 0 < s, s+s^2 ≤ traceRadius →
        ‖response h hn sp‖^2 ≤ zoomWeight s * G s ∧
        zoomWeight s * G s ≤ ‖response h hn sp‖^2 + 1026*s := by
  refine ⟨critical_energy hg hs L R,?_,?_⟩
  · obtain ⟨_,hn,_⟩ := R
    exact hn
  intro s sp fit
  rw [response_norm]
  obtain ⟨a,b⟩ := extraction_bound hg hs L R sp fit
  exact ⟨sub_nonneg.mp a,by linarith only [b]⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.positive_extraction
