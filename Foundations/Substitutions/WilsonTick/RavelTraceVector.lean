import Foundations.Substitutions.WilsonTick.RavelTwoScaleLaw

/-! # A common Hilbert space for the positive-time trace insertions -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace
noncomputable section
variable {ρ : Measure ℝ} {s t : ℝ}

abbrev TraceSpace (ρ : Measure ℝ) := Lp ℂ 2 ρ

def timeFactor (t E : ℝ) : ℂ := Real.exp (-t*E)

theorem timeFactor_add (s t E : ℝ) :
    timeFactor (s+t) E = timeFactor s E * timeFactor t E := by
  rw [timeFactor,timeFactor,timeFactor,← Complex.ofReal_mul,← Real.exp_add]
  ring_nf

theorem timeFactor_bound (hn : ρ (Iio 0) = 0) (ht : 0 ≤ t) :
    ∀ᵐ E ∂ρ, ‖timeFactor t E‖ ≤ 1 := by
  have a : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  filter_upwards [a] with E he
  rw [timeFactor,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) he)

theorem timeFactor_mem (cut : HasEnergyCutoffs ρ) (ht : 0 < t) :
    MemLp (timeFactor t) 2 ρ := by
  apply (memLp_two_iff_integrable_sq_norm
    (by unfold timeFactor; fun_prop : Continuous (timeFactor t)).aestronglyMeasurable).mpr
  refine (energyRead_integrable cut (add_pos ht ht)).congr (Eventually.of_forall fun E => ?_)
  change Real.exp (-(t+t)*E) = ‖timeFactor t E‖^2
  rw [timeFactor,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sq,← Real.exp_add]
  ring_nf

def traceState (cut : HasEnergyCutoffs ρ) (ht : 0 < t) : TraceSpace ρ :=
  (timeFactor_mem cut ht).toLp _

theorem traceState_ae (cut : HasEnergyCutoffs ρ) (ht : 0 < t) :
    ⇑(traceState cut ht) =ᵐ[ρ] timeFactor t := (timeFactor_mem cut ht).coeFn_toLp

theorem traceState_gram (cut : HasEnergyCutoffs ρ) (hs : 0 < s) (ht : 0 < t) :
    ⟪traceState cut hs,traceState cut ht⟫_ℂ = (energyRead ρ (s+t) : ℂ) := by
  rw [L2.inner_def,energyRead,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [traceState_ae cut hs,traceState_ae cut ht] with E a b
  rw [a,b,RCLike.inner_apply]
  change timeFactor t E * star (timeFactor s E) = timeFactor (s+t) E
  rw [timeFactor_add,mul_comm]
  have h : star (timeFactor s E) = timeFactor s E := Complex.conj_ofReal _
  rw [h]

theorem traceState_norm (cut : HasEnergyCutoffs ρ) (ht : 0 < t) :
    ‖traceState cut ht‖^2 = energyRead ρ (t+t) := by
  have h := traceState_gram cut ht ht
  rw [inner_self_eq_norm_sq_to_K] at h
  change (‖traceState cut ht‖ : ℂ)^2 = _ at h
  exact_mod_cast h

theorem traceState_crossing (cut : HasEnergyCutoffs ρ) (ht : 0 < t) :
    ‖traceState cut (half_pos ht) - traceState cut (show 0 < t/2+t from add_pos (half_pos ht) ht)‖^2 =
      localSquare (energyRead ρ) t := by
  rw [norm_sub_sq (𝕜 := ℂ),traceState_norm,traceState_norm,traceState_gram]
  simp only [RCLike.re_to_complex,Complex.ofReal_re,localSquare,cutReturn]
  rw [show t/2+t/2 = t by ring,show t/2+(t/2+t) = 2*t by ring,
    show t/2+t+(t/2+t) = 3*t by ring]
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.traceState_crossing
