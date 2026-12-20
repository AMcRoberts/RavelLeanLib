import Foundations.Substitutions.WilsonTick.RavelCloverNativePCTransfer

/-! # Real time on the translated trace sector

The energy multiplier acts on the spectral coordinates obtained from the
Wilson history. Positive imaginary displacement gives the existing
Euclidean semigroup. The real boundary is taken on Schwartz tests.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace RealTime

def phase (t E : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I*(E:ℂ))

theorem phase_one (t E : ℝ) : ‖phase t E‖ = 1 := by
  rw [phase,Complex.norm_exp,Complex.re_mul_ofReal]
  simp

theorem mem (t : ℝ) (x : TraceSpace ρ) :
    MemLp (fun E => phase t E*x E) 2 ρ := by
  have a : Continuous (phase t) := by unfold phase; fun_prop
  apply (Lp.memLp x).of_le (a.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
  filter_upwards with E
  rw [Pi.mul_apply,norm_mul,phase_one,one_mul]

def act (t : ℝ) (x : TraceSpace ρ) : TraceSpace ρ := (mem t x).toLp _

theorem act_ae (t : ℝ) (x : TraceSpace ρ) :
    ⇑(act t x) =ᵐ[ρ] fun E => phase t E*x E := (mem t x).coeFn_toLp

theorem identity (x : TraceSpace ρ) : act 0 x = x := by
  apply Lp.ext
  filter_upwards [act_ae 0 x] with E h
  rw [h]; simp [phase]

theorem composition (s t : ℝ) (x : TraceSpace ρ) :
    act (s+t) x = act s (act t x) := by
  apply Lp.ext
  filter_upwards [act_ae (s+t) x,act_ae s (act t x),act_ae t x] with E a b c
  rw [a,b,c,phase,phase,phase,Complex.ofReal_add,add_mul,add_mul,Complex.exp_add,mul_assoc]

def linear (ρ : Measure ℝ) (t : ℝ) : TraceSpace ρ →ₗᵢ[ℂ] TraceSpace ρ where
  toFun := act t
  map_add' x y := by
    apply Lp.ext
    filter_upwards [act_ae t (x+y),Lp.coeFn_add x y,Lp.coeFn_add (act t x) (act t y),
      act_ae t x,act_ae t y] with E a b c d e
    rw [a,b,c,Pi.add_apply,Pi.add_apply,d,e,mul_add]
  map_smul' z x := by
    change act t (z • x) = z • act t x
    apply Lp.ext
    filter_upwards [act_ae t (z • x),Lp.coeFn_smul z x,
      Lp.coeFn_smul z (act t x),act_ae t x] with E a b c d
    rw [a,b,c,Pi.smul_apply,Pi.smul_apply,d,smul_eq_mul,smul_eq_mul,mul_left_comm]
  norm_map' x := by
    change ‖act t x‖ = ‖x‖
    apply le_antisymm
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [act_ae t x] with E h
      rw [h,norm_mul,phase_one,one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [act_ae t x] with E h
    rw [h,norm_mul,phase_one,one_mul]

def unitary (ρ : Measure ℝ) (t : ℝ) : TraceSpace ρ ≃ₗᵢ[ℂ] TraceSpace ρ :=
  LinearIsometryEquiv.ofSurjective (linear ρ t) fun x => ⟨act (-t) x,by
    change act t (act (-t) x) = x
    rw [← composition,add_neg_cancel,identity]⟩

theorem strong (x : TraceSpace ρ) : Continuous (fun t => act t x) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let f := fun t E => ‖phase t E*x E - phase s E*x E‖^2
  have eq (t) : ‖act t x-act s x‖^2 = ∫ E, f t E ∂ρ := by
    rw [UV.trace_norm_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (act t x) (act s x),act_ae t x,act_ae s x] with E a b c
    rw [a,Pi.sub_apply,b,c]
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  have z : Tendsto (fun t => ∫ E, f t E ∂ρ) (𝓝 s) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun E => 4*‖x E‖^2) _ _
      (h.const_mul 4)
    · refine Eventually.of_forall fun E => ?_
      have cont : Continuous (fun t => f t E) := by unfold f phase; fun_prop
      simpa only [show f s E = 0 by simp [f]] using cont.tendsto s
    · exact Eventually.of_forall fun t =>
        (((mem t x).aestronglyMeasurable.sub (mem s x).aestronglyMeasurable).norm.pow 2)
    refine Eventually.of_forall fun t => Eventually.of_forall fun E => ?_
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have p := norm_sub_le (phase t E*x E) (phase s E*x E)
    rw [norm_mul,norm_mul,phase_one,phase_one,one_mul] at p
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) p 2]
  rw [integral_zero] at z
  have l := z.sqrt
  rw [Real.sqrt_zero] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact l.congr fun t => by rw [← eq,Real.sqrt_sq (norm_nonneg _)]

theorem commutes (hn : ρ (Iio 0) = 0) (t : ℝ) {s : ℝ} (sp : 0 ≤ s) (x : TraceSpace ρ) :
    act t (evolve hn sp x) = evolve hn sp (act t x) := by
  apply Lp.ext
  filter_upwards [act_ae t (evolve hn sp x),evolve_ae hn sp x,
    evolve_ae hn sp (act t x),act_ae t x] with E a b c d
  rw [a,b,c,d,mul_left_comm]

theorem matrix (cut : HasEnergyCutoffs ρ) {s t : ℝ} (sp : 0 < s) (tp : 0 < t) (v : ℝ) :
    ⟪traceState cut sp,act v (traceState cut tp)⟫_ℂ =
      timeLaplace ρ (((s+t:ℝ):ℂ) - (v:ℂ)*Complex.I) := by
  rw [L2.inner_def,timeLaplace]
  apply integral_congr_ae
  filter_upwards [act_ae v (traceState cut tp),traceState_ae cut sp,traceState_ae cut tp]
    with E a b c
  rw [a,b,c,RCLike.inner_apply]
  change phase v E * timeFactor t E * star (timeFactor s E) = _
  rw [show star (timeFactor s E) = timeFactor s E from Complex.conj_ofReal _]
  simp only [phase,timeFactor,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_add,← Complex.exp_add]
  ring_nf

theorem diagonal (x : TraceSpace ρ) (v : ℝ) :
    ⟪x,act v x⟫_ℂ = ∫ E, phase v E * (‖x E‖^2 : ℝ) ∂ρ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [act_ae v x] with E h
  rw [h,← smul_eq_mul (phase _ _),inner_smul_right,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

variable {Γ : Type} [AddGroup Γ] {D : Repoint.Charts g slope Γ} {A : History.Family g slope}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record (Repoint.allWords D A) W S row base rows)
  (E : Sector C) (V : Repoint.hull C.law ≃ₗᵢ[ℂ] Repoint.hull C.law)

def translate (x : TraceSpace S.spectrum) := V (Repoint.embed_time D A C E x)

theorem translated_tube {h : ℝ} (hp : 0 < h) (x : ℝ) :
    ⟪translate C E V (traceState E.cut (half_pos hp)),
      translate C E V (act (-(2*Real.pi*x)) (traceState E.cut (half_pos hp)))⟫_ℂ =
      timeTube S.spectrum (timeTestPair h x) := by
  rw [translate,translate,V.inner_map_map,(Repoint.embed_time D A C E).inner_map_map,
    matrix,add_halves,timeTestPair_eq]
  simp only [timeLine,Complex.ofReal_neg,neg_mul,sub_neg_eq_add]

theorem translated_boundary (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun h => ∫ x, (if hp : 0 < h then
      ⟪translate C E V (traceState E.cut (half_pos hp)),
       translate C E V (act (-(2*Real.pi*x)) (traceState E.cut (half_pos hp)))⟫_ℂ
       else 0) * f x) (𝓝[>] 0) (𝓝 (timeBoundary S.spectrum f)) := by
  obtain ⟨B,b⟩ := E.boundary
  rw [← (b f).1]
  apply (b f).2.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  have pos : 0 < h := hp
  apply integral_congr_ae
  filter_upwards with x
  rw [dif_pos pos]
  exact congrArg (fun z => z * f x) (translated_tube C E V pos x).symm

end RealTime
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.strong
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.translated_boundary

