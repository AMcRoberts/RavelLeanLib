import research.CausalCylinderSourceSpectrum

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected
open scoped Classical InnerProductSpace ENNReal
noncomputable section

theorem stationary_law {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier) :
    (Frequency.law T (constantPart T x)).map time =
      ENNReal.ofReal (‖constantPart T x‖^2) • Measure.dirac (0:ℝ) := by
  let : IsFiniteMeasure (ENNReal.ofReal (‖constantPart T x‖^2) • Measure.dirac (0:ℝ)) := by
    constructor
    rw [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _),smul_eq_mul,Pi.one_apply,mul_one]
    exact ENNReal.ofReal_lt_top
  apply Measure.ext_of_charFun
  funext t
  rw [Energy.axis_char,Frequency.representation,part_fixed,inner_self_eq_norm_sq_to_K,
    charFun_apply_real,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (sq_nonneg _)]
  simp [Complex.real_smul]

theorem stationary_read {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier) (t : ℝ) :
    energyRead (restore ((Frequency.law T (constantPart T x)).map time)) t =
      ‖constantPart T x‖^2 := by
  rw [stationary_law,restore,withDensity_smul_measure,dirac_withDensity]
  simp only [abs_zero,add_zero,one_pow,ENNReal.ofReal_one,one_smul]
  rw [energyRead,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_zero,Real.exp_zero,mul_one]

theorem constant_limit (c : ℝ) : UVRead (fun _ => c) 0 := by
  have z := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<4 by norm_num)).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at z
  have h := z.mul_const c
  rw [zero_mul] at h
  refine h.congr fun r => ?_
  rw [zoomWeight,Real.log_inv,Real.rpow_ofNat]
  ring

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
variable (hg : g.IsSimple) (hs : 0 < slope)

def observed := energyRead (restore (marginal B Q hg hs))
def omitted := energyRead (restore (unresolved B Q hg hs))
def stationaryWeight := ‖constantPart R (continuousPart G (origin B hg hs))‖^2

theorem clock_identity {t : ℝ} (tp : 0 < t) :
    observed B Q hg hs t + stationaryWeight B Q hg hs + omitted B Q hg hs t = S.timeRead t := by
  have int := energyRead_integrable B.E.cut tp
  rw [← spectrum B Q hg hs] at int
  obtain ⟨both,last⟩ := integrable_add_measure.mp int
  obtain ⟨one,two⟩ := integrable_add_measure.mp both
  have read := S.pair.spectral.2.2.2.2.1 t tp
  rw [read,← spectrum B Q hg hs,energyRead,integral_add_measure both last,
    integral_add_measure one two]
  exact congrArg (fun a => observed B Q hg hs t + a + omitted B Q hg hs t)
    (stationary_read R (continuousPart G (origin B hg hs)) t).symm

theorem coefficient {c : ℝ} (cal : S.Calibrated c) :
    UVRead (fun t => c^2 * observed B Q hg hs t) (target g) ↔
      UVRead (omitted B Q hg hs) 0 := by
  have steady := constant_limit (c^2 * stationaryWeight B Q hg hs)
  have law := cal.2
  unfold UVRead at steady law ⊢
  have diff := law.sub steady
  rw [sub_zero] at diff
  constructor
  · intro hit
    have lim := (diff.sub hit).div_const (c^2)
    rw [sub_self,zero_div] at lim
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t tp
    rw [← clock_identity B Q hg hs (show 0 < t from tp)]
    have nz := cal.1.ne'
    field_simp
    ring
  intro loss
  have lim := diff.sub (loss.const_mul (c^2))
  rw [mul_zero,sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t tp
  rw [← clock_identity B Q hg hs (show 0 < t from tp)]
  ring

theorem coefficient_of_continuous {c : ℝ} (cal : S.Calibrated c)
    (mem : origin B hg hs ∈ sector G) :
    UVRead (fun t => c^2 * observed B Q hg hs t) (target g) := by
  apply (coefficient B Q hg hs cal).mpr
  have z : unresolved B Q hg hs = 0 := by
    apply Measure.ext
    intro s h
    rw [unresolved,(full_iff G _).mpr mem,Energy.law_apply B hs _ h]
    simp
  have eq : omitted B Q hg hs = fun _ => 0 := by
    funext t
    simp [omitted,z,restore,energyRead]
  rw [eq]
  exact constant_limit 0


theorem physical_trace {c : ℝ} (cal : S.Calibrated c)
    {L : FieldLabels} {J : Words.Labels L}
    (F : Scalar (traceProbe B Q hg hs cal) J)
    {C : WilsonFamily g} (D : Words.Channels C L) (tagged : D.toLabel 4 D.centeredTrace = F.trace)
    (matchPair : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (D.build (fromScalar B Q hg hs cal F)).traceTwo r =
        ((c^2 * observed B Q hg hs r : ℝ) : ℂ)) :
    (D.build (fromScalar B Q hg hs cal F)).TraceTest ↔ UVRead (omitted B Q hg hs) 0 := by
  rw [← coefficient B Q hg hs cal]
  constructor
  · intro trace
    have lim := (Complex.continuous_re.tendsto _).comp trace.shortDistance
    refine lim.congr' ?_
    filter_upwards [matchPair] with t ht
    rw [Function.comp_apply,ht,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re]
    rfl
  intro uv
  exact trace_test F _ hg D tagged uv matchPair

#print axioms clock_identity
#print axioms coefficient
#print axioms coefficient_of_continuous
#print axioms physical_trace

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

