import research.CausalCylinderSourceFrames

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick Words
open CloverNative CloverNative.Assembly Repoint CrossTime Connected
open Foundations.Substitutions.YangMills.Spectral (Motion testMove)
open scoped Classical InnerProductSpace ENNReal
noncomputable section
section General
variable {H : HilbertSpace} {T : TranslationAction H} (P : Probe T)

def calibrated (c : ℝ) (cp : 0 < c) : Probe T where
  vacuum := P.vacuum
  single := (c:ℂ) • P.single
  centered f := by
    change ⟪P.vacuum,(c:ℂ) • P.single f⟫_ℂ = 0
    rw [inner_smul_right,P.centered,mul_zero]
  stable := P.stable
  shift f p := by
    change (c:ℂ) • P.single _ = T.operator p ((c:ℂ) • P.single f)
    rw [P.shift,map_smul]
  total x h off := by
    apply P.total x h
    intro f
    have eq : ⟪x,(c:ℂ) • P.single f⟫_ℂ = 0 := off f
    rw [inner_smul_right] at eq
    exact (mul_eq_zero.mp eq).resolve_left (Complex.ofReal_ne_zero.mpr cp.ne')

theorem calibrated_cont (c : ℝ) (cp : 0 < c)
    (cont : ∀ f, Continuous fun g => P.single (testMove g f)) (f : TestFunction) :
    Continuous fun g => (calibrated P c cp).single (testMove g f) :=
  continuous_const.smul (cont f)

variable {L : FieldLabels} {A : Labels L} {g : GaugeGroup} {C : WilsonFamily g}
  {P : Probe T} (F : Scalar P A)
  (cont : ∀ f, Continuous fun g => P.single (testMove g f))

theorem field_on_empty (f : TestFunction) :
    ((F.data cont).readings.system.field F.trace f (F.data cont).readings.system.vacuum).val =
    P.single f := by
  have e := (F.data cont).readings.letter F.trace f []
  exact (congrArg Subtype.val e).trans (F.single f)

theorem centered_trace (D : Channels C L) (tagged : D.toLabel 4 D.centeredTrace = F.trace) :
    Wick.Centered (D.build (F.data cont)) := by
  intro f
  change ⟪F.vec [],((F.data cont).readings.system.field (D.toLabel 4 D.centeredTrace)
    f (F.data cont).readings.system.vacuum).val⟫_ℂ = 0
  rw [tagged,field_on_empty,F.vacuum,P.centered]

theorem trace_test (hg : g.IsSimple) (D : Channels C L)
    (tagged : D.toLabel 4 D.centeredTrace = F.trace)
    {G : ℝ → ℝ} (uv : UVRead G (target g))
    (matchPair : ∀ᶠ r : ℝ in 𝓝[>] 0, (D.build (F.data cont)).traceTwo r = (G r : ℂ)) :
    (D.build (F.data cont)).TraceTest := by
  refine (Wick.trace_test_iff hg _).mpr ⟨centered_trace F cont D tagged,?_⟩
  have lim := (Complex.continuous_ofReal.tendsto _).comp uv
  apply lim.congr'
  filter_upwards [matchPair] with r eq
  rw [eq,Complex.real_smul]
  exact Complex.ofReal_mul _ _
end General

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "R" => SpaceTime.translations (native B Q)
variable (hg : g.IsSimple) (hs : 0 < slope) {c : ℝ} (cal : S.Calibrated c)
    {L : FieldLabels} {J : Labels L}

def traceProbe := calibrated (probeData B Q hg hs) c cal.1

def fromScalar (F : Scalar (traceProbe B Q hg hs cal) J) : Moments (dynamics R) J :=
  F.data (calibrated_cont _ c cal.1 (continuous_letter B Q hg hs))

theorem calibrated_trace (F : Scalar (traceProbe B Q hg hs cal) J)
    {C : WilsonFamily g} (D : Channels C L) (tagged : D.toLabel 4 D.centeredTrace = F.trace)
    (matchPair : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (D.build (fromScalar B Q hg hs cal F)).traceTwo r = ((c^2 * S.timeRead r : ℝ) : ℂ)) :
    (D.build (fromScalar B Q hg hs cal F)).TraceTest :=
  trace_test F _ hg D tagged cal.2 matchPair

#print axioms field_on_empty
#print axioms centered_trace
#print axioms calibrated_trace

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

