import Foundations.Substitutions.WilsonTick.RavelJointTraceLimit
import Foundations.Substitutions.WilsonTick.RavelSliceConvexity

/-! # Reflection at every time placement of a Wilson pair -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

theorem clock_refl_add (x y : Site l) : reflS (x+y) = reflS x + reflS y := by
  funext i
  by_cases a : i = timeAxis
  · subst i
    simp only [reflS_time,Pi.add_apply]
    abel
  · simp only [reflS_space _ a,Pi.add_apply]

theorem clock_refl_shift (x : Site l) (U : Configuration g l) :
    shiftConf x (reflConf U) = reflConf (shiftConf (reflS x) U) := by
  funext e
  simp only [shiftConf,reflConf,reflLinkS,clock_refl_add]
  split_ifs <;> simp only
  rw [add_sub_right_comm]

theorem symE_refl_all (hl : l.val = 2*h) (hh : 2 ≤ h) (x : Site l)
    (U : Configuration g l) : symE x (reflConf U) = symE (reflS x) U := by
  let y := tsite l 1
  have ty : siteTime y = 1 := siteTime_tsite (by omega)
  have b := (sym_site hl hh (x := y) (by omega) (by omega)
    (shiftConf (reflS (x-y)) U)).2
  rw [← clock_refl_shift,symE_shift,symE_shift,← clock_refl_add,add_sub_cancel] at b
  exact b

theorem sliceTwo_refl_all (hl : l.val = 2*h) (hh : 2 ≤ h)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ)
    (x : Site l) :
    let μ := wilsonLaw g l β haar
    sliceTwo μ 0 (reflS x) = sliceTwo μ 0 x := by
  intro μ
  let F := fun U : Configuration g l => (symE 0 U - sliceMean μ) * (symE x U - sliceMean μ)
  have e := wilsonLaw_integral_reflConf (β := β) hl (by omega) haar (fun U => (F U : ℂ))
  have z : reflS (0 : Site l) = 0 := by
    funext i
    by_cases a : i = timeAxis <;> simp [a,reflS]
  simp only [F,symE_refl_all hl hh,z,integral_complex_ofReal,Complex.ofReal_inj] at e
  exact e

def exchangeTimes (x : Fin 2 → Site l) : Fin 2 → Site l :=
  fun i d => if d = timeAxis then x (Equiv.swap 0 1 i) d else x i d

theorem exchangeTimes_twice (x : Fin 2 → Site l) :
    exchangeTimes (exchangeTimes x) = x := by
  funext i d
  by_cases hd : d = timeAxis <;> simp [exchangeTimes,hd]

theorem exchangeTimes_diff (x : Fin 2 → Site l) :
    exchangeTimes x 1 - exchangeTimes x 0 = reflS (x 1-x 0) := by
  funext d
  by_cases hd : d = timeAxis
  · subst d
    simp [exchangeTimes,reflS_time]
  · simp [exchangeTimes,hd,reflS]

theorem trace_pair_exchange (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (x : Fin 2 → Site (ravelLattice g slope N p)) :
    let C := criticalFamily g slope
    C.finiteMoment N p traceLabels (exchangeTimes x) = C.finiteMoment N p traceLabels x := by
  intro C
  have a (y : Fin 2 → Site (ravelLattice g slope N p)) :
      C.finiteMoment N p traceLabels y =
        (traceDisplacement g slope (traceNormalization g slope) N p (y 1-y 0) : ℂ) := by
    have e := ravelTraceMoment_at_pair (g := g) slope (traceNormalization g slope) N p (y 0) (y 1)
    exact (congrArg (C.finiteMoment N p traceLabels)
      (show y = ![y 0,y 1] by funext i; fin_cases i <;> rfl)).trans e
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  refine (a (exchangeTimes x)).trans (Eq.trans ?_ (a x).symm)
  rw [exchangeTimes_diff]
  unfold traceDisplacement
  dsimp only
  rw [sliceTwo_refl_all (ravel_lattice_even slope N p) (ravel_h_ge N p) W.haar (W.beta N p)]

def swapClock (x : Points 2) : Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun d =>
    if d = timeAxis then x (Equiv.swap 0 1 i) d else x i d

theorem pairPlace_swap (C : WilsonFamily g) (N p : ℕ)
    (x : Fin 2 → Site (C.period p * C.denominator N)) :
    pairPlace C N p (exchangeTimes x) = swapClock (pairPlace C N p x) := by
  apply WithLp.ofLp_injective
  funext i
  apply WithLp.ofLp_injective
  funext d
  change C.mesh N * (ZMod.valMinAbs (exchangeTimes x i d) : ℝ) =
    if d = timeAxis then C.mesh N * (ZMod.valMinAbs (x (Equiv.swap 0 1 i) d) : ℝ)
    else C.mesh N * (ZMod.valMinAbs (x i d) : ℝ)
  unfold exchangeTimes
  split <;> rfl

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.trace_pair_exchange
