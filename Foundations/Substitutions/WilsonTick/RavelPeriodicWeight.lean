import Foundations.Substitutions.WilsonTick.RavelSpatialReconstruction
import Foundations.Substitutions.WilsonTick.RavelSmearDensity

/-! # The clock distance at the seam of the periodic Wilson box -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section

abbrev criticalFamily (g : GaugeGroup) (slope : ℝ) :=
  ravelTraceWilsonFamily g slope (traceNormalization g slope)

def clockDistance (x : Points 2) := |x 1 timeAxis - x 0 timeAxis|
def clockRadius (p : ℕ) (x : Points 2) :=
  min traceRadius (min (clockDistance x) (2*((p:ℝ)+1)-clockDistance x) / 2)
def clockWeight (p : ℕ) (x : Points 2) : ℂ := ((clockRadius p x ^ 8 : ℝ) : ℂ)

theorem clock_continuous : Continuous clockDistance := by
  unfold clockDistance
  fun_prop

theorem radius_continuous (p : ℕ) : Continuous (clockRadius p) :=
  continuous_const.min ((clock_continuous.min (continuous_const.sub clock_continuous)).div_const _)

theorem periodic_gap {n : ℕ} [NeZero n] (x y : ZMod n) :
    min |(y.valMinAbs : ℝ) - x.valMinAbs| ((n:ℝ)-|(y.valMinAbs : ℝ)-x.valMinAbs|) =
      (((min (y-x).val (n-(y-x).val)):ℕ):ℝ) := by
  let d := y.valMinAbs - x.valMinAbs
  have e : (d : ZMod n) = y-x := by simp [d,ZMod.coe_valMinAbs]
  have z := ZMod.valMinAbs_mem_Ioc x
  have w := ZMod.valMinAbs_mem_Ioc y
  simp only [mem_Ioc] at z w
  have iz : -(n:ℤ) < d ∧ d < (n:ℤ) := by unfold d; omega
  have eq : (min (y-x).val (n-(y-x).val) : ℕ) = min d.natAbs (n-d.natAbs) := by
    rw [← ZMod.valMinAbs_natAbs_eq_min,← e]
    have h : ((d : ZMod n)).valMinAbs.natAbs = ((d.natAbs : ZMod n)).valMinAbs.natAbs := by
      rcases le_total 0 d with a|a
      · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg a]
      · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos a,Int.cast_neg,
          ZMod.natAbs_valMinAbs_neg]
    rw [h,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [eq,Nat.cast_min,Nat.cast_sub (by omega)]
  have r : (d.natAbs:ℝ) = |(y.valMinAbs : ℝ)-x.valMinAbs| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp [d]
  rw [r]

variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ}

def pairPlace (C : WilsonFamily g) (N p : ℕ) (x : Fin 2 → Site (C.period p * C.denominator N)) :
    Points 2 := WithLp.toLp 2 fun i => C.place N p (x i)

def tickDistance {l : ℕ+} (d : Site l) := min (siteTime d) (l.val-siteTime d)

theorem radius_at_pair (x : Fin 2 → Site (ravelLattice g slope N p)) :
    clockRadius p (pairPlace (criticalFamily g slope) N p x) =
      min traceRadius ((tickDistance (x 1-x 0):ℝ) / (2*((N:ℝ)+2))) := by
  let a := x 0 timeAxis
  let b := x 1 timeAxis
  let D := (N:ℝ)+2
  let l := ravelLattice g slope N p
  have dp : 0 < D := by unfold D; positivity
  have len : (l.val:ℝ) = 2*((p:ℝ)+1)*D := by
    rw [show l.val = _ from ravel_lattice_even slope N p]
    unfold D
    push_cast
    ring
  have dist : clockDistance (pairPlace (criticalFamily g slope) N p x) =
      D⁻¹ * |(b.valMinAbs:ℝ)-a.valMinAbs| := by
    change |(((N+2:ℕ):ℝ))⁻¹ * (b.valMinAbs:ℝ) - (((N+2:ℕ):ℝ))⁻¹ * (a.valMinAbs:ℝ)| = _
    rw [← mul_sub,abs_mul]
    simp only [Nat.cast_add,Nat.cast_ofNat,abs_of_pos (by positivity : 0 < ((N:ℝ)+2)⁻¹)]
    rfl
  have sz : 2*((p:ℝ)+1) = D⁻¹ * (l.val:ℝ) := by rw [len]; field_simp
  unfold clockRadius
  rw [dist,sz,← mul_sub,← mul_min_of_nonneg _ _ (inv_pos.mpr dp).le,periodic_gap]
  congr 1
  change D⁻¹ * (tickDistance (x 1-x 0):ℝ) / 2 = _ / (2*D)
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.radius_at_pair
