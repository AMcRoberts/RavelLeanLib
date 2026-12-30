import research.WilsonActiveInterval

/-! The rational central position and its recovery depth may vary with
both grid indices. The limiting time is read on the selected Wilson axis. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces Scalar
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson
open Filter Topology _root_.YangMills
open UV.Recut (radius radius_positive)
noncomputable section

variable {X : Surface.Variety} {M : PointCounts.Model X} {bad : Finset PointCounts.Place}
  (D : MarkedSection M bad) {g : GaugeGroup} {s : ℝ}
  (v : PointCounts.Site bad) (h : Thread (down M v g s))
  {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
  {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (K : Record A W S row base rows)

/-- Both limits use the same insertion scalar, decoded history and
refinement orders. The second reads every reciprocal time on the record. -/
def MovingRead : Prop :=
  ∀ (c : ℝ) (e extra : ℕ × ℕ → ℕ),
    (∀ r : ℝ, ∀ hr : 0 < r, r ≤ traceRadius → ∀ q : ℕ × ℕ → ℚ,
      Tendsto (fun z => (q z : ℝ)) CloverSplit.nested (𝓝 r) →
      Tendsto (fun z => D.rationalWeight (q z) (e z) *
        D.axialOn v h c (m z.2) (o z.1) (oddAddress (m z.2) (q z)) (extra z) (e z))
        CloverSplit.nested (𝓝 (c^2 * (zoomWeight r * (axis S (realPoint r hr)).re)))) ∧
    ∀ i : ℕ, Tendsto (fun z => D.uvWeight i (e z) *
      D.axialOn v h c (m z.2) (o z.1) (oddAddress (m z.2) (radius i)) (extra z) (e z))
      CloverSplit.nested (𝓝 (c^2 * diagonal K.law i))

theorem moving_read (hg : g.IsSimple) (hs : 0 < s) : D.MovingRead v h K := by
  intro c e extra
  constructor
  · intro r hr fit q hq
    rw [axis_real,Complex.ofReal_re]
    have moving := (UV.moving_signal hg hs S.pair.axial S.pair.spectral hr fit).comp
      (tendsto_id.prodMk hq)
    refine (moving.const_mul (c^2)).congr' ?_
    filter_upwards [hq.eventually (lt_mem_nhds hr)] with z hz
    rw [D.rational_weight hz,D.axialOn_eq v h hs,Function.comp_apply,mul_left_comm (c^2)]
    rfl
  · intro i
    rw [exact_diagonal K]
    have fixed := time_limit S.pair.axial _ (radius_positive i)
    refine ((fixed.const_mul (zoomWeight (radius i))).const_mul (c^2)).congr fun z => ?_
    rw [D.uv_weight,D.axialOn_eq v h hs,mul_left_comm (c^2)]
    rfl

end
end Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.moving_read
