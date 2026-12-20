/- Ravel Project, various models
The weight-two law on the full arithmetic face kernel. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AnalyticScale
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodGeometry
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti Discrete Cusp MeasureTheory NumberField
noncomputable section
variable {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (w : Ambient F → Q → ℂ)

variable (level : Subgroup (FinitePart F)) (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (normalizer : Global F →* ℂ)
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))

variable [∀ p, MeasurableSpace (Orbit F p)] [∀ p, BorelSpace (Orbit F p)]
    [∀ p, CompactSpace (Orbit F p)] (ν : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (ν p)]


variable {v : InfinitePlace F} (hv : v.IsReal) (r : Parabolic)
  [MeasurableConstSMul (radical F r) (Orbit F r)]
  [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

include hv covers analytic op cont lift in
theorem closed_scale (y : closedColumns e) (g : Global F) (t : ℝ) (ht : 0 < t) :
    constantTerm ν (closedFunction e w y) r (g * expand hv (-Real.log t)) =
      (t:ℂ)^2 * constantTerm ν (closedFunction e w y) r g := by
  let f := glue level u e covers analytic y.val y.property
  have vr := read_vector e level u normalizer w lift f.val y.val y.property rfl
  have h (z : Global F) :
      closedFunction e w y (QuotientGroup.mk z) = adelic level f.val z⁻¹ / normalizer z⁻¹ := by
    have eq := vr z⁻¹
    rw [inv_inv] at eq
    exact eq
  exact analytic_scale hv f op (closedFunction e w y) normalizer cont h ν r g t ht

variable {B : Type} [TopologicalSpace B] [MeasurableSpace B] [CompactSpace B] [BorelSpace B]
    [SecondCountableTopology B] [SecondCountableTopology (Orbit F r)]
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)] {μ : Measure (Ambient F)}
    {vol : Measure B} [IsProbabilityMeasure vol] [vol.IsOpenPosMeasure]

include hv covers analytic op cont lift in
theorem closed_window (y : closedColumns e) (hf : MemLp (closedFunction e w y) 2 μ)
    (b : B → Global F) (cb : Continuous b) (C : ℝ) (hc : 0 ≤ C)
    (dom : ∀ n u, vol.map (fun x => window hv r b n x u) ≤
      ENNReal.ofReal (C * ((n:ℝ)+1)^4) • μ) (x : B) :
    constantTerm ν (closedFunction e w y) r (b x) = 0 :=
  window_zero hv ν r _ hf (closed_cont e w level u normalizer covers analytic op cont lift y)
    b cb (fun x => closed_scale e w level u normalizer covers analytic op cont lift ν hv r y (b x))
    C hc dom x
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
