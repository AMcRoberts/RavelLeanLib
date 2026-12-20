/- Ravel Project, various models
Analytic constant terms on the actual quotient. Every translate follows
from a single non-null chart, even if its boundary has positive measure. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartSupport
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramScale
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti NumberField Set
open scoped ENNReal
noncomputable section

theorem normalized_push {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (dg : Measure G) (m : Measure Y) {S B : Set G} (vol : Measure S)
    (eq : vol.map Subtype.val = (dg B)⁻¹ • dg.restrict B)
    (hb : dg B ≠ 0) (C : ℝ≥0∞) (fin : C ≠ ⊤)
    (n : ℕ) (f : G → Y) (mf : Measurable f)
    (bound : (dg.restrict B).map f ≤ ((↑(n+1:ℕ):ℝ≥0∞)^4 * C) • m) :
    vol.map (fun s => f s.val) ≤
      ENNReal.ofReal (((dg B)⁻¹ * C).toReal * ((n:ℝ)+1)^4) • m := by
  change vol.map (f ∘ Subtype.val) ≤ _
  rw [← Measure.map_map mf measurable_subtype_coe,eq,Measure.map_smul]
  have ne := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hb) fin
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ne,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  refine Measure.le_iff.mpr fun U _ => ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul]
  apply (mul_le_mul_right (bound U) (dg B)⁻¹).trans
  rw [Measure.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)
    [T2Space (Global F)] [LocallyCompactSpace (Global F)] [SecondCountableTopology (Global F)]
    [MeasurableSpace (Global F)] [BorelSpace (Global F)]
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    (dg : Measure (Global F)) [dg.IsHaarMeasure] [dg.InnerRegular]
    (m : Measure (Ambient F)) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    [SMulInvariantMeasure (Global F) (Ambient F) m]
    [∀ r, MeasurableSpace (Orbit F r)] [∀ r, BorelSpace (Orbit F r)]
    [∀ r, CompactSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
    [∀ r, IsProbabilityMeasure (ν r)] (r : Parabolic)
    [SecondCountableTopology (Orbit F r)]
    [MeasurableConstSMul (radical F r) (Orbit F r)]
    [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

set_option maxHeartbeats 700000 in
theorem chart_vanishing {K : Subgroup (FinitePart F)} (f : analyticSections K)
    (op : IsOpen (K : Set (FinitePart F))) (φ : Ambient F → ℂ) (hf : MemLp φ 2 m)
    (η : Global F →* ℂ) (cη : Continuous η)
    (lift : ∀ y : Global F, φ (QuotientGroup.mk y) = adelic K f.val y⁻¹ / η y⁻¹)
    {S : Set (Global F)} (hs : IsCompact S) (pos : dg.inv (rootChart hv S) ≠ 0)
    (g : Global F) : constantTerm ν φ r g = 0 := by
  obtain ⟨C,fin,cost⟩ := adelic_volume hv dg m r hs
  obtain ⟨B,vol,hb,⟨b,hb0⟩,prob,supp,eq⟩ := support_probability dg.inv (chart_compact hv hs) pos
  let : CompactSpace B := isCompact_iff_compactSpace.mp hb
  let h := g*b⁻¹
  let ψ := fun y : Ambient F => φ (h • y)
  have hp : MemLp ψ 2 m := hf.comp_measurePreserving (measurePreserving_smul h m)
  have cp : Continuous ψ := (reading_continuous f op φ η cη lift).comp (continuous_id.const_smul h)
  have trans (y : Global F) : constantTerm ν ψ r y = constantTerm ν φ r (h*y) := by
    simp only [constantTerm,ψ,mul_smul]
  have scale (y : B) (t : ℝ) (ht : 0 < t) :
      constantTerm ν ψ r (y.val * expand hv (-Real.log t)) = (t:ℂ)^2 * constantTerm ν ψ r y.val := by
    rw [trans,trans,← mul_assoc]
    exact analytic_scale hv f op φ η cη lift ν r _ t ht
  let D := ((dg.inv (rootChart hv S))⁻¹ * C).toReal
  have dom (n : ℕ) (x : Orbit F r) :
      vol.map (fun y => window hv r (Subtype.val : B → Global F) n y x) ≤
        ENNReal.ofReal (D * ((n:ℝ)+1)^4) • m := by
    let j := fun z : Global F => (z * expand hv (-Real.log (↑(n+1:ℕ)))) • embed F r x
    have cj : Continuous j := (continuous_id.mul continuous_const).smul continuous_const
    have e := normalized_push dg.inv m vol eq pos C fin n j cj.measurable
      (cost (n+1) (Nat.succ_pos _) x)
    unfold j at e
    rw [Nat.cast_add,Nat.cast_one] at e
    exact e
  have zero := window_zero hv ν r ψ hp cp _ continuous_subtype_val scale D
    ENNReal.toReal_nonneg dom ⟨b,hb0⟩
  rw [trans] at zero
  change constantTerm ν φ r (g*b⁻¹*b) = 0 at zero
  rwa [inv_mul_cancel_right] at zero
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
