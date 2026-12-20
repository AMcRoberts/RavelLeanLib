/- Ravel Project, various models
Translate the critical integral calculation to the actual right quotient.
A bound on the pushforward of chart volume suffices for all truncations. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RealMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti Matrix NumberField Filter Topology
noncomputable section

variable {Y B : Type} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [MeasurableSpace B] {m : Measure Y} {vol : Measure B}

theorem push_excess (f : Y → ℂ) (hf : MemLp f 2 m) (cf : Continuous f)
    (j : B → Y) (mj : Measurable j) (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (dom : vol.map j ≤ ENNReal.ofReal c • m) :
    (∫ b, excess f k (j b) ∂vol) ≤ c * ∫ y, excess f k y ∂m := by
  have ce : Continuous (excess f k) :=
    ((cf.norm.pow 2).sub continuous_const).max continuous_const
  have hi : Integrable (fun y => ‖f y‖^2) m :=
    (show MemLp f (↑(2:ℕ)) m by simpa using hf).integrable_norm_pow (by decide)
  have he : Integrable (excess f k) m := by
    apply hi.mono' ce.aestronglyMeasurable
    filter_upwards with y
    unfold excess
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) (sq_nonneg _)
  rw [← integral_map mj.aemeasurable ce.aestronglyMeasurable]
  apply (integral_mono_measure dom (Eventually.of_forall (fun _ => le_max_right _ _))
    (he.smul_measure ENNReal.ofReal_ne_top)).trans
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul]
  exact le_rfl

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F}
    (hv : v.IsReal) [∀ r, MeasurableSpace (Orbit F r)] [∀ r, BorelSpace (Orbit F r)]
    [∀ r, CompactSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
    [∀ r, IsProbabilityMeasure (ν r)] (r : Parabolic)
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    {μ : Measure (Ambient F)} [TopologicalSpace B] [BorelSpace B] [CompactSpace B]
    [SecondCountableTopology B] [SecondCountableTopology (Orbit F r)]
    [IsProbabilityMeasure vol] [vol.IsOpenPosMeasure]

def window (b : B → Global F) (n : ℕ) (x : B) (u : Orbit F r) : Ambient F :=
  (b x * expand hv (-Real.log ((n:ℝ)+1))) • embed F r u

omit [∀ r, MeasurableSpace (Orbit F r)] [MeasurableSpace B] [∀ r, BorelSpace (Orbit F r)] [∀ r, CompactSpace (Orbit F r)]
  [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)] [BorelSpace B] [CompactSpace B]
  [SecondCountableTopology B] [SecondCountableTopology (Orbit F r)] in
theorem window_cont (b : B → Global F) (cb : Continuous b) (n : ℕ) :
    Continuous (Function.uncurry (window hv r b n)) :=
  ((cb.comp continuous_fst).mul continuous_const).smul
    ((embed_continuous F r).comp continuous_snd)

set_option maxHeartbeats 650000 in
theorem window_zero (f : Ambient F → ℂ) (hf : MemLp f 2 μ) (cf : Continuous f)
    (b : B → Global F) (cb : Continuous b)
    (scale : ∀ x t, 0 < t → constantTerm ν f r (b x * expand hv (-Real.log t)) =
      (t:ℂ)^2 * constantTerm ν f r (b x))
    (C : ℝ) (hc : 0 ≤ C)
    (dom : ∀ n u, vol.map (fun x => window hv r b n x u) ≤
      ENNReal.ofReal (C * ((n:ℝ)+1)^4) • μ) (x : B) :
    constantTerm ν f r (b x) = 0 := by
  suffices hz : (fun x => constantTerm ν f r (b x)) = (0 : B → ℂ) from congrFun hz x
  refine critical_period (ν r) vol hf cf (window hv r b) (window_cont hv r b cb)
    (fun x => constantTerm ν f r (b x)) ((period_continuous ν r f cf).comp cb) ?_ C ?_
  · intro n y
    have e := scale y ((n:ℝ)+1) (by positivity)
    rw [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] at e
    unfold window
    exact e
  · intro n k u
    let j : B → Ambient F := fun z => window hv r b n z u
    have cj : Continuous j := (cb.mul (continuous_const (y := expand hv (-Real.log ((n:ℝ)+1))))).smul (continuous_const (y := embed F r u))
    have hpos : 0 ≤ C * ((n:ℝ)+1)^4 := mul_nonneg hc (by positivity)
    exact push_excess (vol := vol) f hf cf j cj.measurable k _ hpos (dom n u)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
