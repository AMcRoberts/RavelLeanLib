/- Ravel Project, various models
Differentiation on the compact radical quotient, with both horizontal
errors integrated out by the actual invariant probability. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RadicalMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti Matrix NumberField Filter Topology
noncomputable section

theorem compact_derivative {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (f d : ℝ → X → ℂ) (cf : ∀ s, Continuous (f s))
    (cd : Continuous (Function.uncurry d))
    (df : ∀ s x, HasDerivAt (fun t => f t x) (d s x) s) (s : ℝ) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, d s x ∂μ) s := by
  have kc := (isCompact_Icc (a := s-1) (b := s+1)).prod (isCompact_univ (X := X))
  obtain ⟨C,hC⟩ := kc.exists_bound_of_continuousOn cd.continuousOn
  have c : Continuous (d s) := cd.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := d) (μ := μ)
    (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    (compact_integrable (cf s)) c.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hC (t,x) ⟨ht,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun x t _ => df t x)).2

variable {F : Type} [Field F] [NumberField F]
  [∀ r, MeasurableSpace (Orbit F r)] [∀ r, BorelSpace (Orbit F r)]
  [∀ r, CompactSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
  [∀ r, IsProbabilityMeasure (ν r)]
  (r : Parabolic) (f : Ambient F → ℂ) (cf : Continuous f)

def sample (g : Global F) (x : Orbit F r) := f (g • embed F r x)

include cf in
theorem period_continuous : Continuous (constantTerm ν f r) := by
  have c : Continuous (Function.uncurry (sample r f)) :=
    cf.comp (continuous_fst.smul ((embed_continuous F r).comp continuous_snd))
  haveI : IsFiniteMeasureOnCompacts (ν r) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mp inferInstance
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := sample r f) (μ := ν r) isCompact_univ c.continuousOn
    (fun _ _ _ h => (h (Set.mem_univ _)).elim))

include cf in
theorem period_path (a : ℝ → Global F) (d : ℝ → Orbit F r → ℂ)
    (cd : Continuous (Function.uncurry d))
    (df : ∀ s x, HasDerivAt (fun t => sample r f (a t) x) (d s x) s) (s : ℝ) :
    HasDerivAt (fun t => constantTerm ν f r (a t)) (∫ x, d s x ∂ν r) s :=
  compact_derivative (fun t => sample r f (a t)) d
    (fun t => cf.comp ((embed_continuous F r).const_smul (a t))) cd df s

variable [MeasurableConstSMul (radical F r) (Orbit F r)]
  [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

include cf in
theorem horizontal_zero (g : Global F) (a b : ℝ → InfiniteAdeleRing F)
    (d : ℝ → Orbit F r → ℂ) (cd : Continuous (Function.uncurry d))
    (df : ∀ s x, HasDerivAt (fun t => sample r f (g * (motion r (a t) (b t)).val) x)
      (d s x) s) (s : ℝ) : (∫ x, d s x ∂ν r) = 0 := by
  have h := period_path ν r f cf (fun t => g * (motion r (a t) (b t)).val) d cd df s
  simp only [constantTerm_invariant] at h
  exact h.unique (hasDerivAt_const _ _)

/- Differential law in the quotient convention. The coefficients of the
two translation derivatives may vary with the base point, but are fixed
on the fibre. No bound on them and no period matrices enter. -/
include cf in
theorem integrate_radical (path : ℝ → Global F)
    (d : ℝ → Orbit F r → ℂ) (cd : Continuous (Function.uncurry d))
    (df : ∀ s x, HasDerivAt (fun t => sample r f (path t) x) (d s x) s)
    (a : ℝ → InfiniteAdeleRing F)
    (u v : ℝ → ℝ → Orbit F r → ℂ)
    (cu : ∀ s, Continuous (Function.uncurry (u s)))
    (cv : ∀ s, Continuous (Function.uncurry (v s)))
    (du : ∀ s z x, HasDerivAt (fun t => sample r f (path s * (motion r (a t) 0).val) x)
      (u s z x) z)
    (dv : ∀ s z x, HasDerivAt (fun t => sample r f (path s * (motion r 0 (a t)).val) x)
      (v s z x) z)
    (split : ∀ s, ∃ α β : ℂ, ∀ x, d s x = α * u s 0 x + β * v s 0 x +
      2 * sample r f (path s) x)
    (t : ℝ) (ht : 0 < t) :
    constantTerm ν f r (path (Real.log t)) = (t:ℂ)^2 * constantTerm ν f r (path 0) := by
  apply integrate_weight (fun z => constantTerm ν f r (path z)) _ t ht
  intro s
  have hu := horizontal_zero ν r f cf (path s) a (fun _ => 0) (u s) (cu s) (du s) 0
  have hv := horizontal_zero ν r f cf (path s) (fun _ => 0) a (v s) (cv s) (dv s) 0
  obtain ⟨α,β,h⟩ := split s
  have i : Integrable (u s 0) (ν r) :=
    compact_integrable ((cu s).comp (continuous_const.prodMk continuous_id))
  have j : Integrable (v s 0) (ν r) :=
    compact_integrable ((cv s).comp (continuous_const.prodMk continuous_id))
  have k : Integrable (sample r f (path s)) (ν r) :=
    compact_integrable (cf.comp ((embed_continuous F r).const_smul (path s)))
  have der := period_path ν r f cf path d cd df s
  have eq : (∫ x, d s x ∂ν r) = 2 * constantTerm ν f r (path s) := by
    simp_rw [h]
    have ij : Integrable (fun x => α * u s 0 x + β * v s 0 x) (ν r) := (i.const_mul α).add (j.const_mul β)
    rw [integral_add ij (k.const_mul 2),
      integral_add (i.const_mul α) (j.const_mul β)]
    simp only [integral_const_mul,hu,hv,mul_zero,add_zero,zero_add]
    rfl
  rwa [eq] at der

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
