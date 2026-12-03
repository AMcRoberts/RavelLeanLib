import Foundations.Substitutions.SpectralBridge.CompactOrbits
import Foundations.Substitutions.Geometry.FlowRealization

/-! Pure point spectrum of a flow from almost-periodic continuous observables.

A real flow by homeomorphisms of a compact space preserves a probability measure.
If enough continuous observables to separate points have relatively dense sets of
mean-square almost periods, the eigenfunctions of the actual Koopman action on `L²`
span a dense subspace. -/

namespace SpectralBridge.AlmostPeriodicFlow

open Foundations Foundations.FiniteAdelicCarrier.Executable Foundations.Substitutions.Geometry MeasureTheory Topology
open scoped InnerProductSpace ENNReal

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The class in `L²` of a continuous observable. -/
noncomputable abbrev cls (μ : Measure Y) [IsFiniteMeasure μ] (f : C(Y,ℂ)) : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ f

/-- Transport of an observable by the flow. -/
noncomputable def move (F : RealFlow Y) (cont : ∀ t, Continuous (F.act t)) (t : ℝ) (f : C(Y,ℂ)) : C(Y,ℂ) := f.comp ⟨F.act t,cont t⟩

theorem cls_add (μ : Measure Y) [IsFiniteMeasure μ] (f g : C(Y,ℂ)) : cls μ (f+g) = cls μ f + cls μ g := map_add _ _ _
theorem cls_sub (μ : Measure Y) [IsFiniteMeasure μ] (f g : C(Y,ℂ)) : cls μ (f-g) = cls μ f - cls μ g := map_sub _ _ _

theorem norm_sq_cls (μ : Measure Y) [IsFiniteMeasure μ] (f : C(Y,ℂ)) : ‖cls μ f‖^2 = ∫ y, ‖f y‖^2 ∂μ := by
  have h := @inner_self_eq_norm_sq_to_K ℂ (Lp ℂ 2 μ) _ _ _ (cls μ f)
  rw [ContinuousMap.inner_toLp] at h
  have e : ∀ y, f y * (starRingEnd ℂ) (f y) = ((‖f y‖^2 : ℝ) : ℂ) := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  have h' : ((∫ y, ‖f y‖^2 ∂μ : ℝ) : ℂ) = ((‖cls μ f‖^2 : ℝ) : ℂ) := by rw [h]; norm_cast
  exact (Complex.ofReal_injective h').symm

theorem norm_cls_mul (μ : Measure Y) [IsFiniteMeasure μ] (f g : C(Y,ℂ)) : ‖cls μ (f*g)‖ ≤ ‖f‖ * ‖cls μ g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f*g), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g] with y h₁ h₂
  rw [h₁, h₂, ContinuousMap.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _)

section Flow

variable (F : RealFlow Y) (cont : ∀ t, Continuous (F.act t)) (μ : Measure Y) [IsProbabilityMeasure μ]
  (preserving : ∀ t, MeasurePreserving (F.act t) μ μ)

theorem action_cls (t : ℝ) (f : C(Y,ℂ)) :
    (flowProfile F μ preserving).action (Multiplicative.ofAdd t) (cls μ f) = cls μ (move F cont t f) := by
  rw [flowProfile_action]
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (cls μ f) (preserving t)
  have h₂ := (preserving t).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)
  have h₃ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (move F cont t f)
  exact (h₁.trans h₂).trans h₃.symm

/-- A continuous observable whose orbit is totally bounded in `L²`. -/
def Compact (f : C(Y,ℂ)) : Prop := TotallyBounded (Set.range fun t : ℝ => cls μ (move F cont t f))

theorem compact_iff (f : C(Y,ℂ)) : Compact F cont μ f ↔
    ∀ ε, 0 < ε → ∃ S : Set ℝ, S.Finite ∧ ∀ t, ∃ s ∈ S, ‖cls μ (move F cont t f) - cls μ (move F cont s f)‖ < ε := by
  constructor
  · intro h ε ε0
    rw [Compact, totallyBounded_iff_subset] at h
    obtain ⟨k,kr,fin,cover⟩ := h _ (Metric.dist_mem_uniformity ε0)
    have kr' : ∀ y ∈ k, ∃ t : ℝ, cls μ (move F cont t f) = y := fun y hy => kr hy
    choose! g hg using kr'
    refine ⟨g '' k,fin.image g,fun t => ?_⟩
    have := cover ⟨t,rfl⟩
    simp only [Set.mem_iUnion] at this
    obtain ⟨y,hy,d⟩ := this
    refine ⟨g y,⟨y,hy,rfl⟩,?_⟩
    have e : cls μ (move F cont (g y) f) = y := hg y hy
    rw [e, ← dist_eq_norm]
    exact d
  · intro h
    rw [Compact, Metric.totallyBounded_iff]
    intro ε ε0
    obtain ⟨S,fin,hS⟩ := h ε ε0
    refine ⟨(fun s => cls μ (move F cont s f)) '' S,fin.image _,?_⟩
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs,d⟩ := hS t
    simp only [Set.mem_iUnion]
    exact ⟨_,⟨s,hs,rfl⟩,by rw [Metric.mem_ball, dist_eq_norm]; exact d⟩

/-- Two compact observables have common finite nets of times. -/
theorem common_net {f g : C(Y,ℂ)} (hf : Compact F cont μ f) (hg : Compact F cont μ g) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t, ∃ s ∈ S, ‖cls μ (move F cont t f) - cls μ (move F cont s f)‖ < ε ∧
      ‖cls μ (move F cont t g) - cls μ (move F cont s g)‖ < ε := by
  have tb : TotallyBounded (Set.range fun t : ℝ => (cls μ (move F cont t f),cls μ (move F cont t g))) := by
    have cf := (TotallyBounded.closure hf).isCompact_of_isClosed isClosed_closure
    have cg := (TotallyBounded.closure hg).isCompact_of_isClosed isClosed_closure
    refine (cf.prod cg).totallyBounded.subset ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨subset_closure ⟨t,rfl⟩,subset_closure ⟨t,rfl⟩⟩
  rw [totallyBounded_iff_subset] at tb
  obtain ⟨k,kr,fin,cover⟩ := tb _ (Metric.dist_mem_uniformity ε0)
  have kr' : ∀ y ∈ k, ∃ t : ℝ, (cls μ (move F cont t f),cls μ (move F cont t g)) = y := fun y hy => kr hy
  choose! r hr using kr'
  refine ⟨r '' k,fin.image r,fun t => ?_⟩
  have := cover ⟨t,rfl⟩
  simp only [Set.mem_iUnion] at this
  obtain ⟨y,hy,d⟩ := this
  have e : (cls μ (move F cont (r y) f),cls μ (move F cont (r y) g)) = y := hr y hy
  have d' : dist (cls μ (move F cont t f),cls μ (move F cont t g)) y < ε := d
  rw [← e, Prod.dist_eq, max_lt_iff] at d'
  refine ⟨r y,⟨y,hy,rfl⟩,?_,?_⟩
  · rw [← dist_eq_norm]; exact d'.1
  · rw [← dist_eq_norm]; exact d'.2

theorem move_norm (t : ℝ) (f : C(Y,ℂ)) : ‖move F cont t f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  exact fun y => f.norm_coe_le_norm _

theorem move_mul (t : ℝ) (f g : C(Y,ℂ)) : move F cont t (f*g) = move F cont t f * move F cont t g := rfl
theorem move_add (t : ℝ) (f g : C(Y,ℂ)) : move F cont t (f+g) = move F cont t f + move F cont t g := rfl
theorem move_star (t : ℝ) (f : C(Y,ℂ)) : move F cont t (star f) = star (move F cont t f) := rfl

theorem Compact.add {f g : C(Y,ℂ)} (hf : Compact F cont μ f) (hg : Compact F cont μ g) : Compact F cont μ (f+g) := by
  rw [compact_iff]
  intro ε ε0
  obtain ⟨S,fin,hS⟩ := common_net F cont μ hf hg (ε/2) (by linarith)
  refine ⟨S,fin,fun t => ?_⟩
  obtain ⟨s,hs,a,b⟩ := hS t
  refine ⟨s,hs,?_⟩
  rw [move_add, move_add, cls_add, cls_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem Compact.mul {f g : C(Y,ℂ)} (hf : Compact F cont μ f) (hg : Compact F cont μ g) : Compact F cont μ (f*g) := by
  rw [compact_iff]
  intro ε ε0
  obtain ⟨K,hK⟩ : ∃ K, K = ‖f‖ + ‖g‖ + 1 := ⟨_,rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨S,fin,hS⟩ := common_net F cont μ hf hg (ε/K) (by positivity)
  refine ⟨S,fin,fun t => ?_⟩
  obtain ⟨s,hs,a,b⟩ := hS t
  refine ⟨s,hs,?_⟩
  have e : move F cont t (f*g) - move F cont s (f*g) =
      move F cont t f * (move F cont t g - move F cont s g) + move F cont s g * (move F cont t f - move F cont s f) := by
    rw [move_mul, move_mul]; ring
  rw [← cls_sub, e, cls_add]
  refine (norm_add_le _ _).trans_lt ?_
  have h₁ := norm_cls_mul μ (move F cont t f) (move F cont t g - move F cont s g)
  have h₂ := norm_cls_mul μ (move F cont s g) (move F cont t f - move F cont s f)
  rw [cls_sub] at h₁ h₂
  have n₁ := move_norm F cont t f
  have n₂ := move_norm F cont s g
  have m₁ := mul_le_mul n₁ b.le (norm_nonneg _) (norm_nonneg f)
  have m₂ := mul_le_mul n₂ a.le (norm_nonneg _) (norm_nonneg g)
  have q : 0 < ε/K := by positivity
  have k : K * (ε/K) = ε := by field_simp
  have : (‖f‖ + ‖g‖) * (ε/K) < ε := by
    calc (‖f‖ + ‖g‖) * (ε/K) < K * (ε/K) := by refine mul_lt_mul_of_pos_right ?_ q; rw [hK]; linarith
      _ = ε := k
  linarith

theorem Compact.star {f : C(Y,ℂ)} (hf : Compact F cont μ f) : Compact F cont μ (star f) := by
  rw [compact_iff] at hf ⊢
  intro ε ε0
  obtain ⟨S,fin,hS⟩ := hf ε ε0
  refine ⟨S,fin,fun t => ?_⟩
  obtain ⟨s,hs,a⟩ := hS t
  refine ⟨s,hs,?_⟩
  rw [move_star, move_star, ← cls_sub, ← star_sub]
  rw [← cls_sub] at a
  have e : ‖cls μ (Star.star (move F cont t f - move F cont s f))‖^2 = ‖cls μ (move F cont t f - move F cont s f)‖^2 := by
    rw [norm_sq_cls, norm_sq_cls]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousMap.star_apply, norm_star]
  have e' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  rw [e']; exact a

theorem compact_const (c : ℂ) : Compact F cont μ (algebraMap ℂ C(Y,ℂ) c) := by
  rw [compact_iff]
  intro ε ε0
  refine ⟨{0},Set.finite_singleton 0,fun t => ⟨0,rfl,?_⟩⟩
  have e : move F cont t (algebraMap ℂ C(Y,ℂ) c) = move F cont 0 (algebraMap ℂ C(Y,ℂ) c) := rfl
  rw [e, sub_self, norm_zero]; exact ε0

/-- The star algebra of compact observables. -/
noncomputable def algebra : StarSubalgebra ℂ C(Y,ℂ) where
  carrier := {f | Compact F cont μ f}
  mul_mem' hf hg := hf.mul F cont μ hg
  add_mem' hf hg := hf.add F cont μ hg
  algebraMap_mem' := compact_const F cont μ
  star_mem' hf := hf.star F cont μ

/-- Mean-square almost periods with bounded gaps. -/
def AlmostPeriodic (f : C(Y,ℂ)) : Prop := ∀ ε, 0 < ε → ∃ L, ∀ t : ℝ, ∃ τ, τ ≤ t ∧ t ≤ τ + L ∧
  ∫ y, ‖f (F.act τ y) - f y‖^2 ∂μ ≤ ε

omit [IsProbabilityMeasure μ] in
theorem move_move (s t : ℝ) (f : C(Y,ℂ)) : move F cont s (move F cont t f) = move F cont (t+s) f := by
  ext y
  change f (F.act t (F.act s y)) = f (F.act (t+s) y)
  rw [F.add_act]

theorem orbit_continuous (orbits : ∀ y, Continuous fun t => F.act t y) (f : C(Y,ℂ)) :
    Continuous fun t : ℝ => cls μ (move F cont t f) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have sq : Filter.Tendsto (fun s => ‖cls μ (move F cont s f) - cls μ (move F cont t f)‖^2) (𝓝 t) (𝓝 0) := by
    have e : ∀ s, ‖cls μ (move F cont s f) - cls μ (move F cont t f)‖^2 = ∫ y, ‖f (F.act s y) - f (F.act t y)‖^2 ∂μ := by
      intro s
      rw [← cls_sub, norm_sq_cls]; rfl
    simp only [e]
    have z : (0:ℝ) = ∫ y, (0:ℝ) ∂μ := by simp
    rw [z]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2*‖f‖)^2) ?_ ?_ (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun s => ?_
      have c : Continuous fun y => ‖f (F.act s y) - f (F.act t y)‖^2 := by
        have := f.continuous.comp (cont s)
        have := f.continuous.comp (cont t)
        fun_prop
      exact c.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sub_le _ _).trans ?_
      linarith [f.norm_coe_le_norm (F.act s y), f.norm_coe_le_norm (F.act t y)]
    · refine Filter.Eventually.of_forall fun y => ?_
      have c : Continuous fun s => ‖f (F.act s y) - f (F.act t y)‖^2 := by
        have := f.continuous.comp (orbits y)
        fun_prop
      have := c.tendsto t
      simpa using this
  have := sq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

include preserving in
theorem AlmostPeriodic.compact (orbits : ∀ y, Continuous fun t => F.act t y) {f : C(Y,ℂ)}
    (h : AlmostPeriodic F μ f) : Compact F cont μ f := by
  rw [compact_iff]
  intro ε ε0
  obtain ⟨L,hL⟩ := h ((ε/2)^2) (by positivity)
  have c : IsCompact ((fun t : ℝ => cls μ (move F cont t f)) '' Set.Icc 0 L) :=
    isCompact_Icc.image (orbit_continuous F cont μ orbits f)
  have tb := c.totallyBounded
  rw [totallyBounded_iff_subset] at tb
  obtain ⟨k,kr,fin,cover⟩ := tb _ (Metric.dist_mem_uniformity (show 0 < ε/2 by linarith))
  have kr' : ∀ y ∈ k, ∃ t : ℝ, t ∈ Set.Icc 0 L ∧ cls μ (move F cont t f) = y := fun y hy => kr hy
  choose! g hg using kr'
  refine ⟨g '' k,fin.image g,fun t => ?_⟩
  obtain ⟨τ,h₁,h₂,h₃⟩ := hL t
  have := cover ⟨t-τ,⟨by linarith,by linarith⟩,rfl⟩
  simp only [Set.mem_iUnion] at this
  obtain ⟨y,hy,d⟩ := this
  refine ⟨g y,⟨y,hy,rfl⟩,?_⟩
  have e : cls μ (move F cont (g y) f) = y := (hg y hy).2
  have d' : ‖cls μ (move F cont (t-τ) f) - cls μ (move F cont (g y) f)‖ < ε/2 := by
    rw [e, ← dist_eq_norm]; exact d
  have n : ‖cls μ (move F cont t f) - cls μ (move F cont (t-τ) f)‖ ≤ ε/2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp ?_
    rw [← cls_sub, norm_sq_cls]
    refine le_trans (le_of_eq ?_) h₃
    have m := (preserving (t-τ)).integral_comp' (f := (Homeomorph.toMeasurableEquiv
      { toFun := F.act (t-τ), invFun := F.act (-(t-τ)),
        left_inv := fun y => by rw [← F.add_act, neg_add_cancel, F.zero_act],
        right_inv := fun y => by rw [← F.add_act, add_neg_cancel, F.zero_act],
        continuous_toFun := cont _, continuous_invFun := cont _ })) (fun y => ‖f (F.act τ y) - f y‖^2)
    rw [← m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change ‖f (F.act t y) - f (F.act (t-τ) y)‖^2 = ‖f (F.act τ (F.act (t-τ) y)) - f (F.act (t-τ) y)‖^2
    rw [← F.add_act]
    congr 4; ring
  have tri := norm_sub_le_norm_sub_add_norm_sub (cls μ (move F cont t f)) (cls μ (move F cont (t-τ) f)) (cls μ (move F cont (g y) f))
  linarith

include cont in
/-- Enough almost-periodic observables give pure point spectrum of the Koopman flow on `L²`. -/
theorem pureDiscrete [NormalSpace Y] [μ.WeaklyRegular] (orbits : ∀ y, Continuous fun t => F.act t y)
    (separate : ∀ x y : Y, x ≠ y → ∃ f : C(Y,ℂ), AlmostPeriodic F μ f ∧ f x ≠ f y) :
    PureDiscreteSpectra (flowProfile F μ preserving) := by
  refine CompactOrbits.pureDiscrete_of_compact_orbits _ ?_
  have top : (algebra F cont μ).topologicalClosure = ⊤ := by
    refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y ne => ?_
    obtain ⟨f,h,d⟩ := separate x y ne
    exact ⟨f,⟨f,h.compact F cont μ preserving orbits,rfl⟩,d⟩
  have denseA : Dense ((algebra F cont μ : Set C(Y,ℂ))) := by
    rw [dense_iff_closure_eq]
    have := congrArg (fun S : StarSubalgebra ℂ C(Y,ℂ) => (S : Set C(Y,ℂ))) top
    simpa [StarSubalgebra.topologicalClosure_coe] using this
  have range := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)
  have d := range.dense_image (ContinuousMap.toLp 2 μ ℂ).continuous denseA
  refine d.mono ?_
  rintro _ ⟨f,hf,rfl⟩
  refine Submodule.subset_span ?_
  have hf' : Compact F cont μ f := hf
  refine hf'.subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨t.toAdd,(action_cls F cont μ preserving t.toAdd f).symm⟩

end Flow

end SpectralBridge.AlmostPeriodicFlow
