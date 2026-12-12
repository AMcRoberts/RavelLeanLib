import Foundations.Substitutions.WilsonTick.RavelSolenoidPositivity

/-!
# The Osterwalder–Schrader form of the Wilson solenoid

Reflection invariance: the reflected configuration is the configuration rebuilt with the positive
and mirrored coordinates swapped, `reflConf U = reconS (mirPartS U) (posPartS U) (planePart U)`.
So the energy is invariant (`wilsonEnergy_reconS`), the prior is invariant (the swap preserves the
product measure), and the Wilson law is invariant. The invariance passes to every solenoid level.

With invariance and reflection positivity, `⟨G, G'⟩ = ∫ conj (G ∘ θ) · G'` is a Hermitian
positive semidefinite form on observables local to the positive half: the OS inner product.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

section LatticeInvariance

variable (hl : (l : ℕ) = 2 * h) (hh : 0 < h)

include hl hh in
theorem reflConf_eq_reconS (U : Configuration g l) :
    reflConf U = reconS (mirPartS (h := h) U) (posPartS (h := h) U) (planePart (h := h) U) := by
  funext e
  by_cases hp : linkPosS h e
  · rw [reconS_pos hp]; rfl
  · by_cases hz : linkPlaneS h e
    · rw [reconS_plane hz]
      show orientAxis e.2 (U (reflLinkS e)) = U e
      rw [reflLinkS_plane hl hz]
      simp [orientAxis, hz.1]
    · have hq := linkPosS_of_neg hl hh hp hz
      simp only [reconS, dif_neg hp, dif_neg hz, extS, dif_pos hq]
      rfl

theorem reflConf_reflConf (U : Configuration g l) : reflConf (reflConf U) = U := by
  funext e
  simp only [reflConf, reflLinkS_snd, reflLinkS_reflLinkS, orientAxis]
  split_ifs <;> simp

include hl hh in
theorem wilsonEnergy_reflConf (U : Configuration g l) :
    wilsonEnergy (reflConf U) = wilsonEnergy U := by
  conv_rhs => rw [← reconS_coords hl hh U]
  rw [reflConf_eq_reconS hl hh, wilsonEnergy_reconS hl hh, wilsonEnergy_reconS hl hh]
  ring

/-- The reflection as a measurable equivalence. -/
def reflEquiv : Configuration g l ≃ᵐ Configuration g l where
  toFun := reflConf
  invFun := reflConf
  left_inv := reflConf_reflConf
  right_inv := reflConf_reflConf
  measurable_toFun := reflConf_continuous.measurable
  measurable_invFun := reflConf_continuous.measurable

include hl hh in
/-- **Reflection preserves the Haar prior.** -/
theorem reflConf_measurePreserving (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    MeasurePreserving (reflConf (g := g) (l := l)) (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) := by
  have := compact_haar_invInvariant haar
  have hmp := coordsS_measurePreserving (g := g) hl hh haar
  set P := (Measure.pi fun _ : PlaneLinkS (l := l) h => haar).prod
    ((Measure.pi fun _ : PosLinkS (l := l) h => haar).prod
      (Measure.pi fun _ : PosLinkS (l := l) h => haar))
  have hrc : Continuous fun q : (PlaneLinkS (l := l) h → g.image) ×
      ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) =>
      reconS q.2.1 q.2.2 q.1 := reconS_continuous
  have hrec : MeasurePreserving (fun q : (PlaneLinkS (l := l) h → g.image) ×
      ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) =>
      reconS q.2.1 q.2.2 q.1) P (Measure.pi fun _ : Site l × Axis => haar) := by
    refine ⟨hrc.measurable, ?_⟩
    rw [← hmp.map_eq, Measure.map_map hrc.measurable hmp.measurable]
    have : ((fun q : (PlaneLinkS (l := l) h → g.image) ×
        ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) =>
        reconS q.2.1 q.2.2 q.1) ∘ fun U : Configuration g l =>
          (planePart (h := h) U, (posPartS (h := h) U, mirPartS (h := h) U))) = id :=
      funext fun U => reconS_coords hl hh U
    rw [this, Measure.map_id]
  have hswap : MeasurePreserving (fun q : (PlaneLinkS (l := l) h → g.image) ×
      ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) =>
      (q.1, (q.2.2, q.2.1))) P P :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap)
  have hcomp := hrec.comp (hswap.comp hmp)
  convert hcomp using 1
  funext U
  exact reflConf_eq_reconS hl hh U

include hl hh in
/-- **Reflection invariance of the Wilson law.** -/
theorem wilsonLaw_integral_reflConf {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (F : Configuration g l → ℂ) :
    ∫ U, F (reflConf U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  rw [integral_wilsonLaw_complex, integral_wilsonLaw_complex]
  have hmp := reflConf_measurePreserving (g := g) hl hh haar
  have e := hmp.integral_comp (reflEquiv (g := g) (l := l)).measurableEmbedding
    (fun U => (((Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar : ℝ)) : ℂ) * F U)
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [reflEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, wilsonEnergy_reflConf hl hh]

include hl hh in
theorem wilsonLaw_map_reflConf {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    (wilsonLaw g l β haar).map reflConf = wilsonLaw g l β haar := by
  let μ₁ : ProbabilityMeasure (Configuration g l) :=
    ⟨(wilsonLaw g l β haar).map reflConf,
      Measure.isProbabilityMeasure_map reflConf_continuous.measurable.aemeasurable⟩
  let μ₂ : ProbabilityMeasure (Configuration g l) := ⟨wilsonLaw g l β haar, inferInstance⟩
  have heq : μ₁ = μ₂ := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := μ₁) (f := (atTop : Filter ℕ))) ?_
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ => ?_)
    change ∫ U, F U ∂wilsonLaw g l β haar = ∫ U, F U ∂(wilsonLaw g l β haar).map reflConf
    rw [integral_map reflConf_continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    have := wilsonLaw_integral_reflConf (β := β) hl hh haar (fun U => ((F U : ℝ) : ℂ))
    have h2 : ∫ U, F (reflConf U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
      have a1 := integral_ofReal (𝕜 := ℂ) (μ := wilsonLaw g l β haar) (f := fun U => F (reflConf U))
      have a2 := integral_ofReal (𝕜 := ℂ) (μ := wilsonLaw g l β haar) (f := fun U => F U)
      exact_mod_cast a1.symm.trans (this.trans a2)
    exact h2.symm
  exact congrArg Subtype.val heq

end LatticeInvariance

section SolenoidInvariance

variable {L₀ : ℕ+} {h₀ : ℕ}

/-- **Reflection invariance of every solenoid level.** -/
theorem solenoid_reflConf_invariant (hL₀ : (L₀ : ℕ) = 2 * h₀) (hh₀ : 0 < h₀) (β : ℕ → ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m))}
    (hlim : ∀ m, Tendsto (fun j => (dyadicWilsonTower g L₀ β).readAt haar (φ j) m) atTop (𝓝 (ν m)))
    (m : ℕ) :
    MeasurePreserving (reflConf (g := g) (l := dyadicLen L₀ m)) (ν m : Measure _) (ν m : Measure _) := by
  have hL : ∀ k, 1 < ((dyadicLen L₀ k : ℕ+) : ℕ) := fun k => by
    rw [dyadicLen_eq hL₀]; simp only [dyadicHalf]; have := Nat.one_le_two_pow (n := k); nlinarith
  refine ⟨reflConf_continuous.measurable, ?_⟩
  have hlim' : Tendsto (fun j => ((dyadicWilsonTower g L₀ β).readAt haar (φ j) m :
      ProbabilityMeasure (Configuration g (dyadicLen L₀ m)))) atTop (𝓝 (ν m)) := hlim m
  have hc := (ProbabilityMeasure.continuous_map (reflConf_continuous (g := g)
    (l := dyadicLen L₀ m))).continuousAt.tendsto.comp hlim'
  have hsame : (ν m).map (reflConf_continuous (g := g) (l := dyadicLen L₀ m)).measurable.aemeasurable =
      ν m := by
    refine tendsto_nhds_unique hc ?_
    refine hlim'.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with j hj
    let rj : ProbabilityMeasure (Configuration g (dyadicLen L₀ m)) :=
      (dyadicWilsonTower g L₀ β).readAt haar (φ j) m
    apply ProbabilityMeasure.toMeasure_injective
    symm
    change (rj.map (reflConf_continuous (g := g) (l := dyadicLen L₀ m)).measurable.aemeasurable).toMeasure =
      rj.toMeasure
    rw [ProbabilityMeasure.toMeasure_map]
    have hread : rj.toMeasure =
        (wilsonLaw g (dyadicLen L₀ (φ j)) (β (φ j)) haar).map (dyadicDown L₀ m (φ j)) :=
      ProbabilityMeasure.toMeasure_map ((dyadicWilsonTower g L₀ β).law haar (φ j))
        (dyadicDown_continuous L₀ m (φ j)).measurable.aemeasurable
    rw [hread, Measure.map_map reflConf_continuous.measurable
      (dyadicDown_continuous L₀ m (φ j)).measurable]
    have hfun : reflConf (g := g) ∘ dyadicDown (g := g) L₀ m (φ j) =
        dyadicDown (g := g) L₀ m (φ j) ∘ reflConf :=
      funext fun U => (dyadicDown_reflConf m hL (φ j) hj U).symm
    rw [hfun, ← Measure.map_map (dyadicDown_continuous L₀ m (φ j)).measurable
      reflConf_continuous.measurable,
      wilsonLaw_map_reflConf (dyadicLen_eq hL₀ (φ j)) (by simp only [dyadicHalf]; positivity)]
  rw [← ProbabilityMeasure.toMeasure_map (ν m) reflConf_continuous.measurable.aemeasurable, hsame]

end SolenoidInvariance

section OSSpace

variable (g l h) in
/-- Reflection-positive, reflection-invariant data: the input of the OS construction. -/
structure OSData where
  μ : Measure (Configuration g l)
  prob : IsProbabilityMeasure μ
  invariant : MeasurePreserving (reflConf (g := g) (l := l)) μ μ
  positive : ∀ G : Configuration g l → ℂ, Continuous G → PZLocal h G →
    0 ≤ (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂μ).re

variable (g l h) in
/-- Continuous observables local to the positive half and the planes. -/
def osSub : Submodule ℂ C(Configuration g l, ℂ) where
  carrier := {G | PZLocal h G}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb U V hUV => by
    show a U + b U = a V + b V; rw [ha U V hUV, hb U V hUV]
  smul_mem' := fun c {a} ha U V hUV => by
    show c * a U = c * a V; rw [ha U V hUV]

/-- The pre-Hilbert space of positive-half observables (a type synonym, so it carries only the OS
seminorm, not the sup norm). -/
def OSPre (D : OSData g l h) : Type := osSub g l h

variable (D : OSData g l h)

instance : AddCommGroup (OSPre D) := inferInstanceAs (AddCommGroup (osSub g l h))
instance : Module ℂ (OSPre D) := inferInstanceAs (Module ℂ (osSub g l h))

/-- The underlying function. -/
def OSPre.val {D : OSData g l h} (G : OSPre D) : C(Configuration g l, ℂ) := (show osSub g l h from G).val

/-- The OS inner product `⟨G, G'⟩ = ∫ conj (G ∘ θ) · G'`. -/
def osInner (G G' : OSPre D) : ℂ :=
  ∫ U, starRingEnd ℂ (G.val (reflConf U)) * G'.val U ∂D.μ

theorem osInner_integrable (G G' : OSPre D) :
    Integrable (fun U => starRingEnd ℂ (G.val (reflConf U)) * G'.val U) D.μ := by
  have := D.prob
  exact ((Complex.continuous_conj.comp (G.val.continuous.comp reflConf_continuous)).mul
    G'.val.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The OS core**: Hermitian, positive semidefinite, sesquilinear. -/
instance osCore : PreInnerProductSpace.Core ℂ (OSPre D) where
  inner := osInner D
  conj_inner_symm x y := by
    show starRingEnd ℂ (osInner D y x) = osInner D x y
    unfold osInner
    rw [← integral_conj]
    have e := D.invariant.integral_comp (reflEquiv (g := g) (l := l)).measurableEmbedding
      (fun U => y.val U * starRingEnd ℂ (x.val (reflConf U)))
    simp only [reflEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, reflConf_reflConf] at e
    calc ∫ U, starRingEnd ℂ (starRingEnd ℂ (y.val (reflConf U)) * x.val U) ∂D.μ
        = ∫ U, y.val (reflConf U) * starRingEnd ℂ (x.val U) ∂D.μ := by
          simp only [map_mul, Complex.conj_conj]
      _ = ∫ U, y.val U * starRingEnd ℂ (x.val (reflConf U)) ∂D.μ := e
      _ = _ := integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
  re_inner_nonneg x := by
    show 0 ≤ (osInner D x x).re
    have := D.positive x.val x.val.continuous x.2
    have e : osInner D x x = ∫ U, x.val U * starRingEnd ℂ (x.val (reflConf U)) ∂D.μ :=
      integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
    rw [e]
    exact this
  add_left x y z := by
    show osInner D (x + y) z = osInner D x z + osInner D y z
    unfold osInner
    rw [← integral_add (osInner_integrable D x z) (osInner_integrable D y z)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show starRingEnd ℂ ((x.val + y.val) (reflConf U)) * z.val U = _
    simp only [ContinuousMap.add_apply, map_add, add_mul]
  smul_left x y r := by
    show osInner D (r • x) y = starRingEnd ℂ r * osInner D x y
    unfold osInner
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show starRingEnd ℂ ((r • x.val) (reflConf U)) * y.val U = _
    simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, mul_assoc]

instance : SeminormedAddCommGroup (OSPre D) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ (OSPre D) := InnerProductSpace.ofCore (osCore D)

/-- **The OS Hilbert space** of the reflection-positive data `D`. -/
abbrev OSHilbert := UniformSpace.Completion (SeparationQuotient (OSPre D))

example : CompleteSpace (OSHilbert D) := inferInstance
example : InnerProductSpace ℂ (OSHilbert D) := inferInstance

/-- The OS vector of an observable. -/
def osVector (G : OSPre D) : OSHilbert D := ((SeparationQuotient.mk G : SeparationQuotient (OSPre D)) :
  UniformSpace.Completion (SeparationQuotient (OSPre D)))

theorem osVector_inner (G G' : OSPre D) :
    inner ℂ (osVector D G) (osVector D G') = osInner D G G' := by
  unfold osVector
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
  rfl

end OSSpace

section SolenoidOS

variable {L₀ : ℕ+} {h₀ : ℕ}

/-- **The OS data of every solenoid level.** -/
def solenoidOSData (hL₀ : (L₀ : ℕ) = 2 * h₀) (hh₀ : 0 < h₀) (β : ℕ → ℝ) (hβ : ∀ M, 0 ≤ β M)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m))}
    (hlim : ∀ m, Tendsto (fun j => (dyadicWilsonTower g L₀ β).readAt haar (φ j) m) atTop (𝓝 (ν m)))
    (m : ℕ) : OSData g (dyadicLen L₀ m) (dyadicHalf h₀ m) where
  μ := ν m
  prob := inferInstance
  invariant := solenoid_reflConf_invariant hL₀ hh₀ β haar hφ hlim m
  positive _ hG hloc := solenoid_reflection_positive hL₀ hh₀ β hβ haar hφ hlim m hG hloc

end SolenoidOS


end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.solenoidOSData
#print axioms Foundations.Substitutions.WilsonTick.osVector_inner
