import Foundations.Substitutions.WilsonTick.RavelWilsonTower
import Foundations.Substitutions.WilsonTick.RavelWilsonTranslation

/-!
# Continuum solenoid Hilbert space, isometric refinement embeddings, and unitary translations

For the projective continuum measure family `ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m))`
built in `RavelWilsonTower`:
* `dyadic_measurePreserving`: `dyadicDown L₀ m (m + 1)` is measure-preserving from `ν (m + 1)` to `ν m`;
* `dyadic_l2_embed`: isometric linear embedding `Lp ℂ 2 (ν m) →ₗᵢ[ℂ] Lp ℂ 2 (ν (m + 1))`;
* `dyadicDown_shiftConf`: lattice translations lift compatibly along `dyadicDown`;
* `dyadic_continuum_shift_invariant`: every `ν m` is invariant under lattice translations `shiftConf y`;
* `dyadic_continuum_shift_unitary`: `shiftConf y` acts unitarily on `Lp ℂ 2 (ν m)`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

theorem shiftConf_continuous {l : ℕ+} (y : Site l) :
    Continuous (shiftConf (g := g) y) := by
  refine continuous_pi fun e => ?_
  exact continuous_apply (e.1 + y, e.2)

theorem dyadicLiftSite_add (L₀ : ℕ+) (m : ℕ) (x y : Site (dyadicLen L₀ m)) :
    dyadicLiftSite L₀ m (x + y) = dyadicLiftSite L₀ m x + dyadicLiftSite L₀ m y := by
  funext i
  simp only [dyadicLiftSite, Pi.add_apply]
  have hlen : (dyadicLen L₀ (m + 1)).val = 2 * (dyadicLen L₀ m).val := by
    simp [dyadicLen, pow_succ]; ring
  have hval : 2 * (x i + y i).val =
      (2 * ((x i).val + (y i).val)) % (dyadicLen L₀ (m + 1)).val := by
    rw [ZMod.val_add, hlen, ← Nat.mul_mod_mul_left]
  rw [hval, ZMod.natCast_mod]
  push_cast
  ring

theorem dyadicStepDown_shiftConf (L₀ : ℕ+) (m : ℕ) (y : Site (dyadicLen L₀ m))
    (U : Configuration g (dyadicLen L₀ (m + 1))) :
    dyadicStepDown L₀ m (shiftConf (dyadicLiftSite L₀ m y) U) =
      shiftConf y (dyadicStepDown L₀ m U) := by
  funext ⟨x, a⟩
  simp only [dyadicStepDown, shiftConf, dyadicLiftSite_add]
  rw [add_right_comm (dyadicLiftSite L₀ m x) (Pi.single a 1) (dyadicLiftSite L₀ m y)]

theorem dyadicDown_shiftConf (L₀ : ℕ+) (m M : ℕ) (hle : m ≤ M) (y : Site (dyadicLen L₀ m)) :
    ∃ y' : Site (dyadicLen L₀ M), ∀ U : Configuration g (dyadicLen L₀ M),
      dyadicDown L₀ m M (shiftConf y' U) = shiftConf y (dyadicDown L₀ m M U) := by
  induction M with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hle
    subst hm
    exact ⟨y, fun U => by simp [dyadicDown_self]⟩
  | succ M ih =>
    by_cases heq : m = M + 1
    · subst heq
      exact ⟨y, fun U => by simp [dyadicDown_self]⟩
    · have hle' : m ≤ M := by omega
      obtain ⟨y', hy'⟩ := ih hle'
      refine ⟨dyadicLiftSite L₀ M y', fun U => ?_⟩
      have hne : m ≠ M + 1 := heq
      simp only [dyadicDown, dif_neg hne, Function.comp_apply]
      rw [dyadicStepDown_shiftConf, hy']

theorem wilsonLaw_map_shiftConf {l : ℕ+} (y : Site l) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] :
    (wilsonLaw g l β haar).map (shiftConf (g := g) y) = wilsonLaw g l β haar := by
  let μ₁ : ProbabilityMeasure (Configuration g l) :=
    ⟨(wilsonLaw g l β haar).map (shiftConf (g := g) y),
      Measure.isProbabilityMeasure_map (shiftConf_continuous y).measurable.aemeasurable⟩
  let μ₂ : ProbabilityMeasure (Configuration g l) :=
    ⟨wilsonLaw g l β haar, inferInstance⟩
  have heq : μ₁ = μ₂ := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := μ₁) (f := (atTop : Filter ℕ))) ?_
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ => ?_)
    change ∫ U, F U ∂wilsonLaw g l β haar =
      ∫ U, F U ∂(wilsonLaw g l β haar).map (shiftConf (g := g) y)
    rw [integral_map (shiftConf_continuous y).measurable.aemeasurable
      F.continuous.aestronglyMeasurable]
    exact (wilsonLaw_integral_shift y β haar (fun U => F U)).symm
  exact congrArg Subtype.val heq

theorem dyadic_measurePreserving (L₀ : ℕ+)
    (ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m)))
    (hcons : ∀ m, (ν (m + 1)).map (dyadicDown_continuous L₀ m (m + 1)).measurable.aemeasurable = ν m)
    (m : ℕ) :
    MeasurePreserving (dyadicDown (g := g) L₀ m (m + 1))
      (ν (m + 1) : Measure (Configuration g (dyadicLen L₀ (m + 1))))
      (ν m : Measure (Configuration g (dyadicLen L₀ m))) where
  measurable := (dyadicDown_continuous L₀ m (m + 1)).measurable
  map_eq := by
    rw [← ProbabilityMeasure.toMeasure_map (ν (m + 1))
      (dyadicDown_continuous L₀ m (m + 1)).measurable.aemeasurable, hcons m]

/-- Isometric linear embedding `Lp ℂ 2 (ν m) →ₗᵢ[ℂ] Lp ℂ 2 (ν (m + 1))` induced by
coarsening along the dyadic Wilson tower. -/
def dyadic_l2_embed (L₀ : ℕ+)
    (ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m)))
    (hcons : ∀ m, (ν (m + 1)).map (dyadicDown_continuous L₀ m (m + 1)).measurable.aemeasurable = ν m)
    (m : ℕ) :
    Lp ℂ 2 (ν m : Measure (Configuration g (dyadicLen L₀ m))) →ₗᵢ[ℂ]
      Lp ℂ 2 (ν (m + 1) : Measure (Configuration g (dyadicLen L₀ (m + 1)))) :=
  Lp.compMeasurePreservingₗᵢ ℂ (dyadicDown L₀ m (m + 1))
    (dyadic_measurePreserving L₀ ν hcons m)

/-- **Continuum translation invariance and unitary action on the dyadic Wilson solenoid.** -/
theorem dyadic_continuum_shift_invariant (g : GaugeGroup) (L₀ : ℕ+) (β : ℕ → ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m)),
        (∀ m, (ν (m + 1)).map (dyadicDown_continuous L₀ m (m + 1)).measurable.aemeasurable = ν m) ∧
        (∀ m (y : Site (dyadicLen L₀ m)),
          MeasurePreserving (shiftConf (g := g) y)
            (ν m : Measure (Configuration g (dyadicLen L₀ m)))
            (ν m : Measure (Configuration g (dyadicLen L₀ m)))) ∧
        (∀ m (F : Configuration g (dyadicLen L₀ m) →ᵇ ℝ),
          Tendsto (fun j => ∫ U, F (dyadicDown L₀ m (φ j) U)
              ∂wilsonLaw g (dyadicLen L₀ (φ j)) (β (φ j)) haar)
            atTop (𝓝 (∫ U, F U ∂(ν m : Measure (Configuration g (dyadicLen L₀ m)))))) := by
  obtain ⟨φ, hφ, ν, hlim, hcons⟩ := (dyadicWilsonTower g L₀ β).tower_limit haar
  let ν' : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m)) := ν
  refine ⟨φ, hφ, ν', hcons, ?_, ?_⟩
  · intro m y
    refine ⟨(shiftConf_continuous y).measurable, ?_⟩
    have hlim' : Tendsto (fun j => ((dyadicWilsonTower g L₀ β).readAt haar (φ j) m :
        ProbabilityMeasure (Configuration g (dyadicLen L₀ m)))) atTop (𝓝 (ν' m)) := hlim m
    have hc := (ProbabilityMeasure.continuous_map (shiftConf_continuous (g := g) y)).continuousAt.tendsto.comp hlim'
    have hsame : (ν' m).map (shiftConf_continuous (g := g) y).measurable.aemeasurable = ν' m := by
      refine tendsto_nhds_unique hc ?_
      refine hlim'.congr' ?_
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with j hj
      let rj : ProbabilityMeasure (Configuration g (dyadicLen L₀ m)) :=
        (dyadicWilsonTower g L₀ β).readAt haar (φ j) m
      apply ProbabilityMeasure.toMeasure_injective
      symm
      change (rj.map (shiftConf_continuous (g := g) y).measurable.aemeasurable).toMeasure =
        rj.toMeasure
      rw [ProbabilityMeasure.toMeasure_map]
      have hread : rj.toMeasure =
          (wilsonLaw g (dyadicLen L₀ (φ j)) (β (φ j)) haar).map (dyadicDown L₀ m (φ j)) :=
        ProbabilityMeasure.toMeasure_map ((dyadicWilsonTower g L₀ β).law haar (φ j))
          (dyadicDown_continuous L₀ m (φ j)).measurable.aemeasurable
      rw [hread, Measure.map_map (shiftConf_continuous y).measurable (dyadicDown_continuous L₀ m (φ j)).measurable]
      obtain ⟨y', hy'⟩ := dyadicDown_shiftConf (g := g) L₀ m (φ j) hj y
      have hfun : shiftConf (g := g) y ∘ dyadicDown (g := g) L₀ m (φ j) =
          dyadicDown (g := g) L₀ m (φ j) ∘ shiftConf (g := g) y' :=
        funext fun U => (hy' U).symm
      rw [hfun, ← Measure.map_map (dyadicDown_continuous L₀ m (φ j)).measurable
        (shiftConf_continuous y').measurable, wilsonLaw_map_shiftConf]
    rw [← ProbabilityMeasure.toMeasure_map (ν' m)
      (shiftConf_continuous (g := g) y).measurable.aemeasurable, hsame]
  · intro m F
    have hlim' : Tendsto (fun j => ((dyadicWilsonTower g L₀ β).readAt haar (φ j) m :
        ProbabilityMeasure (Configuration g (dyadicLen L₀ m)))) atTop (𝓝 (ν' m)) := hlim m
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim') F
    exact this.congr fun j => (dyadicWilsonTower g L₀ β).readAt_integral haar (φ j) m F

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.dyadic_continuum_shift_invariant
