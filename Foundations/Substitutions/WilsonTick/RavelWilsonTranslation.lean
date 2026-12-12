import Foundations.Substitutions.WilsonTick.RavelWilsonDecoupling

/-!
# Translation invariance and the per-plaquette energy bound

* `wilsonLaw_integral_shift`: the Wilson law is invariant under lattice translations;
* `plaqEnergy_expect_le`: every single plaquette has expected energy at most the total expected
  energy divided by the number of sites.

With `wilson_energy_le` this bounds the energy of each individual plaquette by `O(log β / β)`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter

noncomputable section

variable {g : GaugeGroup}

/-- Lattice translation of a configuration by `y`. -/
def shiftConf {l : ℕ+} (y : Site l) (U : Configuration g l) : Configuration g l :=
  fun e => U (e.1 + y, e.2)

theorem plaquette_shift {l : ℕ+} (y : Site l) (U : Configuration g l) (z : Site l) (i j : Axis) :
    plaquette (shiftConf y U) z i j = plaquette U (z + y) i j := by
  simp only [plaquette, shiftConf, add_right_comm]

theorem wilsonEnergy_shift {l : ℕ+} (y : Site l) (U : Configuration g l) :
    wilsonEnergy (shiftConf y U) = wilsonEnergy U := by
  unfold wilsonEnergy
  simp only [plaquette_shift]
  exact Fintype.sum_equiv ((Equiv.addRight y).prodCongr (Equiv.refl _)) _ _ fun p => rfl

/-- The reindexing of links by a translation. -/
private def shiftLinks {l : ℕ+} (y : Site l) : (Site l × Axis) ≃ (Site l × Axis) :=
  ((Equiv.addRight y).prodCongr (Equiv.refl Axis)).symm

private lemma shiftConf_eq {l : ℕ+} (y : Site l) (U : Site l × Axis → g.image) :
    (MeasurableEquiv.arrowCongr' (shiftLinks y) (MeasurableEquiv.refl g.image)) U =
      shiftConf y U := rfl

theorem prior_shift {l : ℕ+} (y : Site l) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    MeasurePreserving (MeasurableEquiv.arrowCongr' (shiftLinks y) (MeasurableEquiv.refl g.image))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : Site l × Axis => haar) :=
  measurePreserving_arrowCongr' _ _ _ _ fun _ => MeasurePreserving.id _

/-- **Translation invariance of the Wilson law.** -/
theorem wilsonLaw_integral_shift {l : ℕ+} (y : Site l) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℝ) :
    ∫ U, F (shiftConf y U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  rw [integral_wilsonLaw, integral_wilsonLaw]
  have hpres := prior_shift (g := g) y haar
  set G : Configuration g l → ℝ :=
    fun V => Real.exp (-β * wilsonEnergy V) / wilsonPartition l β haar * F V
  have hG : (fun U : Configuration g l =>
      Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * F (shiftConf y U)) =
      fun U => G ((MeasurableEquiv.arrowCongr' (shiftLinks y) (MeasurableEquiv.refl g.image)) U) := by
    funext U
    rw [shiftConf_eq]
    simp only [G, wilsonEnergy_shift]
  rw [hG]
  exact hpres.integral_comp' G

/-- The Wilson energy of a single plaquette. -/
def plaqEnergy {l : ℕ+} (x : Site l) (d : Directions) (U : Configuration g l) : ℝ :=
  1 - ((plaquette U x d.val.1 d.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

theorem plaqEnergy_continuous {l : ℕ+} (x : Site l) (d : Directions) :
    Continuous (plaqEnergy (g := g) x d) := by
  unfold plaqEnergy
  have hm : Continuous fun A : g.image => ((A : UnitaryRepresentation g.n)).val :=
    continuous_subtype_val.comp continuous_subtype_val
  exact continuous_const.sub ((Complex.continuous_re.comp
    ((hm.comp (plaquette_continuous _ _ _)).matrix_trace)).div_const _)

theorem plaqEnergy_nonneg {l : ℕ+} (x : Site l) (d : Directions) (U : Configuration g l) :
    0 ≤ plaqEnergy x d U := by
  unfold plaqEnergy
  have hb := plaqTrace_norm_le (g := g) d x U
  have hm : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [sub_nonneg, div_le_one hm]
  calc ((plaquette U x d.val.1 d.val.2).val.val.trace).re
      ≤ ‖((plaquette U x d.val.1 d.val.2).val.val.trace)‖ := Complex.re_le_norm _
    _ ≤ (g.n : ℝ) + 1 := hb
    _ = ((g.n + 1 : ℕ) : ℝ) := by push_cast; ring

theorem wilsonEnergy_eq_sum {l : ℕ+} (U : Configuration g l) :
    wilsonEnergy U = ∑ p : Site l × Directions, plaqEnergy p.1 p.2 U := rfl

/-- **Per-plaquette energy.** Every plaquette has expected energy at most the total expected
energy divided by the number of sites. -/
theorem plaqEnergy_expect_le {l : ℕ+} (x : Site l) (d : Directions) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ∫ U, plaqEnergy x d U ∂wilsonLaw g l β haar ≤
      (∫ U, wilsonEnergy U ∂wilsonLaw g l β haar) / Fintype.card (Site l) := by
  set μ := wilsonLaw g l β haar
  have hint : ∀ x d, Integrable (plaqEnergy (g := g) (l := l) x d) μ := fun x d =>
    (plaqEnergy_continuous x d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- every site has the same expected plaquette energy
  have hsame : ∀ y, ∫ U, plaqEnergy y d U ∂μ = ∫ U, plaqEnergy 0 d U ∂μ := by
    intro y
    have : ∀ U : Configuration g l, plaqEnergy y d U = plaqEnergy 0 d (shiftConf y U) := by
      intro U; simp only [plaqEnergy, plaquette_shift, zero_add]
    simp_rw [this]
    exact wilsonLaw_integral_shift y β haar _
  have hsum : ∫ U, wilsonEnergy U ∂μ =
      ∑ p : Site l × Directions, ∫ U, plaqEnergy p.1 p.2 U ∂μ := by
    simp_rw [wilsonEnergy_eq_sum]
    exact integral_finset_sum _ fun p _ => hint p.1 p.2
  have hge : (Fintype.card (Site l) : ℝ) * ∫ U, plaqEnergy 0 d U ∂μ ≤ ∫ U, wilsonEnergy U ∂μ := by
    rw [hsum, Fintype.sum_prod_type]
    calc (Fintype.card (Site l) : ℝ) * ∫ U, plaqEnergy 0 d U ∂μ
        = ∑ y : Site l, ∫ U, plaqEnergy y d U ∂μ := by
          simp [hsame, Finset.sum_const, Finset.card_univ]
      _ ≤ ∑ y : Site l, ∑ d' : Directions, ∫ U, plaqEnergy y d' U ∂μ :=
          Finset.sum_le_sum fun y _ => Finset.single_le_sum
            (f := fun d' => ∫ U, plaqEnergy y d' U ∂μ)
            (fun d' _ => integral_nonneg fun U => plaqEnergy_nonneg y d' U) (Finset.mem_univ d)
  have hcard : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  rw [hsame x, le_div_iff₀ hcard, mul_comm]
  exact hge

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.plaqEnergy_expect_le
