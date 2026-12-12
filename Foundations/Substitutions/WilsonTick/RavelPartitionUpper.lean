import Foundations.Substitutions.WilsonTick.RavelPrivateLinks
import Foundations.Substitutions.WilsonTick.RavelLatticeReflection

/-!
# Upper bound on the Wilson partition function by the single-group integral

Keep only the temporal plaquettes based at even times. Each has a private link, its top edge at the
next (odd) time, shared with no other kept plaquette. Dropping the other (nonnegative) plaquette
energies and integrating the private links out (`lintegral_private_product`) gives

  `∫⁻ e^{-β S} d Haar ≤ z(β) ^ |P|`,   `z(β) = ∫⁻ e^{-β (1 - Re tr W / m)} d Haar(W)`.

This is step 2 toward the equipartition lower bound on the energy.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

/-- The single-group integral. -/
def zSingle (g : GaugeGroup) (β : ℝ) (haar : Measure g.image) : ℝ≥0∞ :=
  ∫⁻ W, ENNReal.ofReal (Real.exp (-β * (1 - (gmat W).trace.re / ((g.n + 1 : ℕ) : ℝ)))) ∂haar

/-- The temporal direction for a spatial axis. -/
def tempDir (i : {i : Axis // i ≠ timeAxis}) : Directions :=
  ⟨(i.1, timeAxis), Fin.lt_last_iff_ne_last.mpr i.2⟩

/-- Kept plaquettes: even-time sites × spatial axes. -/
abbrev KeptP (l : ℕ+) := {x : Site l // Even (siteTime x)} × {i : Axis // i ≠ timeAxis}

/-- The private link of a kept plaquette: its top edge. -/
def privLink (p : KeptP l) : Site l × Axis := (p.1.1 + Pi.single timeAxis 1, p.2.1)

theorem privLink_injective : Function.Injective (privLink (l := l)) := by
  rintro ⟨⟨x, hx⟩, ⟨i, hi⟩⟩ ⟨⟨y, hy⟩, ⟨j, hj⟩⟩ h
  simp only [privLink, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have := add_right_cancel h1
  subst this
  rfl

theorem plaquette_update_of_ne {U : Configuration g l} {x : Site l} {i j : Axis}
    {e : Site l × Axis} (v : g.image) (h1 : e ≠ (x, i)) (h2 : e ≠ (x + Pi.single i 1, j))
    (h3 : e ≠ (x + Pi.single j 1, i)) (h4 : e ≠ (x, j)) :
    plaquette (Function.update U e v) x i j = plaquette U x i j := by
  simp only [plaquette, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
    Function.update_of_ne h3.symm, Function.update_of_ne h4.symm]

variable (hl : Even (l : ℕ))

include hl in
theorem siteTime_privLink (p : KeptP l) : siteTime (privLink p).1 = siteTime p.1.1 + 1 := by
  have hlt := siteTime_lt p.1.1
  have he := p.1.2
  have hodd : siteTime p.1.1 + 1 < l := by
    obtain ⟨k, hk⟩ := he; obtain ⟨k', hk'⟩ := hl; omega
  simp only [privLink]
  rw [siteTime_add_time, Nat.mod_eq_of_lt hodd]

include hl in
/-- The private link of `q` is not a link of the kept plaquette `p ≠ q`. -/
theorem privLink_not_mem {p q : KeptP l} (hqp : q ≠ p) :
    privLink q ≠ (p.1.1, p.2.1) ∧
    privLink q ≠ (p.1.1 + Pi.single p.2.1 1, timeAxis) ∧
    privLink q ≠ (p.1.1 + Pi.single timeAxis 1, p.2.1) ∧
    privLink q ≠ (p.1.1, timeAxis) := by
  have hq := siteTime_privLink hl q
  have hpe := p.1.2
  have hqe := q.1.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun e => siteTime e.1) h
    simp only at this
    rw [hq] at this
    obtain ⟨a, ha⟩ := hpe; obtain ⟨b, hb⟩ := hqe; omega
  · exact q.2.2 (congrArg Prod.snd h)
  · apply hqp
    have h' : privLink q = privLink p := h
    exact privLink_injective h'
  · exact q.2.2 (congrArg Prod.snd h)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The factor of a kept plaquette. -/
def keptFactor (β : ℝ) (p : KeptP l) (U : Configuration g l) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * plaqEnergy p.1.1 (tempDir p.2) U))

theorem keptFactor_measurable (β : ℝ) (p : KeptP l) : Measurable (keptFactor (g := g) β p) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (plaqEnergy_continuous _ _))).measurable

include hl in
theorem keptFactor_local (β : ℝ) (p q : KeptP l) (hqp : q ≠ p) (U : Configuration g l)
    (v : g.image) : keptFactor β p (Function.update U (privLink q) v) = keptFactor β p U := by
  obtain ⟨h1, h2, h3, h4⟩ := privLink_not_mem hl hqp
  unfold keptFactor plaqEnergy
  simp only [tempDir]
  rw [plaquette_update_of_ne v h1 h2 h3 h4]

include hl in
theorem keptFactor_private (β : ℝ) (p : KeptP l) (U : Configuration g l) :
    ∫⁻ v, keptFactor β p (Function.update U (privLink p) v) ∂haar = zSingle g β haar := by
  have := compact_haar_rightInvariant haar
  have := compact_haar_invInvariant haar
  obtain ⟨⟨x, hx⟩, ⟨i, hi⟩⟩ := p
  have ht : siteTime (privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l)).1 = siteTime x + 1 :=
    siteTime_privLink hl _
  have n1 : privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l) ≠ (x, i) := fun h => by
    have h' : siteTime (privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l)).1 = siteTime x :=
      congrArg (fun e : Site l × Axis => siteTime e.1) h
    omega
  have n2 : privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l) ≠ (x + Pi.single i 1, timeAxis) :=
    fun h => hi (congrArg Prod.snd h)
  have n4 : privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l) ≠ (x, timeAxis) :=
    fun h => hi (congrArg Prod.snd h)
  set e := privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l) with he
  have hval : ∀ v : g.image, plaquette (Function.update U e v) x i timeAxis =
      (U (x, i) * U (x + Pi.single i 1, timeAxis)) * v⁻¹ * (U (x, timeAxis))⁻¹ := fun v => by
    simp only [plaquette]
    rw [Function.update_of_ne n1.symm, Function.update_of_ne n2.symm,
      Function.update_of_ne n4.symm, show (x + Pi.single timeAxis 1, i) = e from rfl,
      Function.update_self]
    group
  set φ : g.image → ℝ≥0∞ := fun W =>
    ENNReal.ofReal (Real.exp (-β * (1 - (gmat W).trace.re / ((g.n + 1 : ℕ) : ℝ))))
  have hφ : Measurable φ := by
    have hm : Continuous fun A : g.image => gmat A := continuous_subtype_val.comp continuous_subtype_val
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub ((Complex.continuous_re.comp hm.matrix_trace).div_const _)))).measurable
  have hF : ∀ v, keptFactor β (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : KeptP l) (Function.update U e v) =
      φ ((U (x, i) * U (x + Pi.single i 1, timeAxis)) * v⁻¹ * (U (x, timeAxis))⁻¹) := fun v => by
    unfold keptFactor plaqEnergy
    simp only [tempDir, φ]
    rw [hval v]
  simp_rw [hF]
  set A := U (x, i) * U (x + Pi.single i 1, timeAxis)
  set C := (U (x, timeAxis))⁻¹
  have hmp : MeasurePreserving (fun v : g.image => A * v⁻¹ * C) haar haar :=
    (measurePreserving_mul_right haar C).comp
      ((measurePreserving_mul_left haar A).comp (Measure.measurePreserving_inv haar))
  exact hmp.lintegral_comp hφ

include hl in
/-- **The partition function is at most a power of the single-group integral.** -/
theorem wilsonPartition_lintegral_le (β : ℝ) (hβ : 0 ≤ β) :
    ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) ∂(Measure.pi fun _ : Site l × Axis => haar) ≤
      zSingle g β haar ^ Fintype.card (KeptP l) := by
  classical
  rw [← lintegral_private_product haar privLink privLink_injective (keptFactor (g := g) β)
    (keptFactor_measurable β) (fun p q hqp U v => keptFactor_local hl β p q hqp U v)
    (zSingle g β haar) (fun p U => keptFactor_private hl haar β p U)]
  refine lintegral_mono fun U => ?_
  -- product of kept factors = exp of minus the kept energy
  have hprod : ∏ p : KeptP l, keptFactor β p U =
      ENNReal.ofReal (Real.exp (-β * ∑ p : KeptP l, plaqEnergy p.1.1 (tempDir p.2) U)) := by
    simp only [keptFactor]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.mul_sum]
  rw [hprod]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  -- the kept energy is part of the total energy
  have hinj : Function.Injective fun p : KeptP l => (p.1.1, tempDir p.2) := by
    rintro ⟨⟨x, hx⟩, ⟨i, hi⟩⟩ ⟨⟨y, hy⟩, ⟨j, hj⟩⟩ h
    simp only [Prod.mk.injEq, tempDir, Subtype.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, -⟩ := h2
    rfl
  calc ∑ p : KeptP l, plaqEnergy p.1.1 (tempDir p.2) U
      = ∑ q ∈ Finset.univ.image (fun p : KeptP l => (p.1.1, tempDir p.2)), plaqEnergy q.1 q.2 U := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ ∑ q : Site l × Directions, plaqEnergy q.1 q.2 U :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun q _ _ => plaqEnergy_nonneg _ _ _
    _ = wilsonEnergy U := rfl

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilsonPartition_lintegral_le
