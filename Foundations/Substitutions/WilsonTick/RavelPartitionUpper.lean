import Foundations.Substitutions.WilsonTick.RavelPrivateLinks
import Foundations.Substitutions.WilsonTick.RavelLatticeReflection

/-!
# Upper bounds on the Wilson partition function by temporal plaquettes

An ordered sweep integrates the top link of each selected temporal plaquette.
Every forward time slice is swept before the slice below it. The sweep keeps
all temporal plaquettes whose top link does not wrap around the time boundary.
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

/-- Temporal plaquettes based at sites satisfying `P`. -/
abbrev TemporalP (l : ℕ+) (P : Site l → Prop) :=
  {x : Site l // P x} × {i : Axis // i ≠ timeAxis}

/-- The even-slice selection used in the original estimate. -/
abbrev KeptP (l : ℕ+) := TemporalP l (fun x => Even (siteTime x))

/-- The complete forward time sweep, ending before the wrapping faces. -/
abbrev ForwardTemporalP (l : ℕ+) := TemporalP l (fun x => siteTime x + 1 < l)

variable {P : Site l → Prop}

/-- The private link of a kept plaquette: its top edge. -/
def privLink (p : TemporalP l P) : Site l × Axis := (p.1.1 + Pi.single timeAxis 1, p.2.1)

theorem privLink_injective : Function.Injective (privLink (l := l) (P := P)) := by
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

variable (hforward : ∀ x, P x → siteTime x + 1 < l)

include hforward in
theorem siteTime_privLink (p : TemporalP l P) : siteTime (privLink p).1 = siteTime p.1.1 + 1 := by
  simp only [privLink]
  rw [siteTime_add_time, Nat.mod_eq_of_lt (hforward _ p.1.2)]

include hforward in
/-- Once the forward slices have been integrated, the top link of the next
face is private among the other retained faces. -/
theorem privLink_not_mem {p q : TemporalP l P} (hqp : q ≠ p)
    (horder : siteTime p.1.1 ≤ siteTime q.1.1) :
    privLink q ≠ (p.1.1, p.2.1) ∧
    privLink q ≠ (p.1.1 + Pi.single p.2.1 1, timeAxis) ∧
    privLink q ≠ (p.1.1 + Pi.single timeAxis 1, p.2.1) ∧
    privLink q ≠ (p.1.1, timeAxis) := by
  have hq := siteTime_privLink hforward q
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := congrArg (fun e => siteTime e.1) h
    simp only at e
    rw [hq] at e
    omega
  · exact q.2.2 (congrArg Prod.snd h)
  · apply hqp
    have h' : privLink q = privLink p := h
    exact privLink_injective h'
  · exact q.2.2 (congrArg Prod.snd h)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The factor of a kept plaquette. -/
def keptFactor (β : ℝ) (p : TemporalP l P) (U : Configuration g l) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * plaqEnergy p.1.1 (tempDir p.2) U))

theorem keptFactor_measurable (β : ℝ) (p : TemporalP l P) : Measurable (keptFactor (g := g) β p) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (plaqEnergy_continuous _ _))).measurable

include hforward in
theorem keptFactor_local (β : ℝ) (p q : TemporalP l P) (hqp : q ≠ p) (horder : siteTime p.1.1 ≤ siteTime q.1.1) (U : Configuration g l)
    (v : g.image) : keptFactor β p (Function.update U (privLink q) v) = keptFactor β p U := by
  obtain ⟨h1, h2, h3, h4⟩ := privLink_not_mem hforward hqp horder
  unfold keptFactor plaqEnergy
  simp only [tempDir]
  rw [plaquette_update_of_ne v h1 h2 h3 h4]

include hforward in
theorem keptFactor_private (β : ℝ) (p : TemporalP l P) (U : Configuration g l) :
    ∫⁻ v, keptFactor β p (Function.update U (privLink p) v) ∂haar = zSingle g β haar := by
  have := compact_haar_rightInvariant haar
  have := compact_haar_invInvariant haar
  obtain ⟨⟨x, hx⟩, ⟨i, hi⟩⟩ := p
  have ht : siteTime (privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P)).1 = siteTime x + 1 :=
    siteTime_privLink hforward _
  have n1 : privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P) ≠ (x, i) := fun h => by
    have h' : siteTime (privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P)).1 = siteTime x :=
      congrArg (fun e : Site l × Axis => siteTime e.1) h
    omega
  have n2 : privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P) ≠ (x + Pi.single i 1, timeAxis) :=
    fun h => hi (congrArg Prod.snd h)
  have n4 : privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P) ≠ (x, timeAxis) :=
    fun h => hi (congrArg Prod.snd h)
  set e := privLink (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P) with he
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
  have hF : ∀ v, keptFactor β (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : TemporalP l P) (Function.update U e v) =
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

include hforward in
/-- **The partition function is at most a power of the single-group integral.** -/
theorem wilsonPartition_temporal_lintegral_le [DecidablePred P] (β : ℝ) (hβ : 0 ≤ β) :
    ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) ∂(Measure.pi fun _ : Site l × Axis => haar) ≤
      zSingle g β haar ^ Fintype.card (TemporalP l P) := by
  classical
  rw [← lintegral_ordered_private_product haar privLink privLink_injective
    (fun p : TemporalP l P => siteTime p.1.1) (keptFactor (g := g) β)
    (keptFactor_measurable β)
    (fun p q hqp horder U v => keptFactor_local hforward β p q hqp horder U v)
    (zSingle g β haar) (fun p U => keptFactor_private hforward haar β p U)]
  refine lintegral_mono fun U => ?_
  -- product of kept factors = exp of minus the kept energy
  have hprod : ∏ p : TemporalP l P, keptFactor β p U =
      ENNReal.ofReal (Real.exp (-β * ∑ p : TemporalP l P, plaqEnergy p.1.1 (tempDir p.2) U)) := by
    simp only [keptFactor]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.mul_sum]
  rw [hprod]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  -- the kept energy is part of the total energy
  have hinj : Function.Injective fun p : TemporalP l P => (p.1.1, tempDir p.2) := by
    rintro ⟨⟨x, hx⟩, ⟨i, hi⟩⟩ ⟨⟨y, hy⟩, ⟨j, hj⟩⟩ h
    simp only [Prod.mk.injEq, tempDir, Subtype.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, -⟩ := h2
    rfl
  calc ∑ p : TemporalP l P, plaqEnergy p.1.1 (tempDir p.2) U
      = ∑ q ∈ Finset.univ.image (fun p : TemporalP l P => (p.1.1, tempDir p.2)), plaqEnergy q.1 q.2 U := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ ∑ q : Site l × Directions, plaqEnergy q.1 q.2 U :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun q _ _ => plaqEnergy_nonneg _ _ _
    _ = wilsonEnergy U := rfl

/-- The original even-slice bound is a specialization of the ordered sweep. -/
theorem wilsonPartition_lintegral_le (hl : Even (l : ℕ)) (β : ℝ) (hβ : 0 ≤ β) :
    ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) ∂(Measure.pi fun _ : Site l × Axis => haar) ≤
      zSingle g β haar ^ Fintype.card (KeptP l) := by
  refine wilsonPartition_temporal_lintegral_le (P := fun x => Even (siteTime x))
    (fun x hx => ?_) haar β hβ
  have hlt := siteTime_lt x
  obtain ⟨k, hk⟩ := hx
  obtain ⟨k', hk'⟩ := hl
  omega

/-- Sites of the forward sweep have independent spatial coordinates and
one of the first `l - 1` time values. -/
def forwardSitesEquiv (l : ℕ+) :
    {x : Site l // siteTime x + 1 < l} ≃ ((SpaceAxis → ZMod l.val) × Fin (l.val - 1)) where
  toFun x := (fun i => x.1 i.castSucc, ⟨siteTime x.1, by have := x.2; omega⟩)
  invFun z := ⟨@Fin.snoc 3 (fun _ => ZMod l.val) z.1 (z.2.val : ZMod l.val), by
    have ht := z.2.isLt
    have ht' : z.2.val < l.val := by omega
    change (@Fin.snoc 3 (fun _ => ZMod l.val) z.1 (z.2.val : ZMod l.val) (Fin.last 3)).val + 1 < l
    rw [Fin.snoc_last, ZMod.val_natCast_of_lt ht']
    omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change @Fin.snoc 3 (fun _ => ZMod l.val) (fun j : SpaceAxis => x.1 j.castSucc)
        ((siteTime x.1 : ℕ) : ZMod l.val) (Fin.last 3) = x.1 (Fin.last 3)
      rw [Fin.snoc_last]
      exact ZMod.natCast_zmod_val _
    · simp [Fin.snoc_castSucc]
  right_inv z := by
    apply Prod.ext
    · funext i
      simp [Fin.snoc_castSucc]
    · apply Fin.ext
      change (@Fin.snoc 3 (fun _ => ZMod l.val) z.1 (z.2.val : ZMod l.val) (Fin.last 3)).val = z.2.val
      rw [Fin.snoc_last, ZMod.val_natCast_of_lt (by have := z.2.isLt; omega)]

theorem forwardTemporal_card (l : ℕ+) :
    Fintype.card (ForwardTemporalP l) = 3 * (l.val - 1) * l.val ^ 3 := by
  rw [show Fintype.card (ForwardTemporalP l) =
      Fintype.card {x : Site l // siteTime x + 1 < l} *
        Fintype.card {i : Axis // i ≠ timeAxis} from Fintype.card_prod _ _]
  rw [Fintype.card_congr (forwardSitesEquiv l), Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have h : Fintype.card {i : Axis // i ≠ timeAxis} = 3 := by
    change Fintype.card {i : Fin 4 // ¬ i = Fin.last 3} = 3
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  rw [h]
  ring

/-- Choose all nonwrapping temporal plaquettes in the ordered estimate. -/
theorem wilsonPartition_forward_lintegral_le (β : ℝ) (hβ : 0 ≤ β) :
    ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) ∂(Measure.pi fun _ : Site l × Axis => haar) ≤
      zSingle g β haar ^ (3 * (l.val - 1) * l.val ^ 3) := by
  rw [← forwardTemporal_card l]
  exact wilsonPartition_temporal_lintegral_le (P := fun x => siteTime x + 1 < l)
    (fun _ hx => hx) haar β hβ

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilsonPartition_lintegral_le
#print axioms Foundations.Substitutions.WilsonTick.wilsonPartition_forward_lintegral_le
