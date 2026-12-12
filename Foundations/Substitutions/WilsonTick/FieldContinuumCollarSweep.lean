import Foundations.Substitutions.WilsonTick.FieldContinuumStapleOverlap
import Foundations.Substitutions.WilsonTick.FieldContinuumAnchorTransport
import Foundations.Substitutions.WilsonTick.Equipart
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.WithDensity

/-! Composition of common heat-bath draws on the exposed links of a
Wilson collar. Each draw is allowed to depend on all the current
exterior data. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory BigOperators Matrix.Norms.Frobenius
noncomputable section

section Sweep

variable {X Y O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O]

/-- Compose the common refresh kernels in their specified order. -/
def collarSweep (K : ℕ → Kernel (X × Y) (X × Y)) (seed : Measure (X × Y)) :
    ℕ → Measure (X × Y)
  | 0 => seed
  | j+1 => K j ∘ₘ collarSweep K seed j

private theorem collar_refresh_marginal_left
    {u : Measure X} {π : Measure (X × Y)} {K : Kernel (X × Y) (X × Y)} {P : Kernel X X}
    (old : π.map Prod.fst ≤ u) (stationary : P ∘ₘ u = u)
    (bound : ∀ z : X × Y, (K z).map Prod.fst ≤ P z.1) :
    (K ∘ₘ π).map Prod.fst ≤ u := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.map_apply measurable_fst hE,
    Measure.bind_apply (measurable_fst hE) K.aemeasurable]
  have point (z : X × Y) : K z (Prod.fst ⁻¹' E) ≤ P z.1 E := by
    rw [← Measure.map_apply measurable_fst hE]
    exact bound z E
  calc
    _ ≤ ∫⁻ z, P z.1 E ∂π := lintegral_mono point
    _ = ∫⁻ x, P x E ∂π.map Prod.fst := by
      rw [lintegral_map (P.measurable_coe hE) measurable_fst]
    _ ≤ ∫⁻ x, P x E ∂u := lintegral_mono' old le_rfl
    _ = u E := by rw [← Measure.bind_apply hE P.aemeasurable,stationary]

private theorem collar_refresh_marginal_right
    {v : Measure Y} {π : Measure (X × Y)} {K : Kernel (X × Y) (X × Y)} {Q : Kernel Y Y}
    (old : π.map Prod.snd ≤ v) (stationary : Q ∘ₘ v = v)
    (bound : ∀ z : X × Y, (K z).map Prod.snd ≤ Q z.2) :
    (K ∘ₘ π).map Prod.snd ≤ v := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.map_apply measurable_snd hE,
    Measure.bind_apply (measurable_snd hE) K.aemeasurable]
  have point (z : X × Y) : K z (Prod.snd ⁻¹' E) ≤ Q z.2 E := by
    rw [← Measure.map_apply measurable_snd hE]
    exact bound z E
  calc
    _ ≤ ∫⁻ z, Q z.2 E ∂π := lintegral_mono point
    _ = ∫⁻ y, Q y E ∂π.map Prod.snd := by
      rw [lintegral_map (Q.measurable_coe hE) measurable_snd]
    _ ≤ ∫⁻ y, Q y E ∂v := lintegral_mono' old le_rfl
    _ = v E := by rw [← Measure.bind_apply hE Q.aemeasurable,stationary]

/-- The mass left after the common draws is a subcoupling of the
original two exterior laws. The support invariant retains every
match already made. No independence of successive refreshes is used. -/
theorem collar_sweep_subcoupling
    (u : Measure X) (v : Measure Y)
    (K : ℕ → Kernel (X × Y) (X × Y))
    (P : ℕ → Kernel X X) (Q : ℕ → Kernel Y Y)
    (matched : ℕ → Set (X × Y)) (γ : ℕ → ℝ≥0∞)
    (ms : ∀ j, MeasurableSet (matched j))
    (stationaryP : ∀ j, P j ∘ₘ u = u)
    (stationaryQ : ∀ j, Q j ∘ₘ v = v)
    (left : ∀ j z, (K j z).map Prod.fst ≤ P j z.1)
    (right : ∀ j z, (K j z).map Prod.snd ≤ Q j z.2)
    (keep : ∀ j z, z ∈ matched j → ∀ᵐ zz ∂K j z, zz ∈ matched (j+1))
    (pay : ∀ j z, z ∈ matched j → γ j ≤ K j z Set.univ)
    (seed : Measure (X × Y))
    (seed_left : seed.map Prod.fst ≤ u) (seed_right : seed.map Prod.snd ≤ v)
    (seed_match : ∀ᵐ z ∂seed, z ∈ matched 0) (M : ℕ) :
    let result := collarSweep K seed M
    result.map Prod.fst ≤ u ∧ result.map Prod.snd ≤ v ∧
      (∀ᵐ z ∂result, z ∈ matched M) ∧
      (∏ j ∈ Finset.range M, γ j)*seed Set.univ ≤ result Set.univ := by
  induction M with
  | zero => exact ⟨seed_left,seed_right,seed_match,by simp [collarSweep]⟩
  | succ M ih =>
    let π := collarSweep K seed M
    obtain ⟨l,r,hm,hpay⟩ := ih
    change ((K M) ∘ₘ π).map Prod.fst ≤ u ∧ ((K M) ∘ₘ π).map Prod.snd ≤ v ∧
      (∀ᵐ z ∂((K M) ∘ₘ π), z ∈ matched (M+1)) ∧ _
    refine ⟨collar_refresh_marginal_left l (stationaryP M) (left M),
      collar_refresh_marginal_right r (stationaryQ M) (right M),
      Measure.ae_comp_of_ae_ae (ms (M+1)) (hm.mono (keep M)),?_⟩
    have step : γ M*π Set.univ ≤ ((K M) ∘ₘ π) Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ (K M).aemeasurable]
      simpa only [lintegral_const] using lintegral_mono_ae (hm.mono (pay M))
    rw [Finset.prod_range_succ]
    exact (show (∏ j ∈ Finset.range M, γ j) * γ M * seed Set.univ =
      γ M*((∏ j ∈ Finset.range M, γ j)*seed Set.univ) by ac_rfl).le.trans
      ((by gcongr : γ M*((∏ j ∈ Finset.range M, γ j)*seed Set.univ) ≤ γ M*π Set.univ).trans step)

/-- Once the straddling readouts agree, the remaining mass projects
to a common submeasure of the two collar laws. -/
theorem collar_sweep_common_submeasure
    (u : Measure X) (v : Measure Y) (π : Measure (X × Y))
    (left : π.map Prod.fst ≤ u) (right : π.map Prod.snd ≤ v)
    (f : X → O) (g : Y → O) (fm : Measurable f) (gm : Measurable g)
    (same : ∀ᵐ z ∂π, f z.1 = g z.2) :
    ∃ ρ : Measure O, ρ ≤ u.map f ∧ ρ ≤ v.map g ∧ ρ Set.univ = π Set.univ := by
  let F : X × Y → O := f ∘ Prod.fst
  let G : X × Y → O := g ∘ Prod.snd
  have wf : Measurable F := fm.comp measurable_fst
  have wg : Measurable G := gm.comp measurable_snd
  refine ⟨π.map F, ?_, ?_, ?_⟩
  · rw [← Measure.map_map fm measurable_fst]
    exact Measure.map_mono left fm
  · have same' : F =ᵐ[π] G := same
    rw [Measure.map_congr same', ← Measure.map_map gm measurable_snd]
    exact Measure.map_mono right gm
  · rw [Measure.map_apply wf MeasurableSet.univ,Set.preimage_univ]

/-- Convert affinity on a common draw history to shared mass once, at
the final readout. This avoids taking a separate square-root loss at
each refresh before composing. -/
theorem collar_common_submeasure_of_path_affinity
    {H : Type*} [MeasurableSpace H] (μ : Measure H)
    (p q : H → ℝ) (p0 : ∀ z, 0 ≤ p z) (q0 : ∀ z, 0 ≤ q z)
    (pi : Integrable p μ) (qi : Integrable q μ)
    (ai : Integrable (fun z => Real.sqrt (p z*q z)) μ)
    {M : ℝ} (pn : ∫ z,p z ∂μ = M) (qn : ∫ z,q z ∂μ = M)
    (T : H → O) (tm : Measurable T) (u v : Measure O)
    (left : (μ.withDensity (fun z => ENNReal.ofReal (p z))).map T ≤ u)
    (right : (μ.withDensity (fun z => ENNReal.ofReal (q z))).map T ≤ v)
    {c : ℝ} (hc : 0 < c) (pay : c*M ≤ ∫ z,Real.sqrt (p z*q z) ∂μ) :
    ∃ w : Measure O, w ≤ u ∧ w ≤ v ∧ ENNReal.ofReal ((c^2/2)*M) ≤ w Set.univ := by
  let m := μ.withDensity (fun z => ENNReal.ofReal (min (p z) (q z)))
  refine ⟨m.map T, ?_, ?_, ?_⟩
  · exact (Measure.map_mono (withDensity_mono (Eventually.of_forall
      fun z => ENNReal.ofReal_le_ofReal (min_le_left _ _))) tm).trans left
  · exact (Measure.map_mono (withDensity_mono (Eventually.of_forall
      fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _))) tm).trans right
  · rw [Measure.map_apply tm MeasurableSet.univ,Set.preimage_univ]
    change ENNReal.ofReal ((c^2/2)*M) ≤
      (μ.withDensity (fun z => ENNReal.ofReal (min (p z) (q z)))) Set.univ
    have mi : Integrable (fun z => min (p z) (q z)) μ := pi.inf qi
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal mi
        (Eventually.of_forall fun z => le_min (p0 z) (q0 z))]
    apply ENNReal.ofReal_le_ofReal
    exact common_mass_of_affinity p q hc p0 q0 pi qi ai pn qn pay

end Sweep
section Refresh

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
variable (haar : Measure A) [IsProbabilityMeasure haar]

/-- Draw one coordinate from its actual conditional density and
insert it into the record with all other coordinates fixed. -/
def conditionalRefresh (p : X → A → ℝ≥0∞) (pm : Measurable (Function.uncurry p))
    (edit : X × A → Y) (em : Measurable edit) : Kernel X Y where
  toFun x := (haar.withDensity (p x)).map (fun a => edit (x,a))
  measurable' := Measure.measurable_of_measurable_coe _ fun E hE => by
    have m : Measurable ((edit ⁻¹' E).indicator (Function.uncurry p)) :=
      pm.indicator (em hE)
    have eq (x) :
        ((haar.withDensity (p x)).map (fun a => edit (x,a))) E =
        ∫⁻ a, ((edit ⁻¹' E).indicator (Function.uncurry p)) (x,a) ∂haar := by
      have mm : Measurable (fun a => edit (x,a)) := em.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply mm hE,withDensity_apply _ (mm hE),← lintegral_indicator (mm hE)]
      rfl
    simp_rw [eq]
    exact m.lintegral_prod_right'

/-- Resampling one coordinate of a tilted product measure from its
normalized conditional preserves the tilted measure. The rest of the
record can have any base law. -/
theorem conditional_refresh_preserves_tilted_product
    {E : Type*} [MeasurableSpace E] (base : Measure E) [IsFiniteMeasure base]
    (d : E × A → ℝ≥0∞) (dm : Measurable d)
    (h0 : ∀ e, (∫⁻ u, d (e,u) ∂haar) ≠ 0)
    (hfin : ∀ e, (∫⁻ u, d (e,u) ∂haar) ≠ ∞) :
    let Z := fun e => ∫⁻ u, d (e,u) ∂haar
    let p := fun (x : E × A) u => d (x.1,u) / Z x.1
    let pm : Measurable (Function.uncurry p) :=
      (dm.comp (measurable_fst.fst.prodMk measurable_snd)).div
        (dm.lintegral_prod_right'.comp measurable_fst.fst)
    conditionalRefresh haar p pm (fun z => (z.1.1,z.2))
      (measurable_fst.fst.prodMk measurable_snd) ∘ₘ ((base.prod haar).withDensity d) =
        (base.prod haar).withDensity d := by
  intro Z p pm
  let K := conditionalRefresh haar p pm (fun z => (z.1.1,z.2))
    (measurable_fst.fst.prodMk measurable_snd)
  have zm : Measurable Z := dm.lintegral_prod_right'
  change K ∘ₘ ((base.prod haar).withDensity d) = _
  ext S hS
  let J := S.indicator d
  have jm : Measurable J := dm.indicator hS
  let F := fun e => ∫⁻ u, J (e,u) ∂haar
  have fm : Measurable F := jm.lintegral_prod_right'
  have eval (x : E × A) : K x S = (Z x.1)⁻¹ * F x.1 := by
    have m : Measurable (fun u : A => (x.1,u)) := measurable_const.prodMk measurable_id
    change ((haar.withDensity (p x)).map (fun u => (x.1,u))) S = _
    rw [Measure.map_apply m hS, withDensity_apply _ (m hS), ← lintegral_indicator (m hS)]
    change (∫⁻ u, ((fun u => (x.1,u)) ⁻¹' S).indicator (p x) u ∂haar) =
      (Z x.1)⁻¹ * ∫⁻ u, (J ∘ fun u => (x.1,u)) u ∂haar
    rw [← lintegral_const_mul _ (jm.comp m)]
    apply lintegral_congr
    intro u
    by_cases hu : (x.1,u) ∈ S
    · simp [p,J,hu,div_eq_mul_inv,mul_comm]
    · simp [J,hu,show u ∉ (fun u => (x.1,u)) ⁻¹' S from hu]
  rw [Measure.bind_apply hS K.aemeasurable]
  simp_rw [eval]
  have L : Measurable (fun x : E × A => (Z x.1)⁻¹ * F x.1) :=
    (zm.inv.mul fm).comp measurable_fst
  rw [lintegral_withDensity_eq_lintegral_mul _ dm L]
  rw [lintegral_prod _ (dm.mul L).aemeasurable]
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_prod _ jm.aemeasurable]
  apply lintegral_congr
  intro e
  change (∫⁻ u, d (e,u) * ((Z e)⁻¹ * F e) ∂haar) = F e
  have de : Measurable (fun u : A => d (e,u)) :=
    dm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ de]
  change Z e * ((Z e)⁻¹ * F e) = F e
  rw [← mul_assoc, ENNReal.mul_inv_cancel (h0 e) (hfin e), one_mul]

/-- The same Gibbs identity in the original coordinates of a
measurable product splitting. -/
theorem conditional_refresh_preserves_split_law
    {E : Type*} [MeasurableSpace E] (base : Measure E) [IsFiniteMeasure base]
    (split : X ≃ᵐ E × A) (d : E × A → ℝ≥0∞) (dm : Measurable d)
    (h0 : ∀ e, (∫⁻ u, d (e,u) ∂haar) ≠ 0)
    (hfin : ∀ e, (∫⁻ u, d (e,u) ∂haar) ≠ ∞) :
    let Z := fun e => ∫⁻ u, d (e,u) ∂haar
    let p := fun x u => d ((split x).1,u) / Z (split x).1
    let pm : Measurable (Function.uncurry p) :=
      (dm.comp ((split.measurable.comp measurable_fst).fst.prodMk measurable_snd)).div
        (dm.lintegral_prod_right'.comp (split.measurable.comp measurable_fst).fst)
    let edit := fun z : X × A => split.symm ((split z.1).1,z.2)
    let em := split.symm.measurable.comp
      ((split.measurable.comp measurable_fst).fst.prodMk measurable_snd)
    let law := ((base.prod haar).withDensity d).map split.symm
    conditionalRefresh haar p pm edit em ∘ₘ law = law := by
  intro Z p pm edit em law
  let μ := (base.prod haar).withDensity d
  let P := conditionalRefresh haar p pm edit em
  let q := fun (x : E × A) u => d (x.1,u) / Z x.1
  have qm : Measurable (Function.uncurry q) :=
    (dm.comp (measurable_fst.fst.prodMk measurable_snd)).div
      (dm.lintegral_prod_right'.comp measurable_fst.fst)
  let Q := conditionalRefresh haar q qm (fun z => (z.1.1,z.2))
    (measurable_fst.fst.prodMk measurable_snd)
  have stat : Q ∘ₘ μ = μ :=
    conditional_refresh_preserves_tilted_product haar base d dm h0 hfin
  change P ∘ₘ (μ.map split.symm) = μ.map split.symm
  ext S hS
  have hpre := split.symm.measurable hS
  have eq (x : E × A) : P (split.symm x) S = Q x (split.symm ⁻¹' S) := by
    have m : Measurable (fun u : A => (x.1,u)) := measurable_const.prodMk measurable_id
    have edit_eq (u : A) : edit (split.symm x,u) = split.symm (x.1,u) := by
      simp [edit]
    have p_eq : p (split.symm x) = q x := by
      funext u
      simp [p,q]
    change ((haar.withDensity (p (split.symm x))).map
      (fun u => edit (split.symm x,u))) S = ((haar.withDensity (q x)).map
      (fun u => (x.1,u))) (split.symm ⁻¹' S)
    simp_rw [edit_eq,p_eq]
    have sm : Measurable (fun u : A => split.symm (x.1,u)) := split.symm.measurable.comp m
    rw [Measure.map_apply sm hS, Measure.map_apply m hpre]
    rfl
  rw [Measure.bind_apply hS P.aemeasurable,lintegral_map (P.measurable_coe hS)
    split.symm.measurable, Measure.map_apply split.symm.measurable hS]
  simp_rw [eq]
  rw [← Measure.bind_apply hpre Q.aemeasurable, stat]

private theorem map_tilted_product_to_original
    {E : Type*} [MeasurableSpace E] (base : Measure (E × A))
    (original : Measure X) (split : X ≃ᵐ E × A)
    (pres : MeasurePreserving split.symm base original)
    (d : X → ℝ≥0∞) (dm : Measurable d) :
    ((base.withDensity (d ∘ split.symm)).map split.symm) = original.withDensity d := by
  ext S hS
  rw [Measure.map_apply split.symm.measurable hS,
    withDensity_apply _ (split.symm.measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator hS, ← lintegral_indicator (split.symm.measurable hS)]
  rw [← pres.lintegral_comp (dm.indicator hS)]
  rfl

/-- One step of the common draw history. Apply this with the geometric
means of the two old path densities and the two link densities. The
new affinity pays the old affinity multiplied by the local payment. -/
theorem collar_extend_path_affinity
    {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]
    (old : H → ℝ≥0∞) (step : H × A → ℝ≥0∞)
    (om : Measurable old) (sm : Measurable step) (γ : ℝ≥0∞)
    (pay : ∀ᵐ z ∂μ, γ ≤ ∫⁻ u, step (z,u) ∂haar) :
    (∫⁻ z, old z ∂μ)*γ ≤ ∫⁻ zu, old zu.1 * step zu ∂μ.prod haar := by
  have m : Measurable (fun zu : H × A => old zu.1 * step zu) :=
    (om.comp measurable_fst).mul sm
  rw [lintegral_prod _ m.aemeasurable, ← lintegral_mul_const _ om]
  refine lintegral_mono_ae (pay.mono ?_)
  intro z hz
  have s : Measurable (fun u => step (z,u)) :=
    sm.comp (measurable_const.prodMk measurable_id)
  change old z * γ ≤ ∫⁻ u, old z * step (z,u) ∂haar
  rw [lintegral_const_mul _ s]
  gcongr

/-- A bound on the sum of the actual path costs gives a positive
product of affinity payments with no dependence on the number of
steps. -/
theorem collar_affinity_product_ge_of_total_cost (M : ℕ) (cost : ℕ → ℝ)
    {L C : ℝ} (L0 : 0 ≤ L) (budget : (∑ j ∈ Finset.range M,cost j) ≤ C) :
    ENNReal.ofReal (Real.exp (-(L*C))) ≤
      ∏ j ∈ Finset.range M, ENNReal.ofReal (Real.exp (-(L*cost j))) := by
  have prod (n : ℕ) :
      (∏ j ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(L*cost j)))) =
        ENNReal.ofReal (Real.exp (-(L*(∑ j ∈ Finset.range n,cost j)))) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ,ih,Finset.sum_range_succ,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        congr 2
        ring
  rw [prod]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left budget L0)))

/-- Use the same draw in both conditional updates, with density the
common part of the two original link densities. -/
def commonConditionalRefresh
    (p : X → A → ℝ≥0∞) (q : Y → A → ℝ≥0∞)
    (pm : Measurable (Function.uncurry p)) (qm : Measurable (Function.uncurry q))
    (left : X × A → X) (right : Y × A → Y) (lm : Measurable left) (rm : Measurable right) :
    Kernel (X × Y) (X × Y) :=
  conditionalRefresh haar (fun z a => min (p z.1 a) (q z.2 a))
    ((pm.comp (measurable_fst.fst.prodMk measurable_snd)).min
      (qm.comp (measurable_fst.snd.prodMk measurable_snd)))
    (fun z => (left (z.1.1,z.2),right (z.1.2,z.2)))
    ((lm.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (rm.comp (measurable_fst.snd.prodMk measurable_snd)))

theorem common_conditional_refresh_left
    (p : X → A → ℝ≥0∞) (q : Y → A → ℝ≥0∞)
    (pm : Measurable (Function.uncurry p)) (qm : Measurable (Function.uncurry q))
    (left : X × A → X) (right : Y × A → Y) (lm : Measurable left) (rm : Measurable right)
    (z : X × Y) :
    (commonConditionalRefresh haar p q pm qm left right lm rm z).map Prod.fst ≤
      conditionalRefresh haar p pm left lm z.1 := by
  let L := fun u => left (z.1,u)
  let R := fun u => right (z.2,u)
  have l : Measurable L := lm.comp (measurable_const.prodMk measurable_id)
  have r : Measurable R := rm.comp (measurable_const.prodMk measurable_id)
  change ((haar.withDensity (fun u => min (p z.1 u) (q z.2 u))).map
    (fun u => (L u,R u))).map Prod.fst ≤ (haar.withDensity (p z.1)).map L
  rw [Measure.map_map measurable_fst (l.prodMk r)]
  exact Measure.map_mono (withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)) l

theorem common_conditional_refresh_right
    (p : X → A → ℝ≥0∞) (q : Y → A → ℝ≥0∞)
    (pm : Measurable (Function.uncurry p)) (qm : Measurable (Function.uncurry q))
    (left : X × A → X) (right : Y × A → Y) (lm : Measurable left) (rm : Measurable right)
    (z : X × Y) :
    (commonConditionalRefresh haar p q pm qm left right lm rm z).map Prod.snd ≤
      conditionalRefresh haar q qm right rm z.2 := by
  let L := fun u => left (z.1,u)
  let R := fun u => right (z.2,u)
  have l : Measurable L := lm.comp (measurable_const.prodMk measurable_id)
  have r : Measurable R := rm.comp (measurable_const.prodMk measurable_id)
  change ((haar.withDensity (fun u => min (p z.1 u) (q z.2 u))).map
    (fun u => (L u,R u))).map Prod.snd ≤ (haar.withDensity (q z.2)).map R
  rw [Measure.map_map measurable_snd (l.prodMk r)]
  exact Measure.map_mono (withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)) r

theorem common_conditional_refresh_mass
    (p : X → A → ℝ≥0∞) (q : Y → A → ℝ≥0∞)
    (pm : Measurable (Function.uncurry p)) (qm : Measurable (Function.uncurry q))
    (left : X × A → X) (right : Y × A → Y) (lm : Measurable left) (rm : Measurable right)
    (z : X × Y) :
    commonConditionalRefresh haar p q pm qm left right lm rm z Set.univ =
      ∫⁻ u, min (p z.1 u) (q z.2 u) ∂haar := by
  have m : Measurable (fun u => (left (z.1,u),right (z.2,u))) :=
    (lm.comp (measurable_const.prodMk measurable_id)).prodMk
      (rm.comp (measurable_const.prodMk measurable_id))
  change ((haar.withDensity (fun u => min (p z.1 u) (q z.2 u))).map
    (fun u => (left (z.1,u),right (z.2,u)))) Set.univ = _
  rw [Measure.map_apply m MeasurableSet.univ,Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem common_conditional_refresh_keeps
    (p : X → A → ℝ≥0∞) (q : Y → A → ℝ≥0∞)
    (pm : Measurable (Function.uncurry p)) (qm : Measurable (Function.uncurry q))
    (left : X × A → X) (right : Y × A → Y) (lm : Measurable left) (rm : Measurable right)
    (z : X × Y) {E : Set (X × Y)} (em : MeasurableSet E)
    (keeps : ∀ u, (left (z.1,u),right (z.2,u)) ∈ E) :
    ∀ᵐ y ∂commonConditionalRefresh haar p q pm qm left right lm rm z, y ∈ E := by
  have m : Measurable (fun u => (left (z.1,u),right (z.2,u))) :=
    (lm.comp (measurable_const.prodMk measurable_id)).prodMk
      (rm.comp (measurable_const.prodMk measurable_id))
  exact (ae_map_iff m.aemeasurable em).mpr (Eventually.of_forall keeps)


/-- Appending a draw to a weighted history and then forgetting the
history gives the actual updated state law. -/
theorem conditional_refresh_map_path
    {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]
    (d : H → ℝ≥0∞) (dm : Measurable d) (read : H → X) (rm : Measurable read)
    (p : X → A → ℝ≥0∞) (pm : Measurable (Function.uncurry p))
    (edit : X × A → Y) (em : Measurable edit) :
    (((μ.prod haar).withDensity (fun z => d z.1*p (read z.1) z.2)).map
      (fun z => edit (read z.1,z.2))) =
      conditionalRefresh haar p pm edit em ∘ₘ ((μ.withDensity d).map read) := by
  let K := conditionalRefresh haar p pm edit em
  let step := fun z : H × A => edit (read z.1,z.2)
  have sm : Measurable step := em.comp ((rm.comp measurable_fst).prodMk measurable_snd)
  let w := fun z : H × A => d z.1*p (read z.1) z.2
  have wm : Measurable w :=
    (dm.comp measurable_fst).mul (pm.comp ((rm.comp measurable_fst).prodMk measurable_snd))
  change (((μ.prod haar).withDensity w).map step) = K ∘ₘ ((μ.withDensity d).map read)
  ext E hE
  rw [Measure.map_apply sm hE,withDensity_apply _ (sm hE),
    ← lintegral_indicator (sm hE),lintegral_prod _ (wm.indicator (sm hE)).aemeasurable,
    Measure.bind_apply hE K.aemeasurable,lintegral_map (K.measurable_coe hE) rm]
  have km : Measurable (fun h => K (read h) E) := (K.measurable_coe hE).comp rm
  rw [lintegral_withDensity_eq_lintegral_mul _ dm km]
  apply lintegral_congr
  intro h
  let g := fun a => edit (read h,a)
  have gm : Measurable g := em.comp (measurable_const.prodMk measurable_id)
  have meas : Measurable ((g ⁻¹' E).indicator (p (read h))) :=
    (pm.comp (measurable_const.prodMk measurable_id)).indicator (gm hE)
  change (∫⁻ a, (step ⁻¹' E).indicator w (h,a) ∂haar) = d h * K (read h) E
  have eval : K (read h) E = ∫⁻ a, (g ⁻¹' E).indicator (p (read h)) a ∂haar := by
    change ((haar.withDensity (p (read h))).map g) E = _
    rw [Measure.map_apply gm hE,withDensity_apply _ (gm hE),← lintegral_indicator (gm hE)]
  rw [eval,← lintegral_const_mul _ meas]
  apply lintegral_congr
  intro a
  by_cases ha : g a ∈ E
  · simp [w,show (h,a) ∈ step ⁻¹' E from ha,show a ∈ g ⁻¹' E from ha]
  · simp [show (h,a) ∉ step ⁻¹' E from ha,show a ∉ g ⁻¹' E from ha]


end Refresh



section DrawHistory
universe u

/-- A prefix retains the seed and one shared Haar draw per refresh. -/
def CollarDrawHistory (Z A : Type u) : ℕ → Type u
  | 0 => Z
  | k+1 => CollarDrawHistory Z A k × A

instance collarDrawHistoryMeasurable (Z A : Type u) [MeasurableSpace Z] [MeasurableSpace A] :
    (k : ℕ) → MeasurableSpace (CollarDrawHistory Z A k)
  | 0 => ‹MeasurableSpace Z›
  | k+1 => @Prod.instMeasurableSpace (CollarDrawHistory Z A k) A
      (collarDrawHistoryMeasurable Z A k) ‹MeasurableSpace A›

variable {Z A : Type u} [MeasurableSpace Z] [MeasurableSpace A]

def collarDrawReference (seed : Measure Z) (haar : Measure A) :
    (k : ℕ) → Measure (CollarDrawHistory Z A k)
  | 0 => seed
  | k+1 => (collarDrawReference seed haar k).prod haar

instance collarDrawReferenceFinite (seed : Measure Z) (haar : Measure A)
    [IsFiniteMeasure seed] [IsFiniteMeasure haar] (k : ℕ) :
    IsFiniteMeasure (collarDrawReference seed haar k) := by
  induction k with
  | zero => exact ‹IsFiniteMeasure seed›
  | succ k ih =>
      let _ := ih
      change IsFiniteMeasure ((collarDrawReference seed haar k).prod haar)
      infer_instance

def collarDrawState (edit : ℕ → Z × A → Z) : (k : ℕ) → CollarDrawHistory Z A k → Z
  | 0 => id
  | k+1 => fun h => edit k (collarDrawState edit k h.1,h.2)

theorem measurable_collar_draw_state (edit : ℕ → Z × A → Z)
    (em : ∀ k, Measurable (edit k)) (k : ℕ) : Measurable (collarDrawState edit k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact (em k).comp ((ih.comp measurable_fst).prodMk measurable_snd)

def collarDrawDensity (edit : ℕ → Z × A → Z)
    (density : ℕ → Z × A → ℝ≥0∞) : (k : ℕ) → CollarDrawHistory Z A k → ℝ≥0∞
  | 0 => fun _ => 1
  | k+1 => fun h => collarDrawDensity edit density k h.1 *
      density k (collarDrawState edit k h.1,h.2)

theorem measurable_collar_draw_density (edit : ℕ → Z × A → Z)
    (em : ∀ k, Measurable (edit k)) (density : ℕ → Z × A → ℝ≥0∞)
    (dm : ∀ k, Measurable (density k)) (k : ℕ) :
    Measurable (collarDrawDensity edit density k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      exact (ih.comp measurable_fst).mul
        ((dm k).comp (((measurable_collar_draw_state edit em k).comp measurable_fst).prodMk measurable_snd))

/-- A readout that evolves according to just one replica's refresh
has, under that replica's path density, the corresponding native
marginal at every step. -/
theorem collar_draw_marginal {X : Type*} [MeasurableSpace X]
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ k, Measurable (edit k))
    (read : Z → X) (rm : Measurable read)
    (update : ℕ → X × A → X) (um : ∀ k, Measurable (update k))
    (commute : ∀ j z a, read (edit j (z,a)) = update j (read z,a))
    (p : ℕ → X → A → ℝ≥0∞) (pm : ∀ j, Measurable (Function.uncurry (p j)))
    (law : Measure X)
    (start : seed.map read ≤ law)
    (stationary : ∀ j, conditionalRefresh haar (p j) (pm j) (update j) (um j) ∘ₘ law = law)
    (k : ℕ) :
    let d := collarDrawDensity edit (fun j z => p j (read z.1) z.2) k
    ((collarDrawReference seed haar k).withDensity d).map
      (read ∘ collarDrawState edit k) ≤ law := by
  induction k with
  | zero =>
      change (seed.withDensity 1).map read ≤ law
      rwa [withDensity_one]
  | succ k ih =>
      let r := read ∘ collarDrawState edit k
      let d := collarDrawDensity edit (fun j z => p j (read z.1) z.2) k
      let μ := collarDrawReference seed haar k
      let K := conditionalRefresh haar (p k) (pm k) (update k) (um k)
      have dm : Measurable d := measurable_collar_draw_density edit em _
        (fun j => (pm j).comp ((rm.comp measurable_fst).prodMk measurable_snd)) k
      have rr : Measurable r := rm.comp (measurable_collar_draw_state edit em k)
      change ((μ.prod haar).withDensity (fun z => d z.1*p k (r z.1) z.2)).map
        (fun z => read (edit k (collarDrawState edit k z.1,z.2))) ≤ law
      simp_rw [commute]
      change ((μ.prod haar).withDensity (fun z => d z.1*p k (r z.1) z.2)).map
        (fun z => update k (r z.1,z.2)) ≤ law
      rw [conditional_refresh_map_path haar μ d dm r rr _ (pm k) _ (um k), ← stationary k]
      apply Measure.le_iff.mpr
      intro E hE
      rw [Measure.bind_apply hE K.aemeasurable,Measure.bind_apply hE K.aemeasurable]
      exact lintegral_mono' ih le_rfl


/-- The accumulated costs use the state before each draw. -/
def collarDrawCost (edit : ℕ → Z × A → Z)
    (cost : ℕ → Z → ℝ) : (k : ℕ) → CollarDrawHistory Z A k → ℝ
  | 0 => fun _ => 0
  | k+1 => fun h => collarDrawCost edit cost k h.1 + cost k (collarDrawState edit k h.1)

def drawAffinity (p q : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (p.toReal*q.toReal))

private theorem measurable_draw_affinity {H : Type*} [MeasurableSpace H]
    {p q : H → ℝ≥0∞} (pm : Measurable p) (qm : Measurable q) :
    Measurable (fun h => drawAffinity (p h) (q h)) :=
  (pm.ennreal_toReal.mul qm.ennreal_toReal).sqrt.ennreal_ofReal

private theorem draw_affinity_integral_pos_finite {H : Type*} [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] (p q : H → ℝ≥0∞)
    (pm : Measurable p) (qm : Measurable q)
    (pf : ∀ h, p h ≠ ∞) (qf : ∀ h, q h ≠ ∞)
    (pp : ∀ h, 0 < p h) (qp : ∀ h, 0 < q h)
    (pn : (∫⁻ h,p h ∂μ) = 1) (qn : (∫⁻ h,q h ∂μ) = 1) :
    0 < (∫⁻ h,drawAffinity (p h) (q h) ∂μ) ∧
      (∫⁻ h,drawAffinity (p h) (q h) ∂μ) < ∞ := by
  let a := fun h => drawAffinity (p h) (q h)
  have am : Measurable a := measurable_draw_affinity pm qm
  change 0 < (∫⁻ h,a h ∂μ) ∧ (∫⁻ h,a h ∂μ) < ∞
  constructor
  · have ap (h) : 0 < a h := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2
        (mul_pos (ENNReal.toReal_pos (pp h).ne' (pf h))
          (ENNReal.toReal_pos (qp h).ne' (qf h))))
    rw [lintegral_pos_iff_support am,
      show Function.support a = Set.univ from Set.eq_univ_of_forall (fun h => (ap h).ne')]
    simp
  · calc
      _ ≤ ∫⁻ h,p h+q h ∂μ := by
        apply lintegral_mono
        intro h
        have pl : 0 ≤ (p h).toReal := ENNReal.toReal_nonneg
        have ql : 0 ≤ (q h).toReal := ENNReal.toReal_nonneg
        have e : Real.sqrt ((p h).toReal*(q h).toReal) ≤ (p h).toReal+(q h).toReal :=
          (Real.sqrt_le_iff).mpr ⟨add_nonneg pl ql,
            by nlinarith only [sq_nonneg ((p h).toReal-(q h).toReal),mul_nonneg pl ql]⟩
        have en := ENNReal.ofReal_le_ofReal e
        rw [ENNReal.ofReal_add pl ql,ENNReal.ofReal_toReal (pf h),ENNReal.ofReal_toReal (qf h)] at en
        exact en
      _ < ∞ := by
        rw [lintegral_add_left pm,pn,qn]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.one_lt_top⟩

private theorem draw_affinity_mul (a b p q : ℝ≥0∞) :
    drawAffinity (a*p) (b*q) = drawAffinity a b * drawAffinity p q := by
  unfold drawAffinity
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,
    show (a.toReal*p.toReal)*(b.toReal*q.toReal) =
      (a.toReal*b.toReal)*(p.toReal*q.toReal) by ring,
    Real.sqrt_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

omit [MeasurableSpace Z] [MeasurableSpace A] in
private theorem collar_draw_affinity_eq (edit : ℕ → Z × A → Z)
    (p q : ℕ → Z × A → ℝ≥0∞) (k : ℕ) (h : CollarDrawHistory Z A k) :
    drawAffinity (collarDrawDensity edit p k h) (collarDrawDensity edit q k h) =
      collarDrawDensity edit (fun j z => drawAffinity (p j z) (q j z)) k h := by
  induction k with
  | zero => simp [drawAffinity,collarDrawDensity]
  | succ k ih =>
      change drawAffinity (_*_) (_*_) = _
      rw [draw_affinity_mul,ih h.1]
      rfl

set_option maxHeartbeats 1100000 in
/-- A budget along the drawn path suffices. At a given step the cost
may depend on the entire current state. Multiplying the geometric-mean
density by the exponential of accumulated cost pays for each next
draw before one takes the final path integral. -/
theorem collar_draw_affinity_of_cost
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ k, Measurable (edit k))
    (p q : ℕ → Z × A → ℝ≥0∞)
    (pm : ∀ k, Measurable (p k)) (qm : ∀ k, Measurable (q k))
    (cost : ℕ → Z → ℝ) (cm : ∀ k, Measurable (cost k))
    {L C : ℝ} (L0 : 0 ≤ L)
    (pay : ∀ j z, ENNReal.ofReal (Real.exp (-(L*cost j z))) ≤
      ∫⁻ a, drawAffinity (p j (z,a)) (q j (z,a)) ∂haar)
    (k : ℕ) (budget : ∀ᵐ h ∂collarDrawReference seed haar k, collarDrawCost edit cost k h ≤ C) :
    ENNReal.ofReal (Real.exp (-(L*C)))*seed Set.univ ≤
      ∫⁻ h, drawAffinity (collarDrawDensity edit p k h) (collarDrawDensity edit q k h)
        ∂collarDrawReference seed haar k := by
  let a := fun j z => drawAffinity (p j z) (q j z)
  let b := fun j (z : Z × A) => ENNReal.ofReal (Real.exp (L*cost j z.1))*a j z
  have am (j) : Measurable (a j) := measurable_draw_affinity (pm j) (qm j)
  have bm (j) : Measurable (b j) :=
    ((measurable_const.mul ((cm j).comp measurable_fst)).exp.ennreal_ofReal).mul (am j)
  have paid (j z) : 1 ≤ ∫⁻ u, b j (z,u) ∂haar := by
    have m : Measurable (fun u => a j (z,u)) :=
      (am j).comp (measurable_const.prodMk measurable_id)
    change 1 ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (L*cost j z))*a j (z,u) ∂haar
    rw [lintegral_const_mul _ m]
    calc
      1 = ENNReal.ofReal (Real.exp (L*cost j z)) *
          ENNReal.ofReal (Real.exp (-(L*cost j z))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,Real.exp_zero,
          ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact pay j z
  have mass (j : ℕ) : seed Set.univ ≤
      ∫⁻ h, collarDrawDensity edit b j h ∂collarDrawReference seed haar j := by
    induction j with
    | zero =>
        change seed Set.univ ≤ ∫⁻ _ : Z, (1 : ℝ≥0∞) ∂seed
        simp
    | succ j ih =>
        let μ := collarDrawReference seed haar j
        let d := collarDrawDensity edit b j
        let s := fun h : CollarDrawHistory Z A j × A => b j (collarDrawState edit j h.1,h.2)
        have sm : Measurable s := (bm j).comp
          (((measurable_collar_draw_state edit em j).comp measurable_fst).prodMk measurable_snd)
        have h := collar_extend_path_affinity haar μ d s
          (measurable_collar_draw_density edit em b bm j) sm 1
          (Eventually.of_forall fun z => paid j (collarDrawState edit j z))
        rw [mul_one] at h
        exact ih.trans h
  have factor (j : ℕ) (h : CollarDrawHistory Z A j) :
      collarDrawDensity edit b j h =
        ENNReal.ofReal (Real.exp (L*collarDrawCost edit cost j h)) *
        collarDrawDensity edit a j h := by
    induction j with
    | zero => simp [collarDrawDensity,collarDrawCost]
    | succ j ih =>
        change collarDrawDensity edit b j h.1 *
          (ENNReal.ofReal (Real.exp (L*cost j (collarDrawState edit j h.1))) * _) = _
        rw [ih h.1]
        simp only [collarDrawCost,collarDrawDensity,mul_add,Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
  let μ := collarDrawReference seed haar k
  let E := ENNReal.ofReal (Real.exp (-(L*C)))
  let B := collarDrawDensity edit b k
  have Bm : Measurable B := measurable_collar_draw_density edit em b bm k
  calc
    E*seed Set.univ ≤ E*(∫⁻ h,B h ∂μ) := by gcongr; exact mass k
    _ = ∫⁻ h,E*B h ∂μ := (lintegral_const_mul _ Bm).symm
    _ ≤ _ := by
      refine lintegral_mono_ae (budget.mono ?_)
      intro h hh
      change E*collarDrawDensity edit b k h ≤ _
      rw [factor,collar_draw_affinity_eq,← mul_assoc]
      have hcredit : E * ENNReal.ofReal (Real.exp (L*collarDrawCost edit cost k h)) ≤ 1 := by
        unfold E
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact Real.exp_le_one_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hh L0])
      exact mul_le_of_le_one_left' hcredit



theorem collar_draw_density_mass (seed : Measure Z) [IsFiniteMeasure seed]
    (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ j, Measurable (edit j))
    (p : ℕ → Z × A → ℝ≥0∞) (pm : ∀ j, Measurable (p j))
    (norm : ∀ j z, (∫⁻ a, p j (z,a) ∂haar) = 1) (k : ℕ) :
    (∫⁻ h, collarDrawDensity edit p k h ∂collarDrawReference seed haar k) = seed Set.univ := by
  induction k with
  | zero =>
      change (∫⁻ _ : Z, (1 : ℝ≥0∞) ∂seed) = seed Set.univ
      simp
  | succ k ih =>
      let μ := collarDrawReference seed haar k
      let d := collarDrawDensity edit p k
      let g := fun h : CollarDrawHistory Z A k × A => p k (collarDrawState edit k h.1,h.2)
      have gm : Measurable g := (pm k).comp
        (((measurable_collar_draw_state edit em k).comp measurable_fst).prodMk measurable_snd)
      have dm := measurable_collar_draw_density edit em p pm k
      have m : Measurable (fun h : CollarDrawHistory Z A k × A => d h.1*g h) :=
        (dm.comp measurable_fst).mul gm
      change (∫⁻ h, d h.1*g h ∂μ.prod haar) = seed Set.univ
      rw [lintegral_prod _ m.aemeasurable, ← ih]
      refine lintegral_congr (fun h => ?_)
      have cm : Measurable (fun a => p k (collarDrawState edit k h,a)) :=
        (pm k).comp (measurable_const.prodMk measurable_id)
      change (∫⁻ a, d h * p k (collarDrawState edit k h,a) ∂haar) = d h
      rw [lintegral_const_mul _ cm,norm,mul_one]

/-- The original exterior pair is retained in every prefix. -/
def collarDrawInitial {Z A : Type u} : (k : ℕ) → CollarDrawHistory Z A k → Z
  | 0 => id
  | k+1 => fun h => collarDrawInitial k h.1

theorem measurable_collar_draw_initial (k : ℕ) :
    Measurable (collarDrawInitial (Z := Z) (A := A) k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact ih.comp measurable_fst

/-- Normalized draws do not reweight the source. This lets the
unrefreshed members be charged to the original physical seed law. -/
theorem collar_draw_initial_marginal
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ k, Measurable (edit k))
    (p : ℕ → Z × A → ℝ≥0∞) (pm : ∀ j, Measurable (p j))
    (normal : ∀ j z, (∫⁻ u,p j (z,u) ∂haar) = 1)
    (k : ℕ) :
    ((collarDrawReference seed haar k).withDensity (collarDrawDensity edit p k)).map
      (collarDrawInitial k) = seed := by
  induction k with
  | zero =>
      change (seed.withDensity 1).map id = seed
      rw [withDensity_one,Measure.map_id]
  | succ j ih =>
      let H := CollarDrawHistory Z A j
      let μ := collarDrawReference seed haar j
      let d := collarDrawDensity edit p j
      let read := collarDrawInitial (Z := Z) (A := A) j
      let row := fun z : H × A => p j (collarDrawState edit j z.1,z.2)
      have rm : Measurable read := measurable_collar_draw_initial j
      have Fm : Measurable (fun z : H × A => d z.1 * row z) :=
        ((measurable_collar_draw_density edit em p pm j).comp measurable_fst).mul
          ((pm j).comp
            (((measurable_collar_draw_state edit em j).comp measurable_fst).prodMk measurable_snd))
      change ((μ.prod haar).withDensity (fun z : H × A => d z.1*row z)).map
        (read ∘ Prod.fst) = seed
      ext E hE
      rw [← ih]
      have rfm : Measurable (read ∘ (Prod.fst : H × A → H)) := rm.comp measurable_fst
      rw [Measure.map_apply rfm hE,Measure.map_apply rm hE,
        withDensity_apply _ (rfm hE),withDensity_apply _ (rm hE),
        ← lintegral_indicator (rfm hE),← lintegral_indicator (rm hE),
        lintegral_prod _ (Fm.indicator (rfm hE)).aemeasurable]
      refine lintegral_congr (fun h => ?_)
      change (∫⁻ u, ((read ∘ Prod.fst) ⁻¹' E).indicator
        (fun z : H × A => d z.1 * row z) (h,u) ∂haar) = (read ⁻¹' E).indicator d h
      by_cases hh : read h ∈ E
      · have m : Measurable (fun a => p j (collarDrawState edit j h,a)) :=
          (pm j).comp (measurable_const.prodMk measurable_id)
        have eq (a : A) :
            ((read ∘ Prod.fst) ⁻¹' E).indicator (fun z : H × A => d z.1 * row z) (h,a) =
              d h*p j (collarDrawState edit j h,a) :=
          Set.indicator_of_mem (show (h,a) ∈ (read ∘ Prod.fst) ⁻¹' E from hh) _
        rw [Set.indicator_of_mem (show h ∈ read ⁻¹' E from hh)]
        calc
          _ = ∫⁻ u, d h*p j (collarDrawState edit j h,u) ∂haar := lintegral_congr eq
          _ = _ := by rw [lintegral_const_mul _ m,normal,mul_one]
      · have eq (a : A) :
            ((read ∘ Prod.fst) ⁻¹' E).indicator (fun z : H × A => d z.1 * row z) (h,a) = 0 :=
          Set.indicator_of_notMem (show (h,a) ∉ (read ∘ Prod.fst) ⁻¹' E from hh) _
        rw [Set.indicator_of_notMem (show h ∉ read ⁻¹' E from hh)]
        calc
          _ = ∫⁻ _ : A, (0 : ℝ≥0∞) ∂haar := lintegral_congr eq
          _ = _ := lintegral_zero

omit [MeasurableSpace Z] [MeasurableSpace A] in
theorem collar_draw_density_ne_top (edit : ℕ → Z × A → Z)
    (p : ℕ → Z × A → ℝ≥0∞) (fin : ∀ j z, p j z ≠ ∞) (k : ℕ)
    (h : CollarDrawHistory Z A k) : collarDrawDensity edit p k h ≠ ∞ := by
  induction k with
  | zero => exact ENNReal.one_ne_top
  | succ k ih => exact ENNReal.mul_ne_top (ih h.1) (fin _ _)

private theorem collar_draw_support (seed : Measure Z) [IsFiniteMeasure seed]
    (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ j, Measurable (edit j))
    (matched : ℕ → Set Z) (ms : ∀ j, MeasurableSet (matched j))
    (keep : ∀ j z, z ∈ matched j → ∀ u, edit j (z,u) ∈ matched (j+1))
    (start : ∀ᵐ z ∂seed, z ∈ matched 0) (k : ℕ) :
    ∀ᵐ h ∂collarDrawReference seed haar k, collarDrawState edit k h ∈ matched k := by
  induction k with
  | zero => exact start
  | succ k ih =>
      let μ := collarDrawReference seed haar k
      let p := fun h : CollarDrawHistory Z A k × A =>
        edit k (collarDrawState edit k h.1,h.2) ∈ matched (k+1)
      change ∀ᵐ z ∂μ.prod haar, p z
      have hm : MeasurableSet {h | p h} :=
        ((em k).comp (((measurable_collar_draw_state edit em k).comp measurable_fst).prodMk
          measurable_snd)) (ms (k+1))
      exact (Measure.ae_prod_iff_ae_ae hm).mpr
        (ih.mono (fun h hh => Eventually.of_forall (keep k _ hh)))



/-- The finite draw weights have equal mass even if the seed is a
subcoupling. A final matched readout converts their affinity to a
common submeasure of the two target laws. -/
theorem collar_common_readout_from_finite_affinity
    {H O : Type*} [MeasurableSpace H] [MeasurableSpace O]
    (μ : Measure H) (p q : H → ℝ≥0∞)
    (pm : Measurable p) (qm : Measurable q)
    (pf : ∀ h, p h ≠ ∞) (qf : ∀ h, q h ≠ ∞)
    (M : ℝ≥0∞) (Mf : M ≠ ∞)
    (pn : (∫⁻ h,p h ∂μ) = M) (qn : (∫⁻ h,q h ∂μ) = M)
    (T U : H → O) (tm : Measurable T) (same : T =ᵐ[μ] U)
    (left right : Measure O) (hl : (μ.withDensity p).map T ≤ left)
    (hr : (μ.withDensity q).map U ≤ right)
    {c : ℝ} (hc : 0 < c)
    (pay : ENNReal.ofReal c * M ≤ ∫⁻ h,drawAffinity (p h) (q h) ∂μ) :
    ∃ w : Measure O, w ≤ left ∧ w ≤ right ∧ ENNReal.ofReal (c^2/2)*M ≤ w Set.univ := by
  let a := fun h => (p h).toReal
  let b := fun h => (q h).toReal
  have a0 (h) : 0 ≤ a h := ENNReal.toReal_nonneg
  have b0 (h) : 0 ≤ b h := ENNReal.toReal_nonneg
  have ai : Integrable a μ := integrable_toReal_of_lintegral_ne_top pm.aemeasurable
    (pn.trans_ne Mf)
  have bi : Integrable b μ := integrable_toReal_of_lintegral_ne_top qm.aemeasurable
    (qn.trans_ne Mf)
  have gi : Integrable (fun h => Real.sqrt (a h*b h)) μ := by
    refine (ai.add bi).mono' (pm.ennreal_toReal.mul qm.ennreal_toReal).sqrt.aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro h
    change ‖Real.sqrt (a h*b h)‖ ≤ a h+b h
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (a0 h) (b0 h),
      by nlinarith only [sq_nonneg (a h-b h),mul_nonneg (a0 h) (b0 h)]⟩
  have pR : (∫ h,a h ∂μ) = M.toReal :=
    (integral_toReal pm.aemeasurable (Eventually.of_forall fun h => lt_top_iff_ne_top.mpr (pf h))).trans
      (congrArg ENNReal.toReal pn)
  have qR : (∫ h,b h ∂μ) = M.toReal :=
    (integral_toReal qm.aemeasurable (Eventually.of_forall fun h => lt_top_iff_ne_top.mpr (qf h))).trans
      (congrArg ENNReal.toReal qn)
  have ep : (fun h => ENNReal.ofReal (a h)) = p := funext fun h => ENNReal.ofReal_toReal (pf h)
  have eq : (fun h => ENNReal.ofReal (b h)) = q := funext fun h => ENNReal.ofReal_toReal (qf h)
  have ht : (μ.withDensity q).map T ≤ right := by
    rw [Measure.map_congr (same.filter_mono (withDensity_absolutelyContinuous μ q).ae_le)]
    exact hr
  have payR : c*M.toReal ≤ ∫ h,Real.sqrt (a h*b h) ∂μ := by
    have h0 : 0 ≤ ∫ h,Real.sqrt (a h*b h) ∂μ := integral_nonneg (fun _ => Real.sqrt_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff h0).mp
    rw [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal Mf,
      ofReal_integral_eq_lintegral_ofReal gi (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact pay
  obtain ⟨w,wl,wr,payw⟩ := collar_common_submeasure_of_path_affinity μ a b a0 b0 ai bi gi pR qR
    T tm left right (by rwa [ep]) (by rwa [eq]) hc payR
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal Mf] at payw
  exact ⟨w,wl,wr,payw⟩



/-- The reference history reweighted by the normalized geometric
mean of the two conditional draw densities. -/
def collarDrawAffinityProposal
    (seed : Measure Z) (haar : Measure A) (edit : ℕ → Z × A → Z)
    (p q : ℕ → Z × A → ℝ≥0∞) (cost : ℕ → Z → ℝ) (k : ℕ) :
    Measure (CollarDrawHistory Z A k) :=
  (collarDrawReference seed haar k).withDensity
    (collarDrawDensity edit
      (fun j z => drawAffinity (p j z) (q j z) / ENNReal.ofReal (Real.exp (-cost j z.1))) k)

set_option maxHeartbeats 1300000 in
/-- The normalization of the geometric mean at each draw is exact.
The whole-path affinity is the exponential of accumulated loss
integrated against this normalized proposal. -/
theorem collar_draw_affinity_proposal_identity
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ j, Measurable (edit j))
    (p q : ℕ → Z × A → ℝ≥0∞)
    (pm : ∀ j, Measurable (p j)) (qm : ∀ j, Measurable (q j))
    (cost : ℕ → Z → ℝ) (cm : ∀ j, Measurable (cost j))
    (norm : ∀ j z, (∫⁻ u,drawAffinity (p j (z,u)) (q j (z,u)) ∂haar) =
      ENNReal.ofReal (Real.exp (-cost j z))) (k : ℕ) :
    let ν := collarDrawAffinityProposal seed haar edit p q cost k
    ν Set.univ = seed Set.univ ∧
    (∫⁻ h, drawAffinity (collarDrawDensity edit p k h) (collarDrawDensity edit q k h)
        ∂collarDrawReference seed haar k) =
      ∫⁻ h, ENNReal.ofReal (Real.exp (-collarDrawCost edit cost k h)) ∂ν := by
  intro ν
  let a := fun j z => drawAffinity (p j z) (q j z)
  let E := fun j z => ENNReal.ofReal (Real.exp (-cost j z))
  let b := fun j (zu : Z × A) => a j zu / E j zu.1
  have em₀ (j z) : E j z ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have em₁ (j z) : E j z ≠ ∞ := ENNReal.ofReal_ne_top
  have am (j) : Measurable (a j) := measurable_draw_affinity (pm j) (qm j)
  have bm (j) : Measurable (b j) := (am j).div
    (((cm j).comp measurable_fst).neg.exp.ennreal_ofReal)
  have bn (j z) : (∫⁻ u,b j (z,u) ∂haar) = 1 := by
    have m : Measurable (fun u => a j (z,u)) :=
      (am j).comp (measurable_const.prodMk measurable_id)
    change (∫⁻ u,a j (z,u)/E j z ∂haar) = 1
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ m,norm,ENNReal.mul_inv_cancel (em₀ j z) (em₁ j z)]
  let μ := collarDrawReference seed haar k
  let B := collarDrawDensity edit b k
  have Bm : Measurable B := measurable_collar_draw_density edit em b bm k
  have cm' (j) : Measurable (collarDrawCost edit cost j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
        exact (ih.comp measurable_fst).add
          ((cm j).comp ((measurable_collar_draw_state edit em j).comp measurable_fst))
  have factor (j : ℕ) (h : CollarDrawHistory Z A j) :
      collarDrawDensity edit a j h =
        collarDrawDensity edit b j h*ENNReal.ofReal (Real.exp (-collarDrawCost edit cost j h)) := by
    induction j with
    | zero => simp [collarDrawDensity,collarDrawCost]
    | succ j ih =>
        let z := collarDrawState edit j h.1
        change collarDrawDensity edit a j h.1*a j (z,h.2) =
          (collarDrawDensity edit b j h.1*(a j (z,h.2)/E j z)) *
            ENNReal.ofReal (Real.exp (-(collarDrawCost edit cost j h.1+cost j z)))
        rw [ih h.1,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
        change _ = _ * (_*E j z)
        calc
          _ = (collarDrawDensity edit b j h.1*ENNReal.ofReal
              (Real.exp (-collarDrawCost edit cost j h.1)))*
              ((a j (z,h.2)/E j z)*E j z) := by
            rw [ENNReal.div_mul_cancel (em₀ j z) (em₁ j z)]
          _ = _ := by ac_rfl
  constructor
  · change (μ.withDensity B) Set.univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact collar_draw_density_mass seed haar edit em b bm bn k
  · let g := fun h => ENNReal.ofReal (Real.exp (-collarDrawCost edit cost k h))
    have gm : Measurable g := (cm' k).neg.exp.ennreal_ofReal
    change _ = ∫⁻ h,g h ∂μ.withDensity B
    rw [lintegral_withDensity_eq_lintegral_mul _ Bm gm]
    refine lintegral_congr (fun h => ?_)
    rw [collar_draw_affinity_eq]
    exact factor k h

/-- A mean budget in the normalized affinity proposal suffices for
the same cutoff-independent payment as a pointwise budget. -/
theorem collar_proposal_mean_pays {H : Type*} [MeasurableSpace H]
    (ν : Measure H) [IsFiniteMeasure ν] (cost : H → ℝ) (C : ℝ)
    (ci : Integrable cost ν) (ei : Integrable (fun h => Real.exp (-cost h)) ν)
    (mean : (∫ h,cost h ∂ν) ≤ C*(ν Set.univ).toReal) :
    ENNReal.ofReal (Real.exp (-C))*ν Set.univ ≤
      ∫⁻ h, ENNReal.ofReal (Real.exp (-cost h)) ∂ν := by
  let g := fun h => Real.exp (-C)*((1+C)-cost h)
  have gi : Integrable g ν := ((integrable_const _).sub ci).const_mul _
  have point (h : H) : g h ≤ Real.exp (-cost h) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (C-cost h))
      (Real.exp_pos (-C)).le
    rw [← Real.exp_add,show -C+(C-cost h) = -cost h by ring] at e
    unfold g
    rw [show 1+C-cost h = (C-cost h)+1 by ring]
    exact e
  have bound : Real.exp (-C)*(ν Set.univ).toReal ≤ ∫ h,Real.exp (-cost h) ∂ν := by
    refine le_trans ?_ (integral_mono gi ei point)
    change _ ≤ ∫ h,Real.exp (-C)*((1+C)-cost h) ∂ν
    rw [integral_const_mul,integral_sub (integrable_const _) ci,integral_const]
    change Real.exp (-C)*(ν Set.univ).toReal ≤
      Real.exp (-C)*((ν Set.univ).toReal*(1+C)-(∫ h,cost h ∂ν))
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [mean]
  have b := ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_toReal (measure_lt_top ν _).ne,
    ofReal_integral_eq_lintegral_ofReal ei (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at b
  exact b



/-- It suffices to control the expected loss under the normalized
geometric-mean history. Finiteness of its exponential moment follows
from the two normalized path marginals. -/
theorem collar_draw_affinity_of_proposal_mean
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ j, Measurable (edit j))
    (p q : ℕ → Z × A → ℝ≥0∞) (pm : ∀ j, Measurable (p j)) (qm : ∀ j, Measurable (q j))
    (pn : ∀ j z, (∫⁻ u,p j (z,u) ∂haar) = 1)
    (qn : ∀ j z, (∫⁻ u,q j (z,u) ∂haar) = 1)
    (cost : ℕ → Z → ℝ) (cm : ∀ j, Measurable (cost j))
    (norm : ∀ j z, (∫⁻ u,drawAffinity (p j (z,u)) (q j (z,u)) ∂haar) =
      ENNReal.ofReal (Real.exp (-cost j z)))
    (k : ℕ) (C : ℝ)
    (ci : Integrable (collarDrawCost edit cost k) (collarDrawAffinityProposal seed haar edit p q cost k))
    (mean : (∫ h,collarDrawCost edit cost k h ∂collarDrawAffinityProposal seed haar edit p q cost k) ≤
      C*(seed Set.univ).toReal) :
    ENNReal.ofReal (Real.exp (-C))*seed Set.univ ≤
      ∫⁻ h,drawAffinity (collarDrawDensity edit p k h) (collarDrawDensity edit q k h)
        ∂collarDrawReference seed haar k := by
  let ν := collarDrawAffinityProposal seed haar edit p q cost k
  let μ := collarDrawReference seed haar k
  let a := collarDrawDensity edit p k
  let b := collarDrawDensity edit q k
  let g := fun h => Real.exp (-collarDrawCost edit cost k h)
  obtain ⟨mass,eq⟩ := collar_draw_affinity_proposal_identity seed haar edit em p q pm qm cost cm norm k
  have vm : ν Set.univ = seed Set.univ := mass
  let _ : IsFiniteMeasure ν := ⟨vm.trans_lt (measure_lt_top seed Set.univ)⟩
  have gm : Measurable g := by
    have m (j : ℕ) : Measurable (collarDrawCost edit cost j) := by
      induction j with
      | zero => exact measurable_const
      | succ j ih =>
          exact (ih.comp measurable_fst).add
            ((cm j).comp ((measurable_collar_draw_state edit em j).comp measurable_fst))
    exact (m k).neg.exp
  have am : Measurable a := measurable_collar_draw_density edit em p pm k
  have an : (∫⁻ h,a h ∂μ) = seed Set.univ := collar_draw_density_mass seed haar edit em p pm pn k
  have bn : (∫⁻ h,b h ∂μ) = seed Set.univ := collar_draw_density_mass seed haar edit em q qm qn k
  have af : (∫⁻ h,drawAffinity (a h) (b h) ∂μ) < ∞ := by
    calc
      _ ≤ ∫⁻ h,a h+b h ∂μ := by
        apply lintegral_mono
        intro h
        by_cases ah : a h = ∞
        · simp [ah]
        by_cases bh : b h = ∞
        · simp [bh]
        have a0 : 0 ≤ (a h).toReal := ENNReal.toReal_nonneg
        have b0 : 0 ≤ (b h).toReal := ENNReal.toReal_nonneg
        have h' : Real.sqrt ((a h).toReal*(b h).toReal) ≤ (a h).toReal+(b h).toReal :=
          (Real.sqrt_le_iff).mpr ⟨add_nonneg a0 b0,
            by nlinarith only [sq_nonneg ((a h).toReal-(b h).toReal),mul_nonneg a0 b0]⟩
        have hh := ENNReal.ofReal_le_ofReal h'
        rw [ENNReal.ofReal_add a0 b0,ENNReal.ofReal_toReal ah,ENNReal.ofReal_toReal bh] at hh
        exact hh
      _ < ∞ := by
        rw [lintegral_add_left am,an,bn]
        exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,measure_lt_top _ _⟩
  change (∫⁻ h,drawAffinity (a h) (b h) ∂μ) = ∫⁻ h,ENNReal.ofReal (g h) ∂ν at eq
  have gf : (∫⁻ h,ENNReal.ofReal (g h) ∂ν) ≠ ∞ := (eq ▸ af).ne
  have gi := integrable_toReal_of_lintegral_ne_top gm.ennreal_ofReal.aemeasurable gf
  have gz (h) : (ENNReal.ofReal (g h)).toReal = g h := ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp_rw [gz] at gi
  change _ ≤ ∫⁻ h,drawAffinity (a h) (b h) ∂μ
  rw [eq,← vm]
  apply collar_proposal_mean_pays ν _ C ci gi
  rwa [vm]

/-- A bound on the mean log likelihood under the first law pays
affinity. This permits testing the budget in a stationary replica's
law rather than in the normalized geometric-mean proposal. -/
theorem collar_affinity_of_first_law_mean {H : Type*} [MeasurableSpace H]
    (μ : Measure H) (p q : H → ℝ≥0∞) (pm : Measurable p) (qm : Measurable q)
    (pp : ∀ h, 0 < p h) (qp : ∀ h, 0 < q h)
    (pf : ∀ h, p h ≠ ∞) (qf : ∀ h, q h ≠ ∞)
    (M : ℝ≥0∞) (Mf : M ≠ ∞)
    (pn : (∫⁻ h,p h ∂μ) = M) (qn : (∫⁻ h,q h ∂μ) = M)
    (C : ℝ)
    (ci : Integrable (fun h => Real.log ((p h).toReal/(q h).toReal)) (μ.withDensity p))
    (mean : (∫ h,Real.log ((p h).toReal/(q h).toReal) ∂μ.withDensity p) ≤ C*M.toReal) :
    ENNReal.ofReal (Real.exp (-C/2))*M ≤ ∫⁻ h,drawAffinity (p h) (q h) ∂μ := by
  let ν := μ.withDensity p
  let R := fun h => Real.log ((p h).toReal/(q h).toReal)
  let cost := fun h => (1/2:ℝ)*R h
  let g := fun h => Real.exp (-cost h)
  have vm : ν Set.univ = M := by
    change (μ.withDensity p) Set.univ = M
    rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  let _ : IsFiniteMeasure ν := ⟨vm.trans_lt (lt_top_iff_ne_top.mpr Mf)⟩
  have gm : Measurable g :=
    ((measurable_const.mul (Real.measurable_log.comp (pm.ennreal_toReal.div qm.ennreal_toReal))).neg).exp
  have posP (h) : 0 < (p h).toReal := ENNReal.toReal_pos (pp h).ne' (pf h)
  have posQ (h) : 0 < (q h).toReal := ENNReal.toReal_pos (qp h).ne' (qf h)
  have eqpoint (h) : p h * ENNReal.ofReal (g h) = drawAffinity (p h) (q h) := by
    let a := (p h).toReal
    let b := (q h).toReal
    have a0 : 0 < a := posP h
    have b0 : 0 < b := posQ h
    have gg : g h = Real.sqrt (b/a) := by
      change Real.exp (-((1/2:ℝ)*Real.log (a/b))) = _
      rw [show -((1/2:ℝ)*Real.log (a/b)) = Real.log (b/a)/2 by
        rw [Real.log_div a0.ne' b0.ne',Real.log_div b0.ne' a0.ne']; ring,
        Real.exp_half,Real.exp_log (div_pos b0 a0)]
    have sq : a*Real.sqrt (b/a) = Real.sqrt (a*b) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (div_nonneg b0.le a0.le),Real.sq_sqrt (mul_nonneg a0.le b0.le)]
      field_simp [a0.ne']
    rw [gg,show p h = ENNReal.ofReal a from (ENNReal.ofReal_toReal (pf h)).symm,
      ← ENNReal.ofReal_mul a0.le,sq]
    unfold drawAffinity
    rw [ENNReal.toReal_ofReal a0.le]
  have eq : (∫⁻ h,ENNReal.ofReal (g h) ∂ν) = ∫⁻ h,drawAffinity (p h) (q h) ∂μ := by
    change (∫⁻ h,ENNReal.ofReal (g h) ∂μ.withDensity p) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ pm gm.ennreal_ofReal]
    exact lintegral_congr eqpoint
  have fin : (∫⁻ h,drawAffinity (p h) (q h) ∂μ) < ∞ := by
    calc
      _ ≤ ∫⁻ h,p h+q h ∂μ := by
        apply lintegral_mono
        intro h
        have a0 := (posP h).le
        have b0 := (posQ h).le
        have h' : Real.sqrt ((p h).toReal*(q h).toReal) ≤ (p h).toReal+(q h).toReal :=
          (Real.sqrt_le_iff).mpr ⟨add_nonneg a0 b0,
            by nlinarith only [sq_nonneg ((p h).toReal-(q h).toReal),mul_nonneg a0 b0]⟩
        have hh := ENNReal.ofReal_le_ofReal h'
        rw [ENNReal.ofReal_add a0 b0,ENNReal.ofReal_toReal (pf h),ENNReal.ofReal_toReal (qf h)] at hh
        exact hh
      _ < ∞ := by
        rw [lintegral_add_left pm,pn,qn]
        exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr Mf,lt_top_iff_ne_top.mpr Mf⟩
  have gi := integrable_toReal_of_lintegral_ne_top gm.ennreal_ofReal.aemeasurable (eq.trans_lt fin).ne
  have gz (h) : (ENNReal.ofReal (g h)).toReal = g h := ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp_rw [gz] at gi
  have cI : Integrable cost ν := ci.const_mul _
  have cM : (∫ h,cost h ∂ν) ≤ (C/2)*(ν Set.univ).toReal := by
    unfold cost
    rw [integral_const_mul,vm]
    linarith only [mean]
  rw [← vm,← eq,show -C/2 = -(C/2) by ring]
  exact collar_proposal_mean_pays ν cost (C/2) cI gi cM

omit [MeasurableSpace Z] [MeasurableSpace A] in
/-- Log likelihood along the shared history is additive in the
conditional log likelihoods, with the actual state before each draw. -/
theorem collar_draw_log_likelihood_eq_sum (edit : ℕ → Z × A → Z)
    (p q : ℕ → Z × A → ℝ≥0∞)
    (pp : ∀ j z, 0 < p j z) (qp : ∀ j z, 0 < q j z)
    (pf : ∀ j z, p j z ≠ ∞) (qf : ∀ j z, q j z ≠ ∞) (k : ℕ)
    (h : CollarDrawHistory Z A k) :
    Real.log ((collarDrawDensity edit p k h).toReal/(collarDrawDensity edit q k h).toReal) =
      (let L : (j : ℕ) → CollarDrawHistory Z A j → ℝ :=
        fun j => fun h => Real.log ((collarDrawDensity edit p j h).toReal/
          (collarDrawDensity edit q j h).toReal)
       match k, h with
       | 0, _ => 0
       | j+1, hu =>
           let z := (collarDrawState edit j hu.1,hu.2)
           L j hu.1 + Real.log ((p j z).toReal/(q j z).toReal)) := by
  have positive (d : ℕ → Z × A → ℝ≥0∞) (dp : ∀ j z, 0 < d j z) (j)
      (h : CollarDrawHistory Z A j) : 0 < collarDrawDensity edit d j h := by
    induction j with
    | zero => exact zero_lt_one
    | succ j ih => exact ENNReal.mul_pos (ih h.1).ne' (dp _ _).ne'
  cases k with
  | zero => simp [collarDrawDensity]
  | succ j =>
      let z := (collarDrawState edit j h.1,h.2)
      let a := collarDrawDensity edit p j h.1
      let b := collarDrawDensity edit q j h.1
      have a0 := ENNReal.toReal_pos (positive p pp j h.1).ne' (collar_draw_density_ne_top edit p pf j h.1)
      have b0 := ENNReal.toReal_pos (positive q qp j h.1).ne' (collar_draw_density_ne_top edit q qf j h.1)
      have p0 := ENNReal.toReal_pos (pp j z).ne' (pf j z)
      have q0 := ENNReal.toReal_pos (qp j z).ne' (qf j z)
      change Real.log ((a*p j z).toReal/(b*q j z).toReal) =
        Real.log (a.toReal/b.toReal)+Real.log ((p j z).toReal/(q j z).toReal)
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul,mul_div_mul_comm,
        Real.log_mul (div_pos a0 b0).ne' (div_pos p0 q0).ne']


/-- The expected log likelihood under the first draw law splits into
the prefix entropy and the first-law mean of the next conditional
entropy. The conditional densities are evaluated at the actual
shared state, before the refresh. -/
theorem collar_draw_first_law_entropy_step
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ j, Measurable (edit j))
    (p q : ℕ → Z × A → ℝ≥0∞) (pm : ∀ j, Measurable (p j)) (qm : ∀ j, Measurable (q j))
    (pp : ∀ j z, 0 < p j z) (qp : ∀ j z, 0 < q j z)
    (pf : ∀ j z, p j z ≠ ∞) (qf : ∀ j z, q j z ≠ ∞)
    (pn : ∀ j z, (∫⁻ u,p j (z,u) ∂haar) = 1) (k : ℕ)
    {D : ℝ} (bound : ∀ z, |Real.log ((p k z).toReal/(q k z).toReal)| ≤ D) :
    let ν := fun j => (collarDrawReference seed haar j).withDensity (collarDrawDensity edit p j)
    let L := fun j h => Real.log ((collarDrawDensity edit p j h).toReal /
      (collarDrawDensity edit q j h).toReal)
    let K := fun z : Z => ∫ u, (p k (z,u)).toReal *
      Real.log ((p k (z,u)).toReal/(q k (z,u)).toReal) ∂haar
    Integrable (L k) (ν k) → Integrable (L (k+1)) (ν (k+1)) →
    (∫ h,L (k+1) h ∂ν (k+1)) =
      (∫ h,L k h ∂ν k) + ∫ h,K (collarDrawState edit k h) ∂ν k := by
  intro ν L K prev hi
  let H := CollarDrawHistory Z A k
  let μ := collarDrawReference seed haar k
  let d := collarDrawDensity edit p k
  let state := collarDrawState edit k
  let row := fun hu : H × A => p k (state hu.1,hu.2)
  let e := fun hu : H × A => d hu.1 * row hu
  have dm : Measurable d := measurable_collar_draw_density edit em p pm k
  have sm := measurable_collar_draw_state edit em k
  have em' : Measurable e :=
    (dm.comp measurable_fst).mul ((pm k).comp ((sm.comp measurable_fst).prodMk measurable_snd))
  have ef : ∀ᵐ hu ∂μ.prod haar,e hu < ∞ := Eventually.of_forall fun hu =>
    lt_top_iff_ne_top.mpr (collar_draw_density_ne_top edit p pf (k+1) hu)
  have df : ∀ᵐ h ∂μ,d h < ∞ := Eventually.of_forall fun h =>
    lt_top_iff_ne_top.mpr (collar_draw_density_ne_top edit p pf k h)
  change Integrable (L (k+1)) ((μ.prod haar).withDensity e) at hi
  have I := (integrable_withDensity_iff_integrable_smul' em' ef).mp hi
  change (∫ h,L (k+1) h ∂(μ.prod haar).withDensity e) =
    (∫ h,L k h ∂μ.withDensity d) + ∫ h,K (state h) ∂μ.withDensity d
  rw [integral_withDensity_eq_integral_toReal_smul em' ef,
    integral_withDensity_eq_integral_toReal_smul dm df,integral_withDensity_eq_integral_toReal_smul dm df,
    integral_prod _ I]
  have inner (h : H) :
      (∫ u,(e (h,u)).toReal • L (k+1) (h,u) ∂haar) =
        (d h).toReal • L k h + (d h).toReal • K (state h) := by
    let P := fun u => p k (state h,u)
    let Q := fun u => q k (state h,u)
    let logRatio := fun u => Real.log ((P u).toReal/(Q u).toReal)
    have Pm : Measurable P := (pm k).comp (measurable_const.prodMk measurable_id)
    have Qm : Measurable Q := (qm k).comp (measurable_const.prodMk measurable_id)
    have Pi : Integrable (fun u => (P u).toReal) haar :=
      integrable_toReal_of_lintegral_ne_top Pm.aemeasurable (by rw [pn]; simp)
    have Pr : (∫ u,(P u).toReal ∂haar) = 1 := by
      have E := ofReal_integral_eq_lintegral_ofReal Pi
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      simp_rw [show ∀ u, ENNReal.ofReal (P u).toReal = P u from
        fun u => ENNReal.ofReal_toReal (pf k (state h,u))] at E
      have J := congrArg ENNReal.toReal (E.trans (pn k (state h)))
      simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg),
        ENNReal.toReal_one] using J
    have Ri : Integrable (fun u => (P u).toReal*logRatio u) haar := by
      refine (Pi.mul_const D).mono' (Pm.ennreal_toReal.mul
        (Real.measurable_log.comp (Pm.ennreal_toReal.div Qm.ennreal_toReal))).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bound (state h,u)) ENNReal.toReal_nonneg
    have innerEq (u : A) : (e (h,u)).toReal • L (k+1) (h,u) =
        (d h).toReal * ((P u).toReal * L k h+(P u).toReal*logRatio u) := by
      have E := collar_draw_log_likelihood_eq_sum edit p q pp qp pf qf (k+1) (h,u)
      change L (k+1) (h,u) = L k h+logRatio u at E
      rw [E]
      change (d h*P u).toReal * _ = _
      rw [ENNReal.toReal_mul]
      ring
    calc
      _ = ∫ u,(d h).toReal * ((P u).toReal * L k h+(P u).toReal*logRatio u) ∂haar :=
        integral_congr_ae (Eventually.of_forall innerEq)
      _ = _ := by
        rw [integral_const_mul,integral_add (Pi.mul_const _) Ri,integral_mul_const,Pr,one_mul]
        change (d h).toReal * (L k h + K (state h)) = _
        simp only [mul_add,smul_eq_mul]
  have J : Integrable (fun h : H =>
      (d h).toReal • L k h + (d h).toReal • K (state h)) μ :=
    I.integral_prod_left.congr (Eventually.of_forall inner)
  have prec : Integrable (fun h => (d h).toReal • L k h) μ :=
    (integrable_withDensity_iff_integrable_smul' dm df).mp prev
  have last : Integrable (fun h => (d h).toReal • K (state h)) μ :=
    (J.sub prec).congr (Eventually.of_forall fun h => add_sub_cancel_left _ _)
  exact (integral_congr_ae (Eventually.of_forall inner)).trans (integral_add prec last)


/-- The full first-law log likelihood is the sum of conditional
entropies at the appropriate prefixes. No geometric-mean reweighting
enters any of the prefix expectations. -/
theorem collar_draw_first_law_entropy_sum
    (seed : Measure Z) [IsFiniteMeasure seed] (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → Z × A → Z) (em : ∀ j, Measurable (edit j))
    (p q : ℕ → Z × A → ℝ≥0∞) (pm : ∀ j, Measurable (p j)) (qm : ∀ j, Measurable (q j))
    (pp : ∀ j z, 0 < p j z) (qp : ∀ j z, 0 < q j z)
    (pf : ∀ j z, p j z ≠ ∞) (qf : ∀ j z, q j z ≠ ∞)
    (pn : ∀ j z, (∫⁻ u,p j (z,u) ∂haar) = 1) (k : ℕ)
    (bound : ∀ j < k, ∃ D : ℝ, ∀ z, |Real.log ((p j z).toReal/(q j z).toReal)| ≤ D) :
    let ν := fun j => (collarDrawReference seed haar j).withDensity (collarDrawDensity edit p j)
    let L := fun j h => Real.log ((collarDrawDensity edit p j h).toReal /
      (collarDrawDensity edit q j h).toReal)
    let K := fun j (z : Z) => ∫ u, (p j (z,u)).toReal *
      Real.log ((p j (z,u)).toReal/(q j (z,u)).toReal) ∂haar
    (∀ j ≤ k, Integrable (L j) (ν j)) →
    (∫ h,L k h ∂ν k) = ∑ j : Fin k, ∫ h,K j (collarDrawState edit j h) ∂ν j := by
  intro ν L K hi
  induction k with
  | zero => simp [L,collarDrawDensity]
  | succ k ih =>
    have prev := ih (fun j hj => bound j (by omega)) (fun j hj => hi j (by omega))
    obtain ⟨D,pay⟩ := bound k (by omega)
    have next := collar_draw_first_law_entropy_step seed haar edit em p q pm qm pp qp pf qf pn
      k pay (hi k (by omega)) (hi (k+1) le_rfl)
    change (∫ h,L (k+1) h ∂ν (k+1)) =
      (∫ h,L k h ∂ν k) + ∫ h,K k (collarDrawState edit k h) ∂ν k at next
    rw [next,prev,Fin.sum_univ_castSucc]
    rfl

set_option maxHeartbeats 750000 in
theorem collar_draw_common_readout
    {X Y : Type u} {O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O]
    (seed : Measure (X × Y)) [IsFiniteMeasure seed]
    (haar : Measure A) [IsProbabilityMeasure haar]
    (edit : ℕ → (X × Y) × A → X × Y) (em : ∀ j, Measurable (edit j))
    (e₁ : ℕ → X × A → X) (e₂ : ℕ → Y × A → Y)
    (m₁ : ∀ j, Measurable (e₁ j)) (m₂ : ∀ j, Measurable (e₂ j))
    (commute₁ : ∀ j z a, (edit j (z,a)).1 = e₁ j (z.1,a))
    (commute₂ : ∀ j z a, (edit j (z,a)).2 = e₂ j (z.2,a))
    (p : ℕ → X → A → ℝ≥0∞) (q : ℕ → Y → A → ℝ≥0∞)
    (pm : ∀ j, Measurable (Function.uncurry (p j)))
    (qm : ∀ j, Measurable (Function.uncurry (q j)))
    (pn : ∀ j z, (∫⁻ a,p j z a ∂haar) = 1) (qn : ∀ j z, (∫⁻ a,q j z a ∂haar) = 1)
    (pf : ∀ j z a, p j z a ≠ ∞) (qf : ∀ j z a, q j z a ≠ ∞)
    (u : Measure X) (v : Measure Y)
    (start₁ : seed.map Prod.fst ≤ u) (start₂ : seed.map Prod.snd ≤ v)
    (stat₁ : ∀ j, conditionalRefresh haar (p j) (pm j) (e₁ j) (m₁ j) ∘ₘ u = u)
    (stat₂ : ∀ j, conditionalRefresh haar (q j) (qm j) (e₂ j) (m₂ j) ∘ₘ v = v)
    (f : X → O) (g : Y → O) (fm : Measurable f) (gm : Measurable g)
    (k : ℕ) (same : ∀ᵐ h ∂collarDrawReference seed haar k,
      f (collarDrawState edit k h).1 = g (collarDrawState edit k h).2)
    {c : ℝ} (hc : 0 < c)
    (pay :
      let a := collarDrawDensity edit (fun j z => p j z.1.1 z.2) k
      let b := collarDrawDensity edit (fun j z => q j z.1.2 z.2) k
      ENNReal.ofReal c*seed Set.univ ≤
        ∫⁻ h,drawAffinity (a h) (b h) ∂collarDrawReference seed haar k) :
    ∃ w : Measure O, w ≤ u.map f ∧ w ≤ v.map g ∧ ENNReal.ofReal (c^2/2)*seed Set.univ ≤ w Set.univ := by
  let μ := collarDrawReference seed haar k
  let p' := fun j (z : (X × Y) × A) => p j z.1.1 z.2
  let q' := fun j (z : (X × Y) × A) => q j z.1.2 z.2
  let a := collarDrawDensity edit p' k
  let b := collarDrawDensity edit q' k
  have p'm (j) : Measurable (p' j) := (pm j).comp (measurable_fst.fst.prodMk measurable_snd)
  have q'm (j) : Measurable (q' j) := (qm j).comp (measurable_fst.snd.prodMk measurable_snd)
  have hl := collar_draw_marginal seed haar edit em Prod.fst measurable_fst e₁ m₁
    commute₁ p pm u start₁ stat₁ k
  have hr := collar_draw_marginal seed haar edit em Prod.snd measurable_snd e₂ m₂
    commute₂ q qm v start₂ stat₂ k
  let T := f ∘ Prod.fst ∘ collarDrawState edit k
  let U := g ∘ Prod.snd ∘ collarDrawState edit k
  have s := measurable_collar_draw_state edit em k
  have tm : Measurable T := fm.comp (measurable_fst.comp s)
  have an : (∫⁻ h,a h ∂μ) = seed Set.univ :=
    collar_draw_density_mass seed haar edit em p' p'm (fun j z => pn j z.1) k
  have bn : (∫⁻ h,b h ∂μ) = seed Set.univ :=
    collar_draw_density_mass seed haar edit em q' q'm (fun j z => qn j z.2) k
  refine collar_common_readout_from_finite_affinity μ a b
    (measurable_collar_draw_density edit em p' p'm k)
    (measurable_collar_draw_density edit em q' q'm k)
    (collar_draw_density_ne_top edit p' (fun j z => pf j z.1.1 z.2) k)
    (collar_draw_density_ne_top edit q' (fun j z => qf j z.1.2 z.2) k)
    _ (measure_lt_top seed _).ne an bn T U tm same _ _ ?_ ?_ hc pay
  · have h := Measure.map_mono hl fm
    rwa [Measure.map_map fm (measurable_fst.comp s)] at h
  · have h := Measure.map_mono hr gm
    rwa [Measure.map_map gm (measurable_snd.comp s)] at h


end DrawHistory

section CollarRead

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

variable {a : Axis} {n : Side} {N : ℕ}

/-- The exterior data seen by the straddling plaquettes. This records
parent data too if a straddler reaches the initial slice. -/
abbrev WilsonExteriorCollar (R : Finset (PinnedLink N a n)) :=
  {v // v ∈ pinnedExteriorCollar R} → SUtwo.El

private theorem collar_read_is_free (R : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (he : (j.succ,e) ∈ pinnedExteriorCollar R) : ¬wilsonShellInterior R (j,e) :=
  (Finset.mem_sdiff.mp he).2

def readWilsonExteriorCollar (R : Finset (PinnedLink N a n))
    (y : WilsonShellExteriorLeaf R) : WilsonExteriorCollar R :=
  fun v => Fin.cases
    (motive := fun t => ∀ e, (t,e) ∈ pinnedExteriorCollar R → SUtwo.El)
    (fun e _ => y.1 e)
    (fun j e he => y.2 ⟨(j,e),collar_read_is_free R j e he⟩) v.1.1 v.1.2 v.2

theorem measurable_read_wilson_exterior_collar (R : Finset (PinnedLink N a n)) :
    Measurable (readWilsonExteriorCollar R) := by
  apply measurable_pi_lambda
  rintro ⟨⟨t,e⟩,he⟩
  induction t using Fin.cases with
  | zero => exact (measurable_pi_apply e).comp measurable_fst
  | succ j => exact (measurable_pi_apply (⟨(j,e),collar_read_is_free R j e he⟩ :
      {v // ¬ wilsonShellInterior R v})).comp measurable_snd

/-- Complete a collar record by the identity on omitted exterior
links. This section is used only to evaluate a function already
constant on the fibres of the collar read. -/
def fillWilsonExteriorCollar (R : Finset (PinnedLink N a n))
    (x : WilsonExteriorCollar R) : WilsonShellExteriorLeaf R := by
  classical
  exact (fun e => if h : (0,e) ∈ pinnedExteriorCollar R then x ⟨_,h⟩ else 1,
    fun v => if h : (v.1.1.succ,v.1.2) ∈ pinnedExteriorCollar R then x ⟨_,h⟩ else 1)

theorem measurable_fill_wilson_exterior_collar (R : Finset (PinnedLink N a n)) :
    Measurable (fillWilsonExteriorCollar R) := by
  classical
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro e
    by_cases he : (0,e) ∈ pinnedExteriorCollar R
    · simpa only [fillWilsonExteriorCollar,dif_pos he] using
        (measurable_pi_apply (⟨(0,e),he⟩ : {v // v ∈ pinnedExteriorCollar R}))
    · simp only [dif_neg he]
      exact measurable_const
  · apply measurable_pi_lambda
    intro v
    by_cases he : (v.1.1.succ,v.1.2) ∈ pinnedExteriorCollar R
    · simpa only [fillWilsonExteriorCollar,dif_pos he] using
        (measurable_pi_apply (⟨(v.1.1.succ,v.1.2),he⟩ : {u // u ∈ pinnedExteriorCollar R}))
    · simp only [dif_neg he]
      exact measurable_const

theorem read_fill_wilson_exterior_collar (R : Finset (PinnedLink N a n))
    (x : WilsonExteriorCollar R) :
    readWilsonExteriorCollar R (fillWilsonExteriorCollar R x) = x := by
  classical
  funext v
  rcases v with ⟨⟨t,e⟩,he⟩
  induction t using Fin.cases with
  | zero =>
    change (if h : (0,e) ∈ pinnedExteriorCollar R then x ⟨_,h⟩ else 1) = _
    rw [dif_pos he]
  | succ j =>
    change (if h : (j.succ,e) ∈ pinnedExteriorCollar R then x ⟨_,h⟩ else 1) = _
    rw [dif_pos he]

private theorem joined_paired_exterior_collar_read (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (y z : WilsonShellExteriorLeaf R)
    (v : {v // v ∈ pinnedExteriorCollar R}) :
    let w := joinStationaryShell R (x,zipShellExterior R (y,z))
    pinnedHistoryLink w.1 w.2 v.1 = (readWilsonExteriorCollar R y v,readWilsonExteriorCollar R z v) := by
  intro w
  rcases v with ⟨⟨t,e⟩,he⟩
  induction t using Fin.cases with
  | zero => rfl
  | succ j =>
    have free := collar_read_is_free R j e he
    change ((Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)).symm
      (x,(zipShellExterior R (y,z)).2)) (j,e) = _
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg free]
    rfl

/-- For fixed interiors, the normalized exterior likelihood ratio
can be read on the straddling collar. This uses the exact Wilson
cross-ratio identity for swapping two completions. -/
theorem wilson_single_exterior_ratio_congr_collar {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : ShellInteriorField R) (y y' : WilsonShellExteriorLeaf R)
    (same : readWilsonExteriorCollar R y = readWilsonExteriorCollar R y') :
    let p := wilsonSingleShellExteriorDensity β R (fun v => (x v).1)
    let q := wilsonSingleShellExteriorDensity β R (fun v => (x v).2)
    q y/p y = q y'/p y' := by
  intro p q
  classical
  let w := joinStationaryShell R (x,zipShellExterior R (y,y'))
  let w' := joinStationaryShell R (x,zipShellExterior R (y',y'))
  have trace (v : PinnedLink N a n) (hv : v ∈ pinnedExteriorCollar R) :
      pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink w'.1 w'.2 v := by
    have a := joined_paired_exterior_collar_read R x y y' ⟨v,hv⟩
    have b := joined_paired_exterior_collar_read R x y' y' ⟨v,hv⟩
    rw [same] at a
    exact a.trans b.symm
  have h := wilson_shell_exterior_likelihood_congr_collar hβ R noParent x
    (zipShellExterior R (y,y')) (zipShellExterior R (y',y')) trace
  change wilsonShellExteriorDensity β R x (zipShellExterior R (y',y)) /
      wilsonShellExteriorDensity β R x (zipShellExterior R (y,y')) =
    wilsonShellExteriorDensity β R x (zipShellExterior R (y',y')) /
      wilsonShellExteriorDensity β R x (zipShellExterior R (y',y')) at h
  simp only [wilson_shell_exterior_density_factorizes] at h
  change (p y' * q y)/(p y*q y') = (p y'*q y')/(p y'*q y') at h
  have py0 : p y ≠ 0 := (wilson_single_shell_density_pos hβ R _ y).ne'
  have py'0 : p y' ≠ 0 := (wilson_single_shell_density_pos hβ R _ y').ne'
  have qy'0 : q y' ≠ 0 := (wilson_single_shell_density_pos hβ R _ y').ne'
  rw [div_self (mul_ne_zero py'0 qy'0)] at h
  have hh := (div_eq_iff (mul_ne_zero py0 qy'0)).mp h
  apply (div_eq_div_iff py0 py'0).mpr
  linarith only [hh]

end CollarRead


section CollarRead

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

variable {a : Axis} {n : Side} {N : ℕ}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

/-- The one-sheet exterior law with its own partition normalization. -/
def wilsonSingleShellExteriorLaw (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) : Measure (WilsonShellExteriorLeaf R) :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let p := wilsonSingleShellExteriorDensity β R x
  μ.withDensity (fun y => ENNReal.ofReal (p y/(∫ z,p z ∂μ)))

/-- The native one-sheet exterior normalization gives a probability
law on every held interior. -/
theorem wilson_single_shell_exterior_probability {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R) :
    IsProbabilityMeasure (wilsonSingleShellExteriorLaw β R x) := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let p := wilsonSingleShellExteriorDensity β R x
  let Z := ∫ y,p y ∂μ
  have zp : 0 < Z := wilson_single_shell_integral_pos hβ R x μ
  have I : Integrable (fun y => p y/Z) μ :=
    (wilson_single_shell_density_bm hβ R x).int.div_const Z
  constructor
  change (μ.withDensity (fun y => ENNReal.ofReal (p y/Z))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal I
      (Eventually.of_forall fun y => div_nonneg (wilson_single_shell_density_pos hβ R x y).le zp.le),
    integral_div,div_self zp.ne',ENNReal.ofReal_one]

/-- Partition integral of one exterior above the chosen held field. -/
def wilsonSingleShellPartition (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) : ℝ :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  ∫ y, wilsonSingleShellExteriorDensity β R x y ∂μ

/-- The weight of an actual held pair when both exterior fibres
are normalized. -/
def wilsonHeldPairWeight (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) : ℝ :=
  wilsonSingleShellPartition β R (fun v => (x v).1) *
    wilsonSingleShellPartition β R (fun v => (x v).2)

/-- Drawing the held reads with their original weight and drawing the
two normalized exteriors recovers the physical stationary pair law. -/
theorem wilson_stationary_pair_path_integral_normalized_shell
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (F : PairedHistory N a n → ℝ) (Fb : BM F) :
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} =>
      SUtwo.probHaar.prod SUtwo.probHaar)
    (∫ w,F w ∂wilsonStationaryPairPathLaw β N) =
      ∫ x : ShellInteriorField R, wilsonHeldPairWeight β R x *
        (∫ y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R,
          F (joinStationaryShell R (x,zipShellExterior R y))
          ∂(wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).prod
            (wilsonSingleShellExteriorLaw β R (fun v => (x v).2))) ∂interior := by
  intro interior
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  rw [wilson_stationary_pair_path_integral_over_exterior_sheets hβ R F Fb]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  let p := wilsonSingleShellExteriorDensity β R (fun v => (x v).1)
  let q := wilsonSingleShellExteriorDensity β R (fun v => (x v).2)
  let P := wilsonSingleShellPartition β R (fun v => (x v).1)
  let Q := wilsonSingleShellPartition β R (fun v => (x v).2)
  let g := fun y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R =>
    F (joinStationaryShell R (x,zipShellExterior R y))
  have pp : 0 < P := wilson_single_shell_integral_pos hβ R _ μ
  have qp : 0 < Q := wilson_single_shell_integral_pos hβ R _ μ
  let l := fun y => ENNReal.ofReal (p y/P)
  let r := fun y => ENNReal.ofReal (q y/Q)
  have lm : Measurable l := ((wilson_single_shell_density_bm hβ R _).1.div_const P).ennreal_ofReal
  have rm : Measurable r := ((wilson_single_shell_density_bm hβ R _).1.div_const Q).ennreal_ofReal
  change (∫ y,(p y.1*q y.2)*g y ∂μ.prod μ) =
    (P*Q)*(∫ y,g y ∂(μ.withDensity l).prod (μ.withDensity r))
  rw [prod_withDensity lm rm]
  let a := fun y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R => l y.1*r y.2
  have am : Measurable a := (lm.comp measurable_fst).mul (rm.comp measurable_snd)
  change _ = (P*Q)*(∫ y,g y ∂(μ.prod μ).withDensity a)
  rw [integral_withDensity_eq_integral_toReal_smul am
    (Eventually.of_forall fun y => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun y => ?_)
  change (p y.1*q y.2)*g y = P*Q * ((ENNReal.ofReal (p y.1/P) *
    ENNReal.ofReal (q y.2/Q)).toReal • g y)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (div_nonneg (wilson_single_shell_density_pos hβ R _ y.1).le pp.le),
    ENNReal.toReal_ofReal (div_nonneg (wilson_single_shell_density_pos hβ R _ y.2).le qp.le),
    smul_eq_mul]
  field_simp [pp.ne',qp.ne']
  change p y.1*q y.2*g y = g y*p y.1*q y.2
  ring

def pairedHistoryFirst (w : PairedHistory N a n) :
    Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) :=
  (w.1.1,fun j => (w.2 j).1)

def pairedHistorySecond (w : PairedHistory N a n) :
    Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) :=
  (w.1.2,fun j => (w.2 j).2)

theorem measurable_paired_history_first :
    Measurable (pairedHistoryFirst (a := a) (n := n) (N := N)) := by
  apply measurable_fst.fst.prodMk
  apply measurable_pi_lambda
  intro j
  have ev : Measurable (fun w : PairedHistory N a n => w.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact ev.fst

theorem measurable_paired_history_second :
    Measurable (pairedHistorySecond (a := a) (n := n) (N := N)) := by
  apply measurable_fst.snd.prodMk
  apply measurable_pi_lambda
  intro j
  have ev : Measurable (fun w : PairedHistory N a n => w.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact ev.snd

set_option maxHeartbeats 1100000 in
/-- The original pair law assigns the square of the single-sheet
mass to a common measurable endpoint condition on both sheets. -/
private theorem wilson_stationary_pair_event_balance {β : ℝ} (hβ : 0 ≤ β)
    (S : Set (Leaf SUtwo a n × (Fin N → Leaf SUtwo a n))) (Sm : MeasurableSet S) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (μ.real {w | pairedHistoryFirst w ∈ S ∧ pairedHistorySecond w ∈ S} =
      (μ.real {w | pairedHistoryFirst w ∈ S})^2) ∧
    μ.real {w | pairedHistorySecond w ∈ S} = μ.real {w | pairedHistoryFirst w ∈ S} := by
  intro μ
  let R : Finset (PinnedLink N a n) := ∅
  let x : ShellInteriorField R := fun _ => 1
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R (fun v => (x v).1)
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R (fun v => (x v).2)
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have same : Q = L := rfl
  have unique (y : ShellInteriorField R) : y = x := by
    funext v
    have h : (v.1.1.succ,v.1.2) ∈ R := v.2
    exact (Finset.notMem_empty _ h).elim
  let join := fun y => joinStationaryShell R (x,zipShellExterior R y)
  let H := wilsonHeldPairWeight β R x
  have split (G : PairedHistory N a n → ℝ) (Gb : BM G) :
      (∫ w,G w ∂μ) = H*(∫ y,G (join y) ∂L.prod Q) := by
    change (∫ w,G w ∂wilsonStationaryPairPathLaw β N) = _
    rw [wilson_stationary_pair_path_integral_normalized_shell hβ R G Gb]
    have e (y : ShellInteriorField R) : y = x := unique y
    simp_rw [e]
    simp [H,join,L,Q]
  have H1 : H = 1 := by
    have h := split (fun _ => (1:ℝ)) (BM.const 1)
    simpa using h.symm
  let U := pairedHistoryFirst (a := a) (n := n) (N := N) ⁻¹' S
  let V := pairedHistorySecond (a := a) (n := n) (N := N) ⁻¹' S
  have Um : MeasurableSet U := measurable_paired_history_first Sm
  have Vm : MeasurableSet V := measurable_paired_history_second Sm
  let D := (joinSingleShell R (fun v => (x v).1)) ⁻¹' S
  have Dm : MeasurableSet D := ((join_single_shell_measurable R).comp
    (measurable_const.prodMk measurable_id)) Sm
  have h₁ (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      join y ∈ U ↔ y.1 ∈ D := by
    change pairedHistoryFirst (join y) ∈ S ↔ y.1 ∈ D
    have p := (join_shell_replica_projection R x y).1
    change pairedHistoryFirst (join y) = joinSingleShell R (fun v => (x v).1) y.1 at p
    rw [p]
    rfl
  have h₂ (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      join y ∈ V ↔ y.2 ∈ D := by
    change pairedHistorySecond (join y) ∈ S ↔ y.2 ∈ D
    have p := (join_shell_replica_projection R x y).2
    change pairedHistorySecond (join y) = joinSingleShell R (fun v => (x v).2) y.2 at p
    rw [p]
    rfl
  have ind (T : Set (PairedHistory N a n)) (Tm : MeasurableSet T) :
      μ.real T = (L.prod Q).real (join ⁻¹' T) := by
    have b : BM (T.indicator (1 : PairedHistory N a n → ℝ)) := by
      refine ⟨measurable_const.indicator Tm,1,?_⟩
      intro w
      classical
      by_cases hw : w ∈ T <;> simp [hw]
    have eq := split (T.indicator (1 : PairedHistory N a n → ℝ)) b
    have Jm : Measurable join :=
      (joinStationaryShell R).measurable.comp (measurable_const.prodMk
        ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
          (measurable_pi_lambda _ fun v =>
            ((measurable_pi_apply v).comp measurable_fst.snd).prodMk
              ((measurable_pi_apply v).comp measurable_snd.snd))))
    change (∫ w,T.indicator (1 : PairedHistory N a n → ℝ) w ∂μ) =
      H*(∫ y,(join ⁻¹' T).indicator (1 : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R → ℝ)
        y ∂L.prod Q) at eq
    rwa [integral_indicator_one Tm,integral_indicator_one (Jm Tm),H1,one_mul] at eq
  have first : join ⁻¹' U = D ×ˢ (Set.univ : Set (WilsonShellExteriorLeaf R)) := by
    ext y
    simpa using h₁ y
  have both : join ⁻¹' (U ∩ V) = D ×ˢ D := by
    ext y
    change (join y ∈ U ∧ join y ∈ V) ↔ (y.1 ∈ D ∧ y.2 ∈ D)
    rw [h₁,h₂]
  have second : join ⁻¹' V = (Set.univ : Set (WilsonShellExteriorLeaf R)) ×ˢ D := by
    ext y
    simpa using h₂ y
  constructor
  · change μ.real (U ∩ V) = (μ.real U)^2
    rw [ind (U ∩ V) (Um.inter Vm),ind U Um,both,first,
      measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,same,pow_two]
  · change μ.real V = μ.real U
    rw [ind V Vm,ind U Um,second,first,measureReal_prod_prod,measureReal_prod_prod,
      probReal_univ,probReal_univ,one_mul,mul_one,same]

/-- The original pair law assigns the square of the single-sheet
mass to the common event on both physical sheets. -/
theorem wilson_stationary_pair_same_event_mass_sq {β : ℝ} (hβ : 0 ≤ β)
    (S : Set (Leaf SUtwo a n × (Fin N → Leaf SUtwo a n))) (Sm : MeasurableSet S) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.real {w | pairedHistoryFirst w ∈ S ∧ pairedHistorySecond w ∈ S} =
      (μ.real {w | pairedHistoryFirst w ∈ S})^2 :=
  (wilson_stationary_pair_event_balance hβ S Sm).1

theorem wilson_stationary_pair_history_marginals_eq {β : ℝ}
    (hβ : 0 ≤ β) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map pairedHistorySecond = μ.map pairedHistoryFirst := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  ext S Sm
  rw [Measure.map_apply measurable_paired_history_second Sm,
    Measure.map_apply measurable_paired_history_first Sm]
  have h := (wilson_stationary_pair_event_balance hβ S Sm).2
  change (μ (pairedHistorySecond ⁻¹' S)).toReal =
    (μ (pairedHistoryFirst ⁻¹' S)).toReal at h
  have h' := congrArg ENNReal.ofReal h
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'

/-- A collar member is already admitted at the very next stencil
shell. In particular, time padding is a condition on the indexed
plaquette supports. -/
theorem pinned_exterior_collar_stencil_time_bound
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ)
    {v : PinnedLink N a n} (hv : v ∈ pinnedExteriorCollar (pinnedStencilShell i S r)) :
    i.val ≤ v.1.val+(r+1) ∧ v.1.val ≤ i.val+(r+1) := by
  classical
  have hm := (Finset.mem_sdiff.mp hv).1
  obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hm
  have next := (pinned_stencil_shell_support_between i S hk hv).1
  exact pinned_stencil_shell_time_bound i S (r+1) next

theorem pinned_exterior_collar_stencil_no_parent
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) (past : r+1 < i.val) :
    ∀ e : Tile a n, (0,e) ∉ pinnedExteriorCollar (pinnedStencilShell i S r) := by
  intro e h
  have t := (pinned_exterior_collar_stencil_time_bound i S r h).1
  simp only [Fin.val_zero,zero_add] at t
  exact (not_le_of_gt past) t

theorem pinned_exterior_collar_stencil_no_terminal
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) (future : i.val+(r+1) < N) :
    ∀ j : Fin N, ∀ e : Tile a n,
      (j.succ,e) ∈ pinnedExteriorCollar (pinnedStencilShell i S r) → j.val+1 < N := by
  intro j e h
  exact ((pinned_exterior_collar_stencil_time_bound i S r h).2).trans_lt future

/-- An empty collar is already fully matched. Its probability mass
requires no draw and no arbitrary default member. -/
theorem wilson_empty_collar_full_common_mass {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (empty : pinnedExteriorCollar R = ∅) :
    ∃ w : Measure (WilsonExteriorCollar R),
      w = (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).map (readWilsonExteriorCollar R) ∧
      w = (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)).map (readWilsonExteriorCollar R) ∧
      w Set.univ = 1 := by
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R (fun v => (x v).1)
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R (fun v => (x v).2)
  let f := readWilsonExteriorCollar R
  have fm : Measurable f := measurable_read_wilson_exterior_collar R
  let t : WilsonExteriorCollar R := fun _ => 1
  have eq (y) : f y = t := by
    funext v
    exact ((Finset.eq_empty_iff_forall_notMem.mp empty) v.val v.property).elim
  have eqL : L.map f = Measure.dirac t := by
    rw [Measure.map_congr (Eventually.of_forall eq),Measure.map_const,measure_univ,one_smul]
  have eqQ : Q.map f = Measure.dirac t := by
    rw [Measure.map_congr (Eventually.of_forall eq),Measure.map_const,measure_univ,one_smul]
  exact ⟨Measure.dirac t,eqL.symm,eqQ.symm,measure_univ⟩

/-- Any common submeasure of the projected collar laws pays the true
one-sheet overlap. The separating event of the two normalized densities
is determined by the collar, so omitted exterior coordinates carry no
additional penalty in this comparison. -/
theorem wilson_single_shell_overlap_ge_collar_submeasure {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : ShellInteriorField R) (w : Measure (WilsonExteriorCollar R))
    (left : w ≤ (wilsonSingleShellExteriorLaw β R (fun z => (x z).1)).map
      (readWilsonExteriorCollar R))
    (right : w ≤ (wilsonSingleShellExteriorLaw β R (fun z => (x z).2)).map
      (readWilsonExteriorCollar R)) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
    let p := wilsonSingleShellExteriorDensity β R (fun z => (x z).1)
    let q := wilsonSingleShellExteriorDensity β R (fun z => (x z).2)
    w Set.univ ≤ ENNReal.ofReal (∫ y,min (p y/(∫ z,p z ∂μ)) (q y/(∫ z,q z ∂μ)) ∂μ) := by
  classical
  intro ν ρ μ p q
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (ρ.prod (Measure.pi
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar)))
    infer_instance
  let P := ∫ y,p y ∂μ
  let Q := ∫ y,q y ∂μ
  let f := fun y => p y/P
  let g := fun y => q y/Q
  have pp : 0 < P := wilson_single_shell_integral_pos hβ R _ μ
  have qp : 0 < Q := wilson_single_shell_integral_pos hβ R _ μ
  have fb : Integrable f μ := (wilson_single_shell_density_bm hβ R _).int.div_const P
  have gb : Integrable g μ := (wilson_single_shell_density_bm hβ R _).int.div_const Q
  have f0 (y) : 0 ≤ f y := div_nonneg (wilson_single_shell_density_pos hβ R _ y).le pp.le
  have g0 (y) : 0 ≤ g y := div_nonneg (wilson_single_shell_density_pos hβ R _ y).le qp.le
  let read := readWilsonExteriorCollar R
  let fill := fillWilsonExteriorCollar R
  let E := {z | Q/P ≤ q (fill z)/p (fill z)}
  have readM : Measurable read := measurable_read_wilson_exterior_collar R
  have fillM : Measurable fill := measurable_fill_wilson_exterior_collar R
  have Em : MeasurableSet E := measurableSet_le measurable_const
    (((wilson_single_shell_density_bm hβ R _).1.comp fillM).div
      ((wilson_single_shell_density_bm hβ R _).1.comp fillM))
  have sign (y) : y ∈ read ⁻¹' E ↔ f y ≤ g y := by
    have eq := wilson_single_exterior_ratio_congr_collar hβ R noParent x (fill (read y)) y
      (read_fill_wilson_exterior_collar R (read y))
    change q (fill (read y))/p (fill (read y)) = q y/p y at eq
    change Q/P ≤ q (fill (read y))/p (fill (read y)) ↔ p y/P ≤ q y/Q
    rw [eq,div_le_div_iff₀ pp (wilson_single_shell_density_pos hβ R _ y),
      div_le_div_iff₀ pp qp,mul_comm Q]
  have h₁ := left E
  have h₂ := right Eᶜ
  rw [Measure.map_apply readM Em] at h₁
  rw [Measure.map_apply readM Em.compl] at h₂
  change w E ≤ (μ.withDensity (fun y => ENNReal.ofReal (f y))) (read ⁻¹' E) at h₁
  change w Eᶜ ≤ (μ.withDensity (fun y => ENNReal.ofReal (g y))) (read ⁻¹' Eᶜ) at h₂
  rw [withDensity_apply _ (readM Em),← ofReal_integral_eq_lintegral_ofReal fb.integrableOn
    (Eventually.of_forall f0)] at h₁
  rw [withDensity_apply _ (readM Em.compl),← ofReal_integral_eq_lintegral_ofReal gb.integrableOn
    (Eventually.of_forall g0)] at h₂
  have e (y) :
      min (f y) (g y) = (read ⁻¹' E).indicator f y + (read ⁻¹' Eᶜ).indicator g y := by
    by_cases hy : y ∈ read ⁻¹' E
    · simp [hy,Set.preimage_compl,min_eq_left ((sign y).mp hy)]
    · simp [hy,Set.preimage_compl,min_eq_right (le_of_not_ge (fun yes => hy ((sign y).mpr yes)))]
  change w Set.univ ≤ ENNReal.ofReal (∫ y,min (f y) (g y) ∂μ)
  rw [← measure_add_measure_compl Em]
  apply (add_le_add h₁ h₂).trans
  simp_rw [e]
  rw [integral_add (fb.indicator (readM Em)) (gb.indicator (readM Em.compl)),
    integral_indicator (readM Em),integral_indicator (readM Em.compl),
    ENNReal.ofReal_add (integral_nonneg f0) (integral_nonneg g0)]

set_option maxHeartbeats 800000 in
/-- A common draw of the two aligned exterior laws pays the existing
one-sheet overlap certificate when its final collar readouts agree. -/
theorem wilson_aligned_single_shell_overlap_of_collar_couplings {β γ : ℝ}
    (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (U : ShellInteriorField R → Thread SUtwo a n)
    (couplings : ∀ z : ShellInteriorField R,
      ∃ π : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R),
        π.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (z v).1) ∧
        π.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (z v).2) ∧
        (∀ᵐ yy ∂π, readWilsonExteriorCollar R yy.1 = readWilsonExteriorCollar R yy.2) ∧
        ENNReal.ofReal γ ≤ π Set.univ) :
    WilsonAlignedSingleShellOverlap β R U γ := by
  unfold WilsonAlignedSingleShellOverlap
  intro ν ρ μ x z p q
  obtain ⟨π, left, right, same, mass⟩ := couplings z
  have hm := measurable_read_wilson_exterior_collar R
  obtain ⟨w, wl, wr, wmass⟩ := collar_sweep_common_submeasure _ _ π left right _ _ hm hm same
  have paid := wilson_single_shell_overlap_ge_collar_submeasure hβ R noParent z w wl wr
  rw [wmass] at paid
  have p0 (y) : 0 ≤ p y := (wilson_single_shell_density_pos hβ R (fun v => (z v).1) y).le
  have q0 (y) : 0 ≤ q y := (wilson_single_shell_density_pos hβ R (fun v => (z v).2) y).le
  have h0 : 0 ≤ ∫ y, min (p y/(∫ w,p w ∂μ)) (q y/(∫ w,q w ∂μ)) ∂μ :=
    integral_nonneg (fun y => le_min (div_nonneg (p0 y) (integral_nonneg p0))
      (div_nonneg (q0 y) (integral_nonneg q0)))
  exact (ENNReal.ofReal_le_ofReal_iff h0).mp (mass.trans paid)

local instance (R : Finset (PinnedLink N a n)) :
    DecidableEq {v // ¬ wilsonShellInterior R v} := Classical.decEq _

private abbrev uniqueCoordinate {I : Type*} (i : I) : Unique {j : I // j = i} where
  default := ⟨i,rfl⟩
  uniq j := Subtype.ext j.property

/-- Separate a free link from the rest of the exterior without moving
the parent or touching the held interior. -/
def wilsonExteriorLinkSplit (R : Finset (PinnedLink N a n))
    (i : {v // ¬ wilsonShellInterior R v}) :
    WilsonShellExteriorLeaf R ≃ᵐ
      (((Tile a n → SUtwo.El) × ({j // j ≠ i} → SUtwo.El)) × SUtwo.El) := by
  letI := uniqueCoordinate i
  let E := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {v // ¬ wilsonShellInterior R v} =>
    SUtwo.El) (fun j => j = i)).trans (MeasurableEquiv.prodComm)
  exact ((MeasurableEquiv.refl _).prodCongr
    (E.trans ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piUnique _)))).trans
      MeasurableEquiv.prodAssoc.symm

theorem wilson_exterior_link_split_preserving
    (R : Finset (PinnedLink N a n)) (i : {v // ¬ wilsonShellInterior R v})
    (ρ : Measure (Tile a n → SUtwo.El)) [IsProbabilityMeasure ρ] :
    MeasurePreserving (wilsonExteriorLinkSplit R i)
      (ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar)))
      ((ρ.prod (Measure.pi (fun _ : {j // j ≠ i} => SUtwo.probHaar))).prod SUtwo.probHaar) := by
  let ν₁ := Measure.pi (fun _ : {j // j = i} => SUtwo.probHaar)
  let ν₂ := Measure.pi (fun _ : {j // j ≠ i} => SUtwo.probHaar)
  have h₁ : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {v // ¬ wilsonShellInterior R v} =>
        SUtwo.El) (fun j => j = i))
      (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
      (ν₁.prod ν₂) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar) (fun j => j = i) using 2
    dsimp [ν₁,ν₂]
    congr 3
    apply Subsingleton.elim
  let _ := uniqueCoordinate i
  have h₂ : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j // j = i} => SUtwo.El))
      ν₁ SUtwo.probHaar := measurePreserving_piUnique _
  have h := ((MeasurePreserving.id ρ).prod
    (((MeasurePreserving.id ν₂).prod h₂).comp ((Measure.measurePreserving_swap (μ := ν₁) (ν := ν₂)).comp h₁)))
  exact (measurePreserving_prodAssoc ρ ν₂ SUtwo.probHaar).symm
    MeasurableEquiv.prodAssoc |>.comp h


/-- Reinsert a free link, keeping every other exterior coordinate. -/
def wilsonExteriorEdit (R : Finset (PinnedLink N a n))
    (i : {v // ¬ wilsonShellInterior R v}) (z : WilsonShellExteriorLeaf R × SUtwo.El) :
    WilsonShellExteriorLeaf R :=
  let split := wilsonExteriorLinkSplit R i
  split.symm ((split z.1).1,z.2)

theorem measurable_wilson_exterior_edit (R : Finset (PinnedLink N a n))
    (i : {v // ¬ wilsonShellInterior R v}) :
    Measurable (wilsonExteriorEdit R i) :=
  let split := wilsonExteriorLinkSplit R i
  split.symm.measurable.comp ((split.measurable.comp measurable_fst).fst.prodMk measurable_snd)

@[simp] theorem wilson_exterior_edit_parent (R : Finset (PinnedLink N a n))
    (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) (u : SUtwo.El) :
    (wilsonExteriorEdit R i (y,u)).1 = y.1 := rfl

theorem wilson_exterior_edit_apply (R : Finset (PinnedLink N a n))
    (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) (u : SUtwo.El)
    (j : {v // ¬ wilsonShellInterior R v}) :
    (wilsonExteriorEdit R i (y,u)).2 j = if j = i then u else y.2 j := by
  change ((Equiv.piEquivPiSubtypeProd (fun k => k = i)
    (fun _ => SUtwo.El)).symm ((fun _ => u),fun k => y.2 k)) j = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  split <;> rfl

/-- The actual normalized exterior density relative to the vacuum parent
and free Haar links. -/
private def wilsonExteriorLawDensity (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R) : ℝ≥0∞ :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let p := wilsonSingleShellExteriorDensity β R x
  ENNReal.ofReal (p y/(∫ z,p z ∂μ))

private theorem measurable_wilson_exterior_law_density {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R) :
    Measurable (wilsonExteriorLawDensity β R x) :=
  ((wilson_single_shell_density_bm hβ R x).1.div_const _).ennreal_ofReal

/-- In each exterior fibre divide by its own partition integral. -/
def wilsonExteriorFibreDensity (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) (i : {v // ¬ wilsonShellInterior R v})
    (y : WilsonShellExteriorLeaf R) (u : SUtwo.El) : ℝ≥0∞ :=
  wilsonExteriorLawDensity β R x (wilsonExteriorEdit R i (y,u)) /
    (∫⁻ v, wilsonExteriorLawDensity β R x (wilsonExteriorEdit R i (y,v)) ∂SUtwo.probHaar)

theorem measurable_wilson_exterior_fibre_density {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) :
    Measurable (Function.uncurry (wilsonExteriorFibreDensity β R x i)) :=
  let m := (measurable_wilson_exterior_law_density hβ R x).comp
    (measurable_wilson_exterior_edit R i)
  m.div (m.lintegral_prod_right'.comp measurable_fst)

private theorem wilson_exterior_law_density_pos {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (y : WilsonShellExteriorLeaf R) : 0 < wilsonExteriorLawDensity β R x y := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  exact ENNReal.ofReal_pos.mpr (div_pos (wilson_single_shell_density_pos hβ R x y)
    (wilson_single_shell_integral_pos hβ R x μ))

private theorem wilson_exterior_fibre_normalizer_bounds {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) :
    let Z := ∫⁻ u, wilsonExteriorLawDensity β R x (wilsonExteriorEdit R i (y,u)) ∂SUtwo.probHaar
    0 < Z ∧ Z < ∞ := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let p := wilsonSingleShellExteriorDensity β R x
  let f := fun u => wilsonExteriorLawDensity β R x (wilsonExteriorEdit R i (y,u))
  have P : 0 < ∫ z,p z ∂μ := wilson_single_shell_integral_pos hβ R x μ
  have fp (u) : 0 < f u := ENNReal.ofReal_pos.mpr
    (div_pos (wilson_single_shell_density_pos hβ R x _) P)
  have fm : Measurable f := (measurable_wilson_exterior_law_density hβ R x).comp
    ((measurable_wilson_exterior_edit R i).comp (measurable_const.prodMk measurable_id))
  change 0 < (∫⁻ u,f u ∂SUtwo.probHaar) ∧ (∫⁻ u,f u ∂SUtwo.probHaar) < ∞
  constructor
  · rw [lintegral_pos_iff_support fm,
      show Function.support f = Set.univ from Set.eq_univ_of_forall (fun u => (fp u).ne')]
    simp
  · obtain ⟨C,hC⟩ := (wilson_single_shell_density_bm hβ R x).2
    calc
      _ ≤ ∫⁻ _ : SUtwo.El, ENNReal.ofReal (C/(∫ z,p z ∂μ)) ∂SUtwo.probHaar :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          ((le_abs_self _).trans (hC (wilsonExteriorEdit R i (y,u)))) P.le)
      _ < ∞ := by simp

theorem wilson_exterior_fibre_normalized {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) :
    (∫⁻ u, wilsonExteriorFibreDensity β R x i y u ∂SUtwo.probHaar) = 1 := by
  let f := fun u => wilsonExteriorLawDensity β R x (wilsonExteriorEdit R i (y,u))
  let Z := ∫⁻ u,f u ∂SUtwo.probHaar
  have fm : Measurable f := (measurable_wilson_exterior_law_density hβ R x).comp
    ((measurable_wilson_exterior_edit R i).comp (measurable_const.prodMk measurable_id))
  obtain ⟨hp,hf⟩ := wilson_exterior_fibre_normalizer_bounds hβ R x i y
  change (∫⁻ u,f u/Z ∂SUtwo.probHaar) = 1
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ fm]
  exact ENNReal.mul_inv_cancel hp.ne' hf.ne

theorem wilson_exterior_fibre_ne_top {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) (u : SUtwo.El) :
    wilsonExteriorFibreDensity β R x i y u ≠ ∞ := by
  unfold wilsonExteriorFibreDensity
  rw [div_eq_mul_inv]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (wilson_exterior_fibre_normalizer_bounds hβ R x i y).1.ne')

private theorem wilson_exterior_fibre_pos {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) (u : SUtwo.El) :
    0 < wilsonExteriorFibreDensity β R x i y u := by
  unfold wilsonExteriorFibreDensity
  rw [div_eq_mul_inv]
  exact ENNReal.mul_pos (wilson_exterior_law_density_pos hβ R x _).ne'
    (ENNReal.inv_ne_zero.mpr (wilson_exterior_fibre_normalizer_bounds hβ R x i y).2.ne)

def wilsonExteriorRefresh {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) :
    Kernel (WilsonShellExteriorLeaf R) (WilsonShellExteriorLeaf R) :=
  conditionalRefresh SUtwo.probHaar (wilsonExteriorFibreDensity β R x i)
    (measurable_wilson_exterior_fibre_density hβ R x i)
    (wilsonExteriorEdit R i) (measurable_wilson_exterior_edit R i)

set_option maxHeartbeats 900000 in
theorem wilson_exterior_refresh_stationary {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (i : {v // ¬ wilsonShellInterior R v}) :
    wilsonExteriorRefresh hβ R x i ∘ₘ wilsonSingleShellExteriorLaw β R x =
      wilsonSingleShellExteriorLaw β R x := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let η := ρ.prod (Measure.pi (fun _ : {j // j ≠ i} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure η := by unfold η; infer_instance
  let split := wilsonExteriorLinkSplit R i
  let f := wilsonExteriorLawDensity β R x
  let d := f ∘ split.symm
  have fm : Measurable f := measurable_wilson_exterior_law_density hβ R x
  have dm : Measurable d := fm.comp split.symm.measurable
  let p := wilsonSingleShellExteriorDensity β R x
  have P : 0 < ∫ y, p y ∂μ := wilson_single_shell_integral_pos hβ R x μ
  have fpos (y) : 0 < f y :=
    ENNReal.ofReal_pos.mpr (div_pos (wilson_single_shell_density_pos hβ R x y) P)
  have h0 (e) : (∫⁻ u, d (e,u) ∂SUtwo.probHaar) ≠ 0 := by
    apply ne_of_gt
    have m : Measurable (fun u => d (e,u)) := dm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_pos_iff_support m]
    have hs : Function.support (fun u => d (e,u)) = Set.univ :=
      Set.eq_univ_of_forall (fun u => (fpos (split.symm (e,u))).ne')
    simp [hs]
  have hfin (e) : (∫⁻ u, d (e,u) ∂SUtwo.probHaar) ≠ ∞ := by
    obtain ⟨C, hC⟩ := (wilson_single_shell_density_bm hβ R x).2
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ : SUtwo.El, ENNReal.ofReal (C/(∫ y,p y ∂μ)) ∂SUtwo.probHaar :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          ((le_abs_self _).trans (hC (split.symm (e,u)))) P.le)
      _ < ∞ := by simp
  have hsplit : MeasurePreserving split μ (η.prod SUtwo.probHaar) :=
    wilson_exterior_link_split_preserving R i ρ
  have map_eq : (((η.prod SUtwo.probHaar).withDensity d).map split.symm) =
      wilsonSingleShellExteriorLaw β R x :=
    map_tilted_product_to_original _ μ split (hsplit.symm split) f fm
  have stat := conditional_refresh_preserves_split_law SUtwo.probHaar η split d dm h0 hfin
  change wilsonExteriorRefresh hβ R x i ∘ₘ
      (((η.prod SUtwo.probHaar).withDensity d).map split.symm) =
        ((η.prod SUtwo.probHaar).withDensity d).map split.symm at stat
  rwa [map_eq] at stat


/-- Refresh the same exterior link in the two actual Wilson laws, using
the common part of their normalized conditional densities. -/
def wilsonExteriorCommonRefresh {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (i : {v // ¬ wilsonShellInterior R v}) :
    Kernel (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
      (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :=
  commonConditionalRefresh SUtwo.probHaar
    (wilsonExteriorFibreDensity β R (fun v => (x v).1) i)
    (wilsonExteriorFibreDensity β R (fun v => (x v).2) i)
    (measurable_wilson_exterior_fibre_density hβ R _ i)
    (measurable_wilson_exterior_fibre_density hβ R _ i)
    (wilsonExteriorEdit R i) (wilsonExteriorEdit R i)
    (measurable_wilson_exterior_edit R i) (measurable_wilson_exterior_edit R i)

/-- Parent members of the cut are matched by the seed. Free members are
matched in the order prescribed by the first k steps of the sweep. -/
def wilsonCollarMatches (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) : Prop :=
  (∀ e : Tile a n, (0,e) ∈ pinnedExteriorCollar R → z.1.1 e = z.2.1 e) ∧
    ∀ j : Fin k, z.1.2 (order j) = z.2.2 (order j)

private def bufferedCollarFreeMember (R : Finset (PinnedLink N a n))
    (past : ∀ e : Tile a n, (0,e) ∉ pinnedExteriorCollar R)
    (v : {v // v ∈ pinnedExteriorCollar R}) : {w // ¬ wilsonShellInterior R w} :=
  Fin.cases (motive := fun t => ∀ e, (t,e) ∈ pinnedExteriorCollar R →
      {w // ¬ wilsonShellInterior R w})
    (fun e h => (past e h).elim)
    (fun j e h => ⟨(j,e),collar_read_is_free R j e h⟩) v.1.1 v.1.2 v.2

/-- Enumerate the physical collar members exactly. The prefix of the
schedule visits each member once, with no parent or terminal edit. -/
theorem wilson_buffered_stencil_collar_order
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ)
    (past : r+1 < i.val) (future : i.val+(r+1) < N)
    (nonempty : (pinnedExteriorCollar (pinnedStencilShell i S r)).Nonempty) :
    let R := pinnedStencilShell i S r
    let M := (pinnedExteriorCollar R).card
    ∃ order : ℕ → {v // ¬ wilsonShellInterior R v},
      (∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
        ∃ k : Fin M, (order k).1 = (j,e)) ∧
      (∀ k, ((order k).1.1.succ,(order k).1.2) ∈ pinnedExteriorCollar R) ∧
      (∀ k, (order k).1.1.val+1 < N) ∧
      Function.Injective (fun k : Fin M => order k) := by
  intro R M
  classical
  let I := {v // v ∈ pinnedExteriorCollar R}
  let F := bufferedCollarFreeMember R (pinned_exterior_collar_stencil_no_parent i S r past)
  let enum : I ≃ Fin M := Finset.equivFinOfCardEq rfl
  obtain ⟨v0,h0⟩ := nonempty
  let pick (j : ℕ) : I := if h : j < M then enum.symm ⟨j,h⟩ else ⟨v0,h0⟩
  have pick_fin (j : Fin M) : pick j = enum.symm j := dif_pos j.isLt
  have readback (v : I) : ((F v).1.1.succ,(F v).1.2) = v.1 := by
    rcases v with ⟨⟨t,e⟩,h⟩
    induction t using Fin.cases with
    | zero => exact False.elim (pinned_exterior_collar_stencil_no_parent i S r past e h)
    | succ j => rfl
  refine ⟨F ∘ pick, ?_, ?_, ?_, ?_⟩
  · intro j e he
    let v : I := ⟨(j.succ,e),he⟩
    refine ⟨enum v, ?_⟩
    change (F (pick (enum v))).1 = (j,e)
    rw [pick_fin,enum.symm_apply_apply]
    rfl
  · intro k
    change ((F (pick k)).1.1.succ,(F (pick k)).1.2) ∈ pinnedExteriorCollar R
    rw [readback]
    exact (pick k).2
  · intro k
    apply pinned_exterior_collar_stencil_no_terminal i S r future (F (pick k)).1.1 (F (pick k)).1.2
    change ((F (pick k)).1.1.succ,(F (pick k)).1.2) ∈ pinnedExteriorCollar R
    rw [readback]
    exact (pick k).2
  · intro j k eq
    change F (pick j) = F (pick k) at eq
    have h := congrArg (fun w : {v // ¬ wilsonShellInterior R v} => (w.1.1.succ,w.1.2)) eq
    rw [readback,readback,pick_fin,pick_fin] at h
    exact enum.symm.injective (Subtype.ext h)

/-- When the cut has no parent members, the product of the two
actual exterior laws supplies an admissible seed of full mass. -/
theorem wilson_product_seed_for_buffered_collar {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (past : ∀ e : Tile a n, (0,e) ∉ pinnedExteriorCollar R) :
    let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
    let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
    let seed := L.prod Q
    seed Set.univ = 1 ∧ seed.map Prod.fst = L ∧ seed.map Prod.snd = Q ∧
      ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z := by
  intro L Q seed
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R (fun v => (x v).1)
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R (fun v => (x v).2)
  change (L.prod Q) Set.univ = 1 ∧ (L.prod Q).map Prod.fst = L ∧
    (L.prod Q).map Prod.snd = Q ∧ ∀ᵐ z ∂L.prod Q, wilsonCollarMatches R order 0 z
  exact ⟨measure_univ, (measurePreserving_fst (μ := L) (ν := Q)).map_eq,
    (measurePreserving_snd (μ := L) (ν := Q)).map_eq,
    Eventually.of_forall (fun z => ⟨fun e h => (past e h).elim,fun j => Fin.elim0 j⟩)⟩

private theorem measurable_wilson_collar_matches (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ) :
    MeasurableSet {z | wilsonCollarMatches R order k z} := by
  classical
  let X := WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R
  change MeasurableSet
    (({z : X | ∀ e, (0,e) ∈ pinnedExteriorCollar R → z.1.1 e = z.2.1 e}) ∩
      {z : X | ∀ j : Fin k, z.1.2 (order j) = z.2.2 (order j)})
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro e
    by_cases he : (0,e) ∈ pinnedExteriorCollar R
    · simp only [he, true_implies]
      exact measurableSet_eq_fun ((measurable_pi_apply e).comp measurable_fst.fst)
        ((measurable_pi_apply e).comp measurable_snd.fst)
    · simp [he]
  · rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_eq_fun ((measurable_pi_apply (order j)).comp measurable_fst.snd)
      ((measurable_pi_apply (order j)).comp measurable_snd.snd)

set_option maxHeartbeats 1200000 in
/-- After covering the free straddling links, the remaining mass is a
subcoupling of the original laws with identical collar readouts. -/
theorem wilson_exterior_collar_sweep {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (γ : ℕ → ℝ≥0∞)
    (pay : ∀ j z, wilsonCollarMatches R order j z →
      γ j ≤ ∫⁻ u, min (wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1 u)
        (wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.2 u) ∂SUtwo.probHaar)
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R))
    (left : seed.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1))
    (right : seed.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2))
    (matched : ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z) :
    let π := collarSweep (fun j => wilsonExteriorCommonRefresh hβ R x (order j)) seed M
    π.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1) ∧
    π.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2) ∧
    (∀ᵐ z ∂π, readWilsonExteriorCollar R z.1 = readWilsonExteriorCollar R z.2) ∧
    (∏ j ∈ Finset.range M, γ j)*seed Set.univ ≤ π Set.univ := by
  classical
  let K := fun j => wilsonExteriorCommonRefresh hβ R x (order j)
  let P := fun j => wilsonExteriorRefresh hβ R (fun v => (x v).1) (order j)
  let Q := fun j => wilsonExteriorRefresh hβ R (fun v => (x v).2) (order j)
  let E := fun k => {z | wilsonCollarMatches R order k z}
  have l (j : ℕ) (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      (K j z).map Prod.fst ≤ P j z.1 := common_conditional_refresh_left SUtwo.probHaar _ _ _ _ _ _ _ _ _
  have r (j : ℕ) (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      (K j z).map Prod.snd ≤ Q j z.2 := common_conditional_refresh_right SUtwo.probHaar _ _ _ _ _ _ _ _ _
  have localMass (j : ℕ) (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      z ∈ E j → γ j ≤ K j z Set.univ := by
    intro hz
    exact (pay j z hz).trans_eq (common_conditional_refresh_mass SUtwo.probHaar _ _ _ _ _ _ _ _ _).symm
  have keep (j : ℕ) (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      z ∈ E j → ∀ᵐ zz ∂K j z, zz ∈ E (j+1) := by
    intro hz
    refine common_conditional_refresh_keeps SUtwo.probHaar _ _ _ _ _ _ _ _ _
      (measurable_wilson_collar_matches R order _) ?_
    intro u
    change wilsonCollarMatches R order (j+1)
      (wilsonExteriorEdit R (order j) (z.1,u),wilsonExteriorEdit R (order j) (z.2,u))
    refine ⟨hz.1,?_⟩
    intro k
    simp only [wilson_exterior_edit_apply]
    by_cases same : order k = order j
    · simp [same]
    · have hk : (k : ℕ) < j :=
        lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => same (congrArg order h))
      simpa only [if_neg same] using hz.2 ⟨k,hk⟩
  obtain ⟨hl,hr,hm,hpay⟩ := collar_sweep_subcoupling _ _ K P Q E γ
    (measurable_wilson_collar_matches R order)
    (fun j => wilson_exterior_refresh_stationary hβ R _ (order j))
    (fun j => wilson_exterior_refresh_stationary hβ R _ (order j))
    l r keep localMass seed left right matched M
  refine ⟨hl,hr,hm.mono ?_,hpay⟩
  intro z hz
  funext v
  rcases v with ⟨⟨t,e⟩,he⟩
  induction t using Fin.cases with
  | zero => exact hz.1 e he
  | succ j =>
      obtain ⟨k,hk⟩ := cover j e he
      have hi : order k = ⟨(j,e),collar_read_is_free R j e he⟩ := Subtype.ext hk
      change z.1.2 ⟨(j,e),collar_read_is_free R j e he⟩ =
        z.2.2 ⟨(j,e),collar_read_is_free R j e he⟩
      simpa only [hi] using hz.2 k


private theorem join_single_shell_edit (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R)
    (j : Fin N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) (u : SUtwo.El) :
    joinSingleShell R x (wilsonExteriorEdit R ⟨(j,e),h⟩ (y,u)) =
      let w := joinSingleShell R x y
      (w.1, Function.update w.2 j (Function.update (w.2 j) e u)) := by
  classical
  apply Prod.ext
  · rfl
  funext k l
  let E := Equiv.piEquivPiSubtypeProd (wilsonShellInterior R)
    (fun _ : WilsonFreeHistoryLink N a n => SUtwo.El)
  change E.symm (x,(wilsonExteriorEdit R ⟨(j,e),h⟩ (y,u)).2) (k,l) =
    Function.update (joinSingleShell R x y).2 j
      (Function.update ((joinSingleShell R x y).2 j) e u) k l
  have orig : (joinSingleShell R x y).2 k l = E.symm (x,y.2) (k,l) := rfl
  dsimp only [E]
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  by_cases hk : k = j
  · subst k
    rw [Function.update_self]
    by_cases hl : l = e
    · subst l
      simp [h,wilson_exterior_edit_apply]
    · rw [Function.update_of_ne hl,orig]
      dsimp only [E]
      rw [Equiv.piEquivPiSubtypeProd_symm_apply]
      split
      · rfl
      · rw [wilson_exterior_edit_apply,if_neg]
        intro eq
        exact hl (congrArg (fun v : {v // ¬ wilsonShellInterior R v} => v.1.2) eq)
  · rw [Function.update_of_ne hk,orig]
    dsimp only [E]
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    split
    · rfl
    · rw [wilson_exterior_edit_apply,if_neg]
      intro eq
      exact hk (congrArg (fun v : {v // ¬ wilsonShellInterior R v} => v.1.1) eq)

set_option maxHeartbeats 1200000 in
/-- The normalization of the whole exterior cancels in the conditional
fibre. The remaining density is exactly the existing staple density in
the aligned exterior coordinate. -/
theorem wilson_exterior_fibre_density_eq_middle_link {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (y : WilsonShellExteriorLeaf R) (j : Fin N) (e : Tile a n)
    (h : ¬ wilsonShellInterior R (j,e)) (u : SUtwo.El) :
    let w := joinSingleShell R x y
    wilsonExteriorFibreDensity β R x ⟨(j,e),h⟩ y u =
      ENNReal.ofReal (middleLinkFrameDensity β w.1 w.2 j e 1 1 u) := by
  intro w
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let p := wilsonSingleShellExteriorDensity β R x
  let Z := ∫ z,p z ∂μ
  have Zpos : 0 < Z := wilson_single_shell_integral_pos hβ R x μ
  let d := middleLinkFrameWeight β w.1 w.2 j e 1 1
  let edit := fun v : SUtwo.El => wilsonExteriorEdit R ⟨(j,e),h⟩ (y,v)
  have eq (v) : p (edit v) = d v := by
    unfold p edit wilsonSingleShellExteriorDensity d middleLinkFrameWeight
    rw [join_single_shell_edit]
    simp [w]
  have em : Measurable edit := (measurable_wilson_exterior_edit R _).comp
    (measurable_const.prodMk measurable_id)
  have db : BM d := by
    have hb := Replica.bm_comp (wilson_single_shell_density_bm hβ R x) em
    change BM (fun v => p (edit v)) at hb
    simpa only [eq] using hb
  have dpos (v) : 0 < d v := eq v ▸ wilson_single_shell_density_pos hβ R x (edit v)
  have Ipos : 0 < ∫ v, d v ∂SUtwo.probHaar := by
    rw [integral_pos_iff_support_of_nonneg (fun v => (dpos v).le) db.int]
    have hs : Function.support d = Set.univ := Set.eq_univ_of_forall (fun v => (dpos v).ne')
    simp [hs]
  change ENNReal.ofReal (p (edit u)/Z) /
    (∫⁻ v, ENNReal.ofReal (p (edit v)/Z) ∂SUtwo.probHaar) =
      ENNReal.ofReal (d u/(∫ v,d v ∂SUtwo.probHaar))
  simp_rw [eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (db.int.div_const Z)
    (Eventually.of_forall fun v => div_nonneg (dpos v).le Zpos.le)]
  rw [integral_div, ← ENNReal.ofReal_div_of_pos (div_pos Ipos Zpos),
    div_div_div_cancel_right₀ Zpos.ne']



/-- At a fixed lattice and coupling the normalized exterior
densities have positive lower and finite upper bounds. These
bounds justify the entropy chain rule without imposing a thermal
smallness assumption on any draw. -/
theorem wilson_exterior_fibre_toReal_bounds {β : ℝ} (hβ : 0 ≤ β) :
    ∃ low high : ℝ, 0 < low ∧ 0 < high ∧
      ∀ (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
        (i : {v // ¬ wilsonShellInterior R v}) (y : WilsonShellExteriorLeaf R) (u : SUtwo.El),
        low ≤ (wilsonExteriorFibreDensity β R x i y u).toReal ∧
          (wilsonExteriorFibreDensity β R x i y u).toReal ≤ high := by
  let ν := trans n SUtwo a
  let h := top ν (heatR a β)
  let lam := Doeblin.lam ν (heatR a β)
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  let K := temporal_kernel_bounds (a := a) (n := n) hβ
  let δ := Real.exp (-β*slabRange a n)
  obtain ⟨m,m0,hm⟩ := G.low
  obtain ⟨M,hM⟩ := G.bm.2
  have top (X : Leaf SUtwo a n) : h X ≤ M :=
    (le_abs_self _).trans (hM X)
  have M0 : 0 < M := m0.trans_le ((hm 1).trans (top 1))
  have lam0 : 0 < lam := G.lam_pos
  have δ0 : 0 < δ := Real.exp_pos _
  let L := δ*m/(lam*M)
  let U := M/(lam*m)
  have L0 : 0 < L := by dsimp [L]; positivity
  have U0 : 0 < U := by dsimp [U]; positivity
  have ratio {a b c d : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (c0 : 0 < c) (cd : c ≤ d) :
      a/d ≤ b/c :=
    (div_le_div_of_nonneg_left a0 c0 cd).trans (div_le_div_of_nonneg_right ab c0.le)
  have row (X Y : Leaf SUtwo a n) : L ≤ temporalRow β X Y ∧ temporalRow β X Y ≤ U := by
    rw [temporal_row_ground_density]
    unfold rowDensity
    rw [G.eigen X]
    change L ≤ (Slice.weight a β X Y 1)*h Y/(lam*h X) ∧
      (Slice.weight a β X Y 1)*h Y/(lam*h X) ≤ U
    have hX0 : 0 < h X := m0.trans_le (hm X)
    have hY0 : 0 < h Y := m0.trans_le (hm Y)
    have num : δ*m ≤ (Slice.weight a β X Y 1)*h Y :=
      mul_le_mul (K.low X Y) (hm Y) m0.le (δ0.le.trans (K.low X Y))
    have num' : (Slice.weight a β X Y 1)*h Y ≤ M := by
      simpa only [one_mul] using mul_le_mul (K.high X Y) (top Y) hY0.le zero_le_one
    exact ⟨ratio (by positivity) num
      (mul_pos lam0 hX0) (mul_le_mul_of_nonneg_left (top X) lam0.le),
      ratio (mul_nonneg (δ0.le.trans (K.low X Y)) hY0.le) num'
        (mul_pos lam0 m0) (mul_le_mul_of_nonneg_left (hm X) lam0.le)⟩
  have history (P : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) :
      L^N ≤ wilsonHistoryDensity (temporalRow β) P q ∧
        wilsonHistoryDensity (temporalRow β) P q ≤ U^N := by
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) P q
    let F := fun j : Fin N => temporalRow β (X j.castSucc) (X j.succ)
    have lo := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin N => L) (g := F)
      (fun _ _ => L0.le) (fun j _ => (row _ _).1)
    have hi := Finset.prod_le_prod (s := Finset.univ) (f := F) (g := fun _ : Fin N => U)
      (fun j _ => L0.le.trans (row _ _).1) (fun j _ => (row _ _).2)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,F,X,wilsonHistoryDensity]
      using And.intro lo hi
  refine ⟨L^N/U^N,U^N/L^N,by positivity,by positivity,?_⟩
  intro R x i y u
  rcases i with ⟨⟨j,e⟩,held⟩
  let w := joinSingleShell R x y
  let F := middleLinkFrameWeight β w.1 w.2 j e 1 1
  have Fh (v : SUtwo.El) : L^N ≤ F v ∧ F v ≤ U^N := by
    unfold F middleLinkFrameWeight
    exact history _ _
  have Fi : Integrable F SUtwo.probHaar := (middle_link_frame_weight_bm hβ w.1 w.2 j e 1 1).int
  have lo : L^N ≤ ∫ v,F v ∂SUtwo.probHaar := by
    simpa using integral_mono (integrable_const (L^N)) Fi (fun v => (Fh v).1)
  have hi : (∫ v,F v ∂SUtwo.probHaar) ≤ U^N := by
    simpa using integral_mono Fi (integrable_const (U^N)) (fun v => (Fh v).2)
  rw [wilson_exterior_fibre_density_eq_middle_link hβ R]
  change _ ≤ (ENNReal.ofReal (F u / ∫ v,F v ∂SUtwo.probHaar)).toReal ∧
    (ENNReal.ofReal (F u / ∫ v,F v ∂SUtwo.probHaar)).toReal ≤ _
  have P : 0 < ∫ v,F v ∂SUtwo.probHaar := (pow_pos L0 N).trans_le lo
  rw [ENNReal.toReal_ofReal (div_nonneg ((pow_pos L0 N).le.trans (Fh u).1) P.le)]
  exact ⟨ratio (by positivity) (Fh u).1 P hi,
    ratio ((pow_pos L0 N).le.trans (Fh u).1) (Fh u).2 (pow_pos L0 N) lo⟩

/-- The payment of a native sweep step is the exact overlap of the
two framed middle-link densities. -/
theorem wilson_exterior_common_refresh_mass_eq_middle_link {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (j : Fin N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) :
    let w := joinSingleShell R (fun v => (x v).1) z.1
    let w' := joinSingleShell R (fun v => (x v).2) z.2
    wilsonExteriorCommonRefresh hβ R x ⟨(j,e),h⟩ z Set.univ =
      ENNReal.ofReal (∫ u, min (middleLinkFrameDensity β w.1 w.2 j e 1 1 u)
        (middleLinkFrameDensity β w'.1 w'.2 j e 1 1 u) ∂SUtwo.probHaar) := by
  intro w w'
  let p := middleLinkFrameDensity β w.1 w.2 j e 1 1
  let q := middleLinkFrameDensity β w'.1 w'.2 j e 1 1
  have pd := middle_link_frame_weight_pos hβ w.1 w.2 j e 1 1
  have qd := middle_link_frame_weight_pos hβ w'.1 w'.2 j e 1 1
  have p0 (u) : 0 ≤ p u := div_nonneg (pd u).le (integral_nonneg fun u => (pd u).le)
  have q0 (u) : 0 ≤ q u := div_nonneg (qd u).le (integral_nonneg fun u => (qd u).le)
  have pi : Integrable p SUtwo.probHaar :=
    (middle_link_frame_weight_bm hβ w.1 w.2 j e 1 1).int.div_const _
  have qi : Integrable q SUtwo.probHaar :=
    (middle_link_frame_weight_bm hβ w'.1 w'.2 j e 1 1).int.div_const _
  rw [show wilsonExteriorCommonRefresh hβ R x ⟨(j,e),h⟩ z Set.univ = _ from
    common_conditional_refresh_mass SUtwo.probHaar _ _ _ _ _ _ _ _ z]
  simp_rw [wilson_exterior_fibre_density_eq_middle_link hβ R, ← ENNReal.ofReal_min]
  exact (ofReal_integral_eq_lintegral_ofReal (pi.inf qi)
    (Eventually.of_forall fun u => le_min (p0 u) (q0 u))).symm


set_option maxHeartbeats 1000000 in
/-- The native sweep pays the squared score difference in the affinity of its
two actual conditional densities. -/
theorem wilson_exterior_fibre_affinity_from_scores
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) :
    let w := joinSingleShell R (fun v => (x v).1) z.1
    let w' := joinSingleShell R (fun v => (x v).2) z.2
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 j.castSucc
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) w'.1 w'.2 j.castSucc
    let W := wilsonMiddleWindow X (w.2 j) (w.2 (nextHistoryRow j room))
    let V := wilsonMiddleWindow X' (w'.2 j) (w'.2 (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l 1 1
    let t := middleLinkTransportedStaple β V l 1 1
    let price := ‖s-t‖^2/(1+‖s‖+‖t‖)
    ENNReal.ofReal (Real.exp (-(8*max 1 Radial.K)*price)) ≤
      ∫⁻ u, ENNReal.ofReal (Real.sqrt
        ((wilsonExteriorFibreDensity β R (fun v => (x v).1) ⟨(j,e),h⟩ z.1 u).toReal *
         (wilsonExteriorFibreDensity β R (fun v => (x v).2) ⟨(j,e),h⟩ z.2 u).toReal))
         ∂SUtwo.probHaar := by
  intro w w' X X' W V l s t price
  let p := middleLinkFrameDensity β w.1 w.2 j e 1 1
  let q := middleLinkFrameDensity β w'.1 w'.2 j e 1 1
  have pb := middle_link_frame_weight_bm hβ w.1 w.2 j e 1 1
  have qb := middle_link_frame_weight_bm hβ w'.1 w'.2 j e 1 1
  have pd := middle_link_frame_weight_pos hβ w.1 w.2 j e 1 1
  have qd := middle_link_frame_weight_pos hβ w'.1 w'.2 j e 1 1
  have p0 (u) : 0 ≤ p u := div_nonneg (pd u).le (integral_nonneg fun v => (pd v).le)
  have q0 (u) : 0 ≤ q u := div_nonneg (qd u).le (integral_nonneg fun v => (qd v).le)
  have pi : Integrable p SUtwo.probHaar := pb.int.div_const _
  have qi : Integrable q SUtwo.probHaar := qb.int.div_const _
  have pm : Measurable p := pb.1.div_const _
  have qm : Measurable q := qb.1.div_const _
  have ai : Integrable (fun u => Real.sqrt (p u*q u)) SUtwo.probHaar := by
    refine (pi.add qi).mono' (pm.mul qm).sqrt.aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro u
    change ‖Real.sqrt (p u*q u)‖ ≤ p u+q u
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨add_nonneg (p0 u) (q0 u),
      by nlinarith only [sq_nonneg (p u-q u),mul_nonneg (p0 u) (q0 u)]⟩
  simp_rw [wilson_exterior_fibre_density_eq_middle_link hβ R]
  change _ ≤ ∫⁻ u, ENNReal.ofReal (Real.sqrt
    ((ENNReal.ofReal (p u)).toReal*(ENNReal.ofReal (q u)).toReal)) ∂SUtwo.probHaar
  simp_rw [show ∀ u, (ENNReal.ofReal (p u)).toReal = p u from fun u => ENNReal.toReal_ofReal (p0 u),
    show ∀ u, (ENNReal.ofReal (q u)).toReal = q u from fun u => ENNReal.toReal_ofReal (q0 u)]
  rw [← ofReal_integral_eq_lintegral_ofReal ai
    (Eventually.of_forall fun u => Real.sqrt_nonneg (p u*q u))]
  exact ENNReal.ofReal_le_ofReal
    (wilson_middle_link_affinity_from_scores hn hβ w.1 w'.1 w.2 w'.2 j room e 1 1 1 1)


/-- The cut geometry pays the affinity cost through the actual three
incoming reads on each incident plaquette. This uses the same read
budget as propagation of the Wilson anchor. -/
theorem wilson_exterior_fibre_affinity_from_staple_reads
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) :
    let w := joinSingleShell R (fun v => (x v).1) z.1
    let w' := joinSingleShell R (fun v => (x v).2) z.2
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 j.castSucc
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) w'.1 w'.2 j.castSucc
    let W := wilsonMiddleWindow X (w.2 j) (w.2 (nextHistoryRow j room))
    let V := wilsonMiddleWindow X' (w'.2 j) (w'.2 (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l 1 1
    let t := middleLinkTransportedStaple β V l 1 1
    let price := 9*stapleReadBudget β W V l/(1+‖s‖+‖t‖)
    ENNReal.ofReal (Real.exp (-(8*max 1 Radial.K)*price)) ≤
      ∫⁻ u, ENNReal.ofReal (Real.sqrt
        ((wilsonExteriorFibreDensity β R (fun v => (x v).1) ⟨(j,e),h⟩ z.1 u).toReal *
         (wilsonExteriorFibreDensity β R (fun v => (x v).2) ⟨(j,e),h⟩ z.2 u).toReal))
         ∂SUtwo.probHaar := by
  intro w w' X X' W V l s t price
  have eq : ‖s-t‖ = β*‖Orient.sq V l-Orient.sq W l‖ := by
    dsimp [s,t,middleLinkTransportedStaple]
    rw [Orient.lift_one]
    simp only [one_mul, star_one, mul_one]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ,← star_sub,
      norm_star,norm_sub_rev]
  have cost : ‖s-t‖^2/(1+‖s‖+‖t‖) ≤ price := by
    rw [eq,mul_pow]
    exact div_le_div_of_nonneg_right (staple_read_budget_controls_score β W V l)
      (by positivity)
  have negL : -(8*max 1 Radial.K) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left cost negL))).trans
    (wilson_exterior_fibre_affinity_from_scores hn hβ R x z j room e h)


/-- The conditional first-law entropy is paid by the same indexed
staple reads as the affinity estimate, in the original exterior
refresh law. -/
theorem wilson_exterior_fibre_entropy_le_staple_reads
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) :
    let w := joinSingleShell R (fun v => (x v).1) z.1
    let w' := joinSingleShell R (fun v => (x v).2) z.2
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 j.castSucc
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) w'.1 w'.2 j.castSucc
    let W := wilsonMiddleWindow X (w.2 j) (w.2 (nextHistoryRow j room))
    let V := wilsonMiddleWindow X' (w'.2 j) (w'.2 (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l 1 1
    let t := middleLinkTransportedStaple β V l 1 1
    let p := wilsonExteriorFibreDensity β R (fun v => (x v).1) ⟨(j,e),h⟩ z.1
    let q := wilsonExteriorFibreDensity β R (fun v => (x v).2) ⟨(j,e),h⟩ z.2
    (∫ u, (p u).toReal*Real.log ((p u).toReal/(q u).toReal) ∂SUtwo.probHaar) ≤
      (96*max 1 Radial.K)*(9*stapleReadBudget β W V l/(1+‖s‖+‖t‖)) := by
  intro w w' X X' W V l s t p q
  let f := middleLinkFrameDensity β w.1 w.2 j e 1 1
  let g := middleLinkFrameDensity β w'.1 w'.2 j e 1 1
  have f0 (u) : 0 ≤ f u :=
    div_nonneg (middle_link_frame_weight_pos hβ w.1 w.2 j e 1 1 u).le
      (integral_nonneg fun v => (middle_link_frame_weight_pos hβ w.1 w.2 j e 1 1 v).le)
  have g0 (u) : 0 ≤ g u :=
    div_nonneg (middle_link_frame_weight_pos hβ w'.1 w'.2 j e 1 1 u).le
      (integral_nonneg fun v => (middle_link_frame_weight_pos hβ w'.1 w'.2 j e 1 1 v).le)
  have pl (u) : (p u).toReal = f u := by
    unfold p
    rw [wilson_exterior_fibre_density_eq_middle_link hβ R]
    exact ENNReal.toReal_ofReal (f0 u)
  have ql (u) : (q u).toReal = g u := by
    unfold q
    rw [wilson_exterior_fibre_density_eq_middle_link hβ R]
    exact ENNReal.toReal_ofReal (g0 u)
  simp_rw [pl,ql]
  refine (wilson_middle_link_relative_entropy_from_scores hn hβ w.1 w'.1 w.2 w'.2 j room e 1 1 1 1).trans ?_
  have eq : ‖s-t‖ = β*‖Orient.sq V l-Orient.sq W l‖ := by
    dsimp [s,t,middleLinkTransportedStaple]
    rw [Orient.lift_one]
    simp only [one_mul,star_one,mul_one]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ,← star_sub,
      norm_star,norm_sub_rev]
  change (96*max 1 Radial.K)*(‖s-t‖^2/(1+‖s‖+‖t‖)) ≤ _
  rw [eq,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (staple_read_budget_controls_score β W V l) (by positivity))
    (by positivity)

section NativeDraw

attribute [local irreducible] wilsonExteriorFibreDensity wilsonSingleShellExteriorLaw

/-- Both replicas use the same Haar draw for every free collar member. -/
def wilsonCollarDrawEdit (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (k : ℕ) (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) :
    WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R :=
  (wilsonExteriorEdit R (order k) (z.1.1,z.2), wilsonExteriorEdit R (order k) (z.1.2,z.2))

private theorem measurable_wilson_collar_draw_edit (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ) :
    Measurable (wilsonCollarDrawEdit R order k) :=
  let m := measurable_wilson_exterior_edit R (order k)
  (m.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (m.comp (measurable_fst.snd.prodMk measurable_snd))

/-- No new free link disagreement can be created along the shared
history. The first draw at a link removes its original disagreement,
and reads of all other links still see their original values. -/
theorem wilson_collar_draw_member_from_seed (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ)
    (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El k)
    (i : {v // ¬ wilsonShellInterior R v}) :
    let z := collarDrawState (wilsonCollarDrawEdit R order) k h
    let seed := collarDrawInitial k h
    if ∃ j : Fin k, order j = i then z.1.2 i = z.2.2 i
    else z.1.2 i = seed.1.2 i ∧ z.2.2 i = seed.2.2 i := by
  classical
  induction k with
  | zero => simp [collarDrawState,collarDrawInitial]
  | succ k ih =>
      let z := collarDrawState (wilsonCollarDrawEdit R order) k h.1
      let seed := collarDrawInitial k h.1
      have step (y : WilsonShellExteriorLeaf R) :
          (wilsonExteriorEdit R (order k) (y,h.2)).2 i =
            if i = order k then h.2 else y.2 i :=
        wilson_exterior_edit_apply R (order k) y h.2 i
      by_cases hk : i = order k
      · have hit : ∃ j : Fin (k+1), order j = i := ⟨Fin.last k,hk.symm⟩
        dsimp only [collarDrawState,collarDrawInitial,wilsonCollarDrawEdit]
        rw [if_pos hit,step,step,if_pos hk,if_pos hk]
      · have hits : (∃ j : Fin (k+1), order j = i) ↔ ∃ j : Fin k, order j = i := by
          constructor
          · rintro ⟨j,hj⟩
            by_cases hj' : j = Fin.last k
            · rw [hj',Fin.val_last] at hj
              exact False.elim (hk hj.symm)
            · exact ⟨⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
                (fun eq => hj' (Fin.ext eq))⟩,hj⟩
          · rintro ⟨j,hj⟩
            exact ⟨j.castSucc,hj⟩
        have old := ih h.1
        change (if (∃ j : Fin (k+1), order j = i) then
          (wilsonExteriorEdit R (order k) (z.1,h.2)).2 i =
            (wilsonExteriorEdit R (order k) (z.2,h.2)).2 i
          else (wilsonExteriorEdit R (order k) (z.1,h.2)).2 i = seed.1.2 i ∧
            (wilsonExteriorEdit R (order k) (z.2,h.2)).2 i = seed.2.2 i)
        simpa only [hits,step,if_neg hk] using old

private theorem wilson_collar_draw_parent_from_seed (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ)
    (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El k) :
    let z := collarDrawState (wilsonCollarDrawEdit R order) k h
    let w := collarDrawInitial k h
    z.1.1 = w.1.1 ∧ z.2.1 = w.2.1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ih h.1

/-- Read a time-labelled occurrence in the original split of the
physical history. Its squared discrepancy is the Frobenius link
cost used by the plaquette read budget. -/
def wilsonShellMemberDiscrepancy (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) (v : PinnedLink N a n) : ℝ :=
  let w := joinStationaryShell R (x,zipShellExterior R z)
  let p := pinnedHistoryLink w.1 w.2 v
  ‖SUtwo.mat p.1-SUtwo.mat p.2‖^2

/-- Every physical read of the updated shell pair is paid by the
same occurrence of the source pair. Held reads stay fixed and each
common refresh removes the charge at its own free read. -/
theorem wilson_collar_member_discrepancy_le_initial
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ)
    (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El k)
    (v : PinnedLink N a n) :
    wilsonShellMemberDiscrepancy R x (collarDrawState (wilsonCollarDrawEdit R order) k h) v ≤
      wilsonShellMemberDiscrepancy R x (collarDrawInitial k h) v := by
  classical
  let z := collarDrawState (wilsonCollarDrawEdit R order) k h
  let w := collarDrawInitial k h
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero =>
      obtain ⟨h₁,h₂⟩ := wilson_collar_draw_parent_from_seed R order k h
      change ‖SUtwo.mat (z.1.1 e)-SUtwo.mat (z.2.1 e)‖^2 ≤
        ‖SUtwo.mat (w.1.1 e)-SUtwo.mat (w.2.1 e)‖^2
      change z.1.1 = w.1.1 at h₁
      change z.2.1 = w.2.1 at h₂
      rw [h₁,h₂]
  | succ j =>
      let E := Equiv.piEquivPiSubtypeProd (wilsonShellInterior R)
        (fun _ : WilsonFreeHistoryLink N a n => WilsonPairedLink)
      let cost := fun p : WilsonPairedLink => ‖SUtwo.mat p.1-SUtwo.mat p.2‖^2
      change cost (E.symm (x,(zipShellExterior R z).2) (j,e)) ≤
        cost (E.symm (x,(zipShellExterior R w).2) (j,e))
      by_cases held : wilsonShellInterior R (j,e)
      · simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos held,le_refl]
      · let i : {v // ¬ wilsonShellInterior R v} := ⟨(j,e),held⟩
        simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg held]
        change ‖SUtwo.mat (z.1.2 i)-SUtwo.mat (z.2.2 i)‖^2 ≤
          ‖SUtwo.mat (w.1.2 i)-SUtwo.mat (w.2.2 i)‖^2
        have read := wilson_collar_draw_member_from_seed R order k h i
        change (if ∃ j : Fin k, order j = i then z.1.2 i = z.2.2 i
          else z.1.2 i = w.1.2 i ∧ z.2.2 i = w.2.2 i) at read
        split at read
        · rw [read,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
        · rw [read.1,read.2]

/-- This is the exact affinity of the two conditional Haar densities
at the current exterior state. -/
def wilsonExteriorFibreAffinity (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (i : {v // ¬ wilsonShellInterior R v})
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) : ℝ≥0∞ :=
  ∫⁻ u, drawAffinity (wilsonExteriorFibreDensity β R (fun v => (x v).1) i z.1 u)
    (wilsonExteriorFibreDensity β R (fun v => (x v).2) i z.2 u) ∂SUtwo.probHaar

private theorem measurable_wilson_exterior_fibre_affinity {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (i : {v // ¬ wilsonShellInterior R v}) :
    Measurable (wilsonExteriorFibreAffinity β R x i) :=
  (measurable_draw_affinity
    ((measurable_wilson_exterior_fibre_density hβ R _ i).comp
      (measurable_fst.fst.prodMk measurable_snd))
    ((measurable_wilson_exterior_fibre_density hβ R _ i).comp
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'

private theorem wilson_exterior_fibre_affinity_bounds {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (i : {v // ¬ wilsonShellInterior R v})
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
    0 < wilsonExteriorFibreAffinity β R x i z ∧ wilsonExteriorFibreAffinity β R x i z < ∞ := by
  let p := wilsonExteriorFibreDensity β R (fun v => (x v).1) i z.1
  let q := wilsonExteriorFibreDensity β R (fun v => (x v).2) i z.2
  have mm (y : WilsonShellExteriorLeaf R) : Measurable (fun u : SUtwo.El => (y,u)) :=
    measurable_const.prodMk measurable_id
  have pm : Measurable p := (measurable_wilson_exterior_fibre_density hβ R
    (fun v => (x v).1) i).comp (mm z.1)
  have qm : Measurable q := (measurable_wilson_exterior_fibre_density hβ R
    (fun v => (x v).2) i).comp (mm z.2)
  change 0 < (∫⁻ u, drawAffinity (p u) (q u) ∂SUtwo.probHaar) ∧
    (∫⁻ u, drawAffinity (p u) (q u) ∂SUtwo.probHaar) < ∞
  refine draw_affinity_integral_pos_finite SUtwo.probHaar p q pm qm ?_ ?_ ?_ ?_ ?_ ?_
  · exact wilson_exterior_fibre_ne_top hβ R (fun v => (x v).1) i z.1
  · exact wilson_exterior_fibre_ne_top hβ R (fun v => (x v).2) i z.2
  · exact wilson_exterior_fibre_pos hβ R (fun v => (x v).1) i z.1
  · exact wilson_exterior_fibre_pos hβ R (fun v => (x v).2) i z.2
  · exact wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) i z.1
  · exact wilson_exterior_fibre_normalized hβ R (fun v => (x v).2) i z.2

def wilsonExteriorFibreLoss (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (i : {v // ¬ wilsonShellInterior R v})
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) : ℝ :=
  -Real.log (wilsonExteriorFibreAffinity β R x i z).toReal

theorem wilson_exterior_fibre_affinity_eq_exp_loss {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (i : {v // ¬ wilsonShellInterior R v}) (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
    ENNReal.ofReal (Real.exp (-wilsonExteriorFibreLoss β R x i z)) =
      wilsonExteriorFibreAffinity β R x i z := by
  obtain ⟨pos,fin⟩ := wilson_exterior_fibre_affinity_bounds hβ R x i z
  rw [wilsonExteriorFibreLoss,neg_neg,Real.exp_log (ENNReal.toReal_pos pos.ne' fin.ne),
    ENNReal.ofReal_toReal fin.ne]


private theorem wilson_collar_draw_edit_keeps (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (j : ℕ)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (hz : wilsonCollarMatches R order j z) (u : SUtwo.El) :
    wilsonCollarMatches R order (j+1) (wilsonCollarDrawEdit R order j (z,u)) := by
  classical
  refine ⟨hz.1,?_⟩
  intro k
  change (wilsonExteriorEdit R (order j) (z.1,u)).2 (order k) =
    (wilsonExteriorEdit R (order j) (z.2,u)).2 (order k)
  simp only [wilson_exterior_edit_apply]
  by_cases he : order k = order j
  · simp [he]
  · have hk : (k : ℕ) < j :=
      lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => he (congrArg order h))
    simpa only [if_neg he] using hz.2 ⟨k,hk⟩

private theorem wilson_collar_matches_readout (R : Finset (PinnedLink N a n))
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (hz : wilsonCollarMatches R order M z) :
    readWilsonExteriorCollar R z.1 = readWilsonExteriorCollar R z.2 := by
  funext v
  rcases v with ⟨⟨t,e⟩,he⟩
  induction t using Fin.cases with
  | zero => exact hz.1 e he
  | succ j =>
      obtain ⟨k,hk⟩ := cover j e he
      have hi : order k = ⟨(j,e),collar_read_is_free R j e he⟩ := Subtype.ext hk
      change z.1.2 ⟨(j,e),collar_read_is_free R j e he⟩ =
        z.2.2 ⟨(j,e),collar_read_is_free R j e he⟩
      simpa only [hi] using hz.2 k

/-- The shared draw history sampled using the first sheet's actual
conditional densities. The initial pair uses the normalized
exteriors of the actual held pair. -/
def wilsonCollarFirstDrawLaw (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ) :
    Measure (CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El k) :=
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  (collarDrawReference (L.prod Q) SUtwo.probHaar k).withDensity
    (collarDrawDensity (wilsonCollarDrawEdit R order)
      (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2) k)
/-- Log likelihood ratio for the two exterior laws on the same
sequence of actual shared draws. -/
def wilsonCollarDrawLogRatio (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (M : ℕ) (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El M) : ℝ :=
  let edit := wilsonCollarDrawEdit R order
  let p := fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2
  let q := fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.1.2 z.2
  Real.log ((collarDrawDensity edit p M h).toReal / (collarDrawDensity edit q M h).toReal)


set_option maxHeartbeats 850000 in
/-- In the first-law draw history every prefix retains the original
normalized first exterior. This identifies the law in the
one-sided affinity estimate with the physical conditional exterior. -/
theorem wilson_collar_first_draw_marginal {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ) :
    (wilsonCollarFirstDrawLaw β R x order k).map
      (Prod.fst ∘ collarDrawState (wilsonCollarDrawEdit R order) k) =
      wilsonSingleShellExteriorLaw β R (fun v => (x v).1) := by
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R (fun v => (x v).1)
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R (fun v => (x v).2)
  let seed := L.prod Q
  let _ : IsProbabilityMeasure seed := by unfold seed; infer_instance
  let edit := wilsonCollarDrawEdit R order
  have em := measurable_wilson_collar_draw_edit R order
  let u := fun j => wilsonExteriorEdit R (order j)
  have um (j) : Measurable (u j) := measurable_wilson_exterior_edit R (order j)
  let p := fun j => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j)
  have pm (j) : Measurable (Function.uncurry (p j)) :=
    measurable_wilson_exterior_fibre_density hβ R (fun v => (x v).1) (order j)
  let g := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    p j z.1.1 z.2
  have gm (j) : Measurable (g j) := (pm j).comp (measurable_fst.fst.prodMk measurable_snd)
  let μ := collarDrawReference seed SUtwo.probHaar k
  let d := collarDrawDensity edit g k
  let read := Prod.fst ∘ collarDrawState edit k
  have rm : Measurable read := measurable_fst.comp (measurable_collar_draw_state edit em k)
  have start : seed.map Prod.fst = L := (measurePreserving_fst (μ := L) (ν := Q)).map_eq
  have le : (μ.withDensity d).map read ≤ L :=
    collar_draw_marginal seed SUtwo.probHaar edit em Prod.fst measurable_fst u um
      (fun _ _ _ => rfl) p pm L start.le
      (fun j => wilson_exterior_refresh_stationary hβ R (fun v => (x v).1) (order j)) k
  have total : (∫⁻ h,d h ∂μ) = seed Set.univ :=
    collar_draw_density_mass seed SUtwo.probHaar edit em g gm
      (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j) z.1) k
  have mass : ((μ.withDensity d).map read) Set.univ = 1 := by
    rw [Measure.map_apply rm MeasurableSet.univ,Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,total,measure_univ]
  let _ : IsProbabilityMeasure ((μ.withDensity d).map read) := ⟨mass⟩
  change (μ.withDensity d).map read = L
  exact Measure.eq_of_le_of_measure_univ_eq le (mass.trans measure_univ.symm)

/-- Sampling the shared draws using the first sheet's law preserves
the joint initial pair exactly, including the second sheet. -/
theorem wilson_collar_first_draw_seed_marginal {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ) :
    (wilsonCollarFirstDrawLaw β R x order k).map (collarDrawInitial k) =
      (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).prod
        (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)) := by
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R (fun v => (x v).1)
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R (fun v => (x v).2)
  let seed := L.prod Q
  let _ : IsProbabilityMeasure seed := by unfold seed; infer_instance
  let edit := wilsonCollarDrawEdit R order
  let p := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2
  have pm (j) : Measurable (p j) :=
    (measurable_wilson_exterior_fibre_density hβ R (fun v => (x v).1) (order j)).comp
      (measurable_fst.fst.prodMk measurable_snd)
  exact collar_draw_initial_marginal seed SUtwo.probHaar edit
    (measurable_wilson_collar_draw_edit R order) p pm
    (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j) z.1) k

/-- The normalized geometric-mean law of shared collar draws. -/
def wilsonCollarAffinityProposal (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)) (M : ℕ) :
    Measure (CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El M) :=
  collarDrawAffinityProposal seed SUtwo.probHaar (wilsonCollarDrawEdit R order)
    (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2)
    (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.1.2 z.2)
    (fun j => wilsonExteriorFibreLoss β R x (order j)) M

set_option maxHeartbeats 1000000 in
private theorem wilson_collar_common_mass_of_draw_budget {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)) [IsFiniteMeasure seed]
    (left : seed.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1))
    (right : seed.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2))
    (matched : ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z)
    (C : ℝ)
    (budget :
      (∀ᵐ h ∂collarDrawReference seed SUtwo.probHaar M,
        collarDrawCost (wilsonCollarDrawEdit R order)
          (fun j => wilsonExteriorFibreLoss β R x (order j)) M h ≤ C) ∨
      (Integrable (collarDrawCost (wilsonCollarDrawEdit R order)
          (fun j => wilsonExteriorFibreLoss β R x (order j)) M)
        (wilsonCollarAffinityProposal β R x order seed M) ∧
        (∫ h, collarDrawCost (wilsonCollarDrawEdit R order)
          (fun j => wilsonExteriorFibreLoss β R x (order j)) M h
          ∂wilsonCollarAffinityProposal β R x order seed M) ≤ C*(seed Set.univ).toReal) ∨
      (Integrable (wilsonCollarDrawLogRatio β R x order M)
        ((collarDrawReference seed SUtwo.probHaar M).withDensity
          (collarDrawDensity (wilsonCollarDrawEdit R order)
            (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2) M)) ∧
      (∫ h, wilsonCollarDrawLogRatio β R x order M h
        ∂(collarDrawReference seed SUtwo.probHaar M).withDensity
          (collarDrawDensity (wilsonCollarDrawEdit R order)
            (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2) M))
        ≤ (2*C)*(seed Set.univ).toReal)) :
    ∃ w : Measure (WilsonExteriorCollar R),
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).map (readWilsonExteriorCollar R) ∧
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)).map (readWilsonExteriorCollar R) ∧
      ENNReal.ofReal ((Real.exp (-C))^2/2)*seed Set.univ ≤ w Set.univ := by
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  let edit := wilsonCollarDrawEdit R order
  have em := measurable_wilson_collar_draw_edit R order
  let e := fun j => wilsonExteriorEdit R (order j)
  have em' (j) : Measurable (e j) := measurable_wilson_exterior_edit R (order j)
  let p := fun j => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j)
  let q := fun j => wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j)
  have pm (j) : Measurable (Function.uncurry (p j)) :=
    measurable_wilson_exterior_fibre_density hβ R (fun v => (x v).1) (order j)
  have qm (j) : Measurable (Function.uncurry (q j)) :=
    measurable_wilson_exterior_fibre_density hβ R (fun v => (x v).2) (order j)
  have stat₁ (j) : conditionalRefresh SUtwo.probHaar (p j) (pm j) (e j) (em' j) ∘ₘ L = L :=
    wilson_exterior_refresh_stationary hβ R (fun v => (x v).1) (order j)
  have stat₂ (j) : conditionalRefresh SUtwo.probHaar (q j) (qm j) (e j) (em' j) ∘ₘ Q = Q :=
    wilson_exterior_refresh_stationary hβ R (fun v => (x v).2) (order j)
  let p' := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    p j z.1.1 z.2
  let q' := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    q j z.1.2 z.2
  have p'm (j) : Measurable (p' j) := (pm j).comp (measurable_fst.fst.prodMk measurable_snd)
  have q'm (j) : Measurable (q' j) := (qm j).comp (measurable_fst.snd.prodMk measurable_snd)
  let cost := fun j => wilsonExteriorFibreLoss β R x (order j)
  have cm (j) : Measurable (cost j) :=
    (Real.measurable_log.comp
      (measurable_wilson_exterior_fibre_affinity hβ R x (order j)).ennreal_toReal).neg
  have pay : ENNReal.ofReal (Real.exp (-C))*seed Set.univ ≤
      ∫⁻ h, drawAffinity (collarDrawDensity edit p' M h) (collarDrawDensity edit q' M h)
        ∂collarDrawReference seed SUtwo.probHaar M := by
    have norm (j) (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
        (∫⁻ u, drawAffinity (p' j (z,u)) (q' j (z,u)) ∂SUtwo.probHaar) =
          ENNReal.ofReal (Real.exp (-cost j z)) :=
      (wilson_exterior_fibre_affinity_eq_exp_loss hβ R x (order j) z).symm
    rcases budget with point | ⟨ci,mean⟩ | ⟨ci,mean⟩
    · have h := collar_draw_affinity_of_cost seed SUtwo.probHaar edit em p' q' p'm q'm cost cm
        (L := 1) (by norm_num) (fun j z => by rw [one_mul,norm]) M point
      simpa only [one_mul] using h
    · exact collar_draw_affinity_of_proposal_mean seed SUtwo.probHaar edit em p' q' p'm q'm
        (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j) z.1)
        (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).2) (order j) z.2)
        cost cm norm M C ci mean
    · let μ := collarDrawReference seed SUtwo.probHaar M
      let a := collarDrawDensity edit p' M
      let b := collarDrawDensity edit q' M
      have positive (d : ℕ → (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El → ℝ≥0∞)
          (pos : ∀ k z, 0 < d k z) (k : ℕ) (z) : 0 < collarDrawDensity edit d k z := by
        induction k with
        | zero => exact zero_lt_one
        | succ k ih => exact ENNReal.mul_pos (ih z.1).ne' (pos _ _).ne'
      have pf (j) (z) : p' j z ≠ ∞ :=
        wilson_exterior_fibre_ne_top hβ R _ _ _ _
      have qf (j) (z) : q' j z ≠ ∞ :=
        wilson_exterior_fibre_ne_top hβ R _ _ _ _
      have pn (j) (z) : (∫⁻ v,p' j (z,v) ∂SUtwo.probHaar) = 1 :=
        wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j) z.1
      have qn (j) (z) : (∫⁻ v,q' j (z,v) ∂SUtwo.probHaar) = 1 :=
        wilson_exterior_fibre_normalized hβ R (fun v => (x v).2) (order j) z.2
      have out := collar_affinity_of_first_law_mean μ a b
        (measurable_collar_draw_density edit em p' p'm M)
        (measurable_collar_draw_density edit em q' q'm M)
        (positive p' (fun j z => wilson_exterior_fibre_pos hβ R _ _ _ _) M)
        (positive q' (fun j z => wilson_exterior_fibre_pos hβ R _ _ _ _) M)
        (collar_draw_density_ne_top edit p' pf M) (collar_draw_density_ne_top edit q' qf M)
        (seed Set.univ) (measure_ne_top _ _)
        (collar_draw_density_mass seed SUtwo.probHaar edit em p' p'm pn M)
        (collar_draw_density_mass seed SUtwo.probHaar edit em q' q'm qn M) (2*C) ci mean
      simpa only [show -(2*C)/2 = -C by ring] using out
  have same : ∀ᵐ h ∂collarDrawReference seed SUtwo.probHaar M,
      readWilsonExteriorCollar R (collarDrawState edit M h).1 =
        readWilsonExteriorCollar R (collarDrawState edit M h).2 :=
    (collar_draw_support seed SUtwo.probHaar edit em _ (measurable_wilson_collar_matches R order)
      (wilson_collar_draw_edit_keeps R order) matched M).mono
      (fun h hh => wilson_collar_matches_readout R order M cover (collarDrawState edit M h) hh)
  let f := readWilsonExteriorCollar R
  have fm : Measurable f := measurable_read_wilson_exterior_collar R
  exact collar_draw_common_readout seed SUtwo.probHaar edit em e e em' em'
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) p q pm qm
    (fun j => wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j))
    (fun j => wilson_exterior_fibre_normalized hβ R (fun v => (x v).2) (order j))
    (fun j => wilson_exterior_fibre_ne_top hβ R (fun v => (x v).1) (order j))
    (fun j => wilson_exterior_fibre_ne_top hβ R (fun v => (x v).2) (order j))
    L Q left right stat₁ stat₂ f f fm fm M same (Real.exp_pos _) pay


/-- A pathwise loss budget gives common mass of the two actual Wilson collar laws. -/
theorem wilson_collar_common_mass_of_draw_loss {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)) [IsFiniteMeasure seed]
    (left : seed.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1))
    (right : seed.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2))
    (matched : ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z)
    (C : ℝ)
    (budget : ∀ᵐ h ∂collarDrawReference seed SUtwo.probHaar M,
      collarDrawCost (wilsonCollarDrawEdit R order)
        (fun j => wilsonExteriorFibreLoss β R x (order j)) M h ≤ C) :
    ∃ w : Measure (WilsonExteriorCollar R),
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).map (readWilsonExteriorCollar R) ∧
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)).map (readWilsonExteriorCollar R) ∧
      ENNReal.ofReal ((Real.exp (-C))^2/2)*seed Set.univ ≤ w Set.univ := by
  exact wilson_collar_common_mass_of_draw_budget hβ R x order M cover seed left right matched C (Or.inl budget)

/-- The expected loss under the normalized shared draw law suffices to
pay for common mass of the two actual Wilson collar laws. -/
theorem wilson_collar_common_mass_of_draw_mean {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)) [IsFiniteMeasure seed]
    (left : seed.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1))
    (right : seed.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2))
    (matched : ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z)
    (C : ℝ)
    (integrableLoss : Integrable
      (collarDrawCost (wilsonCollarDrawEdit R order)
        (fun j => wilsonExteriorFibreLoss β R x (order j)) M)
      (wilsonCollarAffinityProposal β R x order seed M))
    (meanLoss : (∫ h, collarDrawCost (wilsonCollarDrawEdit R order)
        (fun j => wilsonExteriorFibreLoss β R x (order j)) M h
        ∂wilsonCollarAffinityProposal β R x order seed M) ≤ C*(seed Set.univ).toReal) :
    ∃ w : Measure (WilsonExteriorCollar R),
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).map (readWilsonExteriorCollar R) ∧
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)).map (readWilsonExteriorCollar R) ∧
      ENNReal.ofReal ((Real.exp (-C))^2/2)*seed Set.univ ≤ w Set.univ := by
  exact wilson_collar_common_mass_of_draw_budget hβ R x order M cover seed left right matched C
    (Or.inr (Or.inl ⟨integrableLoss,meanLoss⟩))

/-- An entropy payment under the actual first exterior draw law
supplies common mass for the original collar readout. The seed may
be restricted before any draws, so the result can be applied to a
geometrically selected set of source pairs. -/
theorem wilson_collar_common_mass_of_log_ratio_mean {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)) [IsFiniteMeasure seed]
    (left : seed.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1))
    (right : seed.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2))
    (matched : ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z) (B : ℝ) :
    let law := (collarDrawReference seed SUtwo.probHaar M).withDensity
      (collarDrawDensity (wilsonCollarDrawEdit R order)
        (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2) M)
    Integrable (wilsonCollarDrawLogRatio β R x order M) law →
    (∫ h,wilsonCollarDrawLogRatio β R x order M h ∂law) ≤ B*(seed Set.univ).toReal →
    ∃ w : Measure (WilsonExteriorCollar R),
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).map (readWilsonExteriorCollar R) ∧
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)).map (readWilsonExteriorCollar R) ∧
      ENNReal.ofReal (Real.exp (-B)/2)*seed Set.univ ≤ w Set.univ := by
  intro law ci mean
  have paid := wilson_collar_common_mass_of_draw_budget hβ R x order M cover seed left right matched
    (B/2) (Or.inr (Or.inr ⟨ci,by
      rw [show 2*(B/2) = B by ring]
      exact mean⟩))
  simpa only [pow_two,← Real.exp_add,show -(B/2)+ -(B/2) = -B by ring] using paid

/-- The conditional entropy of one draw at its actual shared state. -/
def wilsonCollarConditionalEntropy (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (order : ℕ → {v // ¬ wilsonShellInterior R v}) (j : ℕ)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) : ℝ :=
  let p := wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1
  let q := wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.2
  ∫ u, (p u).toReal * Real.log ((p u).toReal/(q u).toReal) ∂SUtwo.probHaar

/-- The actual conditional-entropy means determine the path entropy
on the first law, for any finite seed. Integrability follows from
the normalized native densities at the fixed cutoff. -/
theorem wilson_collar_log_ratio_mean_eq_conditional_sum {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R))
    [IsFiniteMeasure seed] (M : ℕ) :
    let ν := fun k => (collarDrawReference seed SUtwo.probHaar k).withDensity
      (collarDrawDensity (wilsonCollarDrawEdit R order)
        (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2) k)
    Integrable (wilsonCollarDrawLogRatio β R x order M) (ν M) ∧
    (∫ h,wilsonCollarDrawLogRatio β R x order M h ∂ν M) =
      ∑ j : Fin M, ∫ h,wilsonCollarConditionalEntropy β R x order j
        (collarDrawState (wilsonCollarDrawEdit R order) j h) ∂ν j := by
  intro ν
  let edit := wilsonCollarDrawEdit R order
  let em := measurable_wilson_collar_draw_edit R order
  let p := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2
  let q := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.1.2 z.2
  have pm (j) : Measurable (p j) :=
    (measurable_wilson_exterior_fibre_density hβ R _ (order j)).comp
      (measurable_fst.fst.prodMk measurable_snd)
  have qm (j) : Measurable (q j) :=
    (measurable_wilson_exterior_fibre_density hβ R _ (order j)).comp
      (measurable_fst.snd.prodMk measurable_snd)
  have pp (j z) : 0 < p j z := wilson_exterior_fibre_pos hβ R _ _ _ _
  have qp (j z) : 0 < q j z := wilson_exterior_fibre_pos hβ R _ _ _ _
  have pf (j z) : p j z ≠ ∞ := wilson_exterior_fibre_ne_top hβ R _ _ _ _
  have qf (j z) : q j z ≠ ∞ := wilson_exterior_fibre_ne_top hβ R _ _ _ _
  have pn (j z) : (∫⁻ u,p j (z,u) ∂SUtwo.probHaar) = 1 :=
    wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j) z.1
  obtain ⟨lo,hi,lo0,hi0,cap⟩ := wilson_exterior_fibre_toReal_bounds (a := a) (n := n) (N := N) hβ
  let D := Real.log hi-Real.log lo
  have bound (j z) : |Real.log ((p j z).toReal/(q j z).toReal)| ≤ D := by
    obtain ⟨pl,ph⟩ := cap R (fun v => (x v).1) (order j) z.1.1 z.2
    obtain ⟨ql,qh⟩ := cap R (fun v => (x v).2) (order j) z.1.2 z.2
    have hp := lo0.trans_le pl
    have hq := lo0.trans_le ql
    rw [Real.log_div hp.ne' hq.ne',abs_le]
    constructor <;>
      linarith only [Real.log_le_log lo0 pl,Real.log_le_log lo0 ql,Real.log_le_log hp ph,
        Real.log_le_log hq qh,show D = Real.log hi-Real.log lo from rfl]
  let L := wilsonCollarDrawLogRatio β R x order
  have pathBound (k) (h : CollarDrawHistory _ SUtwo.El k) : |L k h| ≤ k*D := by
    induction k with
    | zero => simp [L,wilsonCollarDrawLogRatio,collarDrawDensity]
    | succ k ih =>
      have e : L (k+1) h = L k h.1 +
          Real.log ((p k (collarDrawState edit k h.1,h.2)).toReal /
            (q k (collarDrawState edit k h.1,h.2)).toReal) :=
        collar_draw_log_likelihood_eq_sum edit p q pp qp pf qf (k+1) h
      rw [e,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add (ih h.1) (bound _ _))
  have pathI (k : ℕ) : Integrable (L k) (ν k) := by
    have m : (ν k) Set.univ = seed Set.univ := by
      change ((collarDrawReference seed SUtwo.probHaar k).withDensity
        (collarDrawDensity edit p k)) Set.univ = _
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact collar_draw_density_mass seed SUtwo.probHaar edit em p pm pn k
    let _ : IsFiniteMeasure (ν k) := ⟨m.trans_lt (measure_lt_top _ _)⟩
    have hm : Measurable (L k) := Real.measurable_log.comp
      ((measurable_collar_draw_density edit em p pm k).ennreal_toReal.div
        (measurable_collar_draw_density edit em q qm k).ennreal_toReal)
    exact Integrable.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs]
      exact pathBound k h)
  exact ⟨pathI M,collar_draw_first_law_entropy_sum seed SUtwo.probHaar edit em p q pm qm pp qp pf qf pn
    M (fun k _ => ⟨D,bound k⟩) (fun k _ => pathI k)⟩

/-- Conditional entropy means on the original first-law prefixes
pay for the completed collar readout. The input is a sum of local
payments and the output is common mass for the actual exterior laws. -/
theorem wilson_collar_common_mass_of_conditional_entropy {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)) [IsFiniteMeasure seed]
    (left : seed.map Prod.fst ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).1))
    (right : seed.map Prod.snd ≤ wilsonSingleShellExteriorLaw β R (fun v => (x v).2))
    (matched : ∀ᵐ z ∂seed, wilsonCollarMatches R order 0 z) (B : ℝ) :
    let ν := fun k => (collarDrawReference seed SUtwo.probHaar k).withDensity
      (collarDrawDensity (wilsonCollarDrawEdit R order)
        (fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2) k)
    (∑ j : Fin M, ∫ h, wilsonCollarConditionalEntropy β R x order j
        (collarDrawState (wilsonCollarDrawEdit R order) j h) ∂ν j) ≤ B*(seed Set.univ).toReal →
    ∃ w : Measure (WilsonExteriorCollar R),
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).1)).map (readWilsonExteriorCollar R) ∧
      w ≤ (wilsonSingleShellExteriorLaw β R (fun v => (x v).2)).map (readWilsonExteriorCollar R) ∧
      ENNReal.ofReal (Real.exp (-B)/2)*seed Set.univ ≤ w Set.univ := by
  intro ν paid
  obtain ⟨ci,eq⟩ := wilson_collar_log_ratio_mean_eq_conditional_sum hβ R x order seed M
  exact wilson_collar_common_mass_of_log_ratio_mean hβ R x order M cover seed left right matched
    B ci (eq.trans_le paid)

end NativeDraw

/-- The exact loss accumulated by the adaptive history admits the
thermal bound from the original plaquette member reads. -/
theorem wilson_exterior_fibre_loss_le_staple_reads
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) :
    let w := joinSingleShell R (fun v => (x v).1) z.1
    let w' := joinSingleShell R (fun v => (x v).2) z.2
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 j.castSucc
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) w'.1 w'.2 j.castSucc
    let W := wilsonMiddleWindow X (w.2 j) (w.2 (nextHistoryRow j room))
    let V := wilsonMiddleWindow X' (w'.2 j) (w'.2 (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l 1 1
    let t := middleLinkTransportedStaple β V l 1 1
    let price := 9*stapleReadBudget β W V l/(1+‖s‖+‖t‖)
    wilsonExteriorFibreLoss β R x ⟨(j,e),h⟩ z ≤ (8*max 1 Radial.K)*price := by
  intro w w' X X' W V l s t price
  have pay := wilson_exterior_fibre_affinity_from_staple_reads hn hβ R x z j room e h
  change ENNReal.ofReal (Real.exp ((-(8*max 1 Radial.K))*price)) ≤
    wilsonExteriorFibreAffinity β R x ⟨(j,e),h⟩ z at pay
  rw [← wilson_exterior_fibre_affinity_eq_exp_loss hβ R x ⟨(j,e),h⟩ z] at pay
  have exp_le := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp pay
  have loss := Real.exp_le_exp.mp exp_le
  linarith only [loss]


/-- The exact member map from the three-slice window to the pinned
history. Temporal links and the unused padding have the fixed value
one in both histories. -/
def wilsonMiddleWindowHistoryMember (j : Fin N) (room : j.val+1 < N)
    (l : Edge (Site n)) : Option (PinnedLink N a n) :=
  if h : l.2 = a then none else
    let e : Tile a n := (drop a l.1,⟨l.2,h⟩)
    if l.1 a = 0 then some (j.castSucc,e)
    else if l.1 a = 1 then some (j.succ,e)
    else if l.1 a = 2 then some ((nextHistoryRow j room).succ,e)
    else none

theorem wilson_middle_window_reads_history_member (p : Leaf SUtwo a n)
    (q : Fin N → Leaf SUtwo a n) (j : Fin N) (room : j.val+1 < N)
    (l : Edge (Site n)) :
    wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc)
      (q j) (q (nextHistoryRow j room)) l =
        match wilsonMiddleWindowHistoryMember (a := a) j room l with
        | none => 1
        | some (t,e) => Fin.cons (α := fun _ => Leaf SUtwo a n) p q t e := by
  by_cases ht : l.2 = a
  · simp [wilsonMiddleWindow,chain,wilsonMiddleWindowHistoryMember,ht]
  · by_cases h0 : l.1 a = 0
    · simp [wilsonMiddleWindow,chain,wilsonMiddleWindowHistoryMember,ht,h0]
    · by_cases h1 : l.1 a = 1
      · simp only [wilsonMiddleWindow,chain,wilsonMiddleWindowHistoryMember,
          dif_neg ht,if_neg h0,if_pos h1,Fin.cons_succ]
      · by_cases h2 : l.1 a = 2
        · simp only [wilsonMiddleWindow,chain,wilsonMiddleWindowHistoryMember,
            dif_neg ht,if_neg h0,if_neg h1,if_pos h2,Fin.cons_succ]
        · simp [wilsonMiddleWindow,chain,wilsonMiddleWindowHistoryMember,ht,h0,h1,h2]



/-- A non-padding read fixes its time offset and its lifted spatial
edge in the three-slice chart. -/
theorem wilson_middle_window_member_address (j : Fin N) (room : j.val+1 < N)
    (l : Edge (Site n)) {v : PinnedLink N a n}
    (h : wilsonMiddleWindowHistoryMember j room l = some v) :
    ∃ t : Fin 3, v.1.val = j.val+t.val ∧
      l = (plane a (t.val : Per n) v.2.1,v.2.2.val) := by
  unfold wilsonMiddleWindowHistoryMember at h
  split at h
  · simp at h
  · rename_i ha
    split at h
    · rename_i ht
      injection h with eq
      subst v
      refine ⟨0,by simp,?_⟩
      simp only [Fin.val_zero, Nat.cast_zero, ← ht, plane_from]
    · split at h
      · rename_i ht
        injection h with eq
        subst v
        refine ⟨1,by simp,?_⟩
        simp only [Fin.val_one, Nat.cast_one, ← ht, plane_from]
      · split at h
        · rename_i ht
          injection h with eq
          subst v
          refine ⟨2,?_ ,?_⟩
          · change j.val+1+1 = j.val+2
            omega
          · change l = (plane a (2 : Per n) (drop a l.1),l.2)
            rw [← ht,plane_from]
        · simp at h

private theorem wilson_staple_decode_row_step (e : Tile a n) (j : Fin N) (room : j.val+1 < N)
    (f : Face (Per n)) (hf : f ∈ Orient.through (plane a 1 e.1,e.2.val)) (m : Fin 4)
    {v : PinnedLink N a n}
    (h : wilsonMiddleWindowHistoryMember j room (stapleRead (plane a 1 e.1,e.2.val) f m) = some v) :
    ∃ z : Flat a → ℤ, (∀ d, |z d| ≤ 1) ∧ v.2.1 = e.1+fun d => (z d : Per n) := by
  have origin (k : Fin 4) :
      ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
        drop a (Orient.flink f k).1 = drop a f.1 + fun d => (z d : Per n) := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := Orient.flink_vals f
    have same : ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
        drop a f.1 = drop a f.1+fun d => (z d : Per n) := by
      exact ⟨0,fun _ => Or.inl rfl,by funext d; simp⟩
    have shifted (i : Axis) : ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
        drop a (f.1+step i) = drop a f.1+fun d => (z d : Per n) := by
      refine ⟨fun d => if d.val = i then 1 else 0,fun d => ?_,?_⟩
      · by_cases h : d.val = i <;> simp [h]
      · funext d
        by_cases eq : d.val = i <;> simp [drop,step_apply,eq]
    fin_cases k
    · change ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
          drop a (Orient.flink f 0).1 = drop a f.1 + fun d => (z d : Per n)
      rw [h₀]; exact same
    · change ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
          drop a (Orient.flink f 1).1 = drop a f.1 + fun d => (z d : Per n)
      rw [h₁]; exact shifted _
    · change ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
          drop a (Orient.flink f 2).1 = drop a f.1 + fun d => (z d : Per n)
      rw [h₂]; exact shifted _
    · change ∃ z : Flat a → ℤ, (∀ d, z d = 0 ∨ z d = 1) ∧
          drop a (Orient.flink f 3).1 = drop a f.1 + fun d => (z d : Per n)
      rw [h₃]; exact same
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  obtain ⟨x,hx,src⟩ := origin (Orient.pos l f)
  rw [Orient.pos_spec l f hf] at src
  have source : e.1 = drop a f.1 + fun d => (x d : Per n) := by simpa [l] using src
  obtain ⟨y,hy,dst⟩ := origin (Orient.pos l f+m)
  obtain ⟨t,_,address⟩ := wilson_middle_window_member_address j room (stapleRead l f m) h
  have target : v.2.1 = drop a f.1 + fun d => (y d : Per n) := by
    change drop a (stapleRead l f m).1 = _ at dst
    simpa only [address,dropped] using dst
  refine ⟨y-x,?_ ,?_⟩
  · intro d
    change |y d-x d| ≤ 1
    rcases hx d with eq|eq <;> rcases hy d with he|he <;> simp [eq,he]
  · rw [target,source]
    funext d
    simp [Int.cast_sub]



/-- All actual exterior heat-bath reads stay within one extra spatial
layer beyond the members of the straddling interactions. -/
theorem wilson_stencil_staple_read_spatial_box
    (i : Fin (N+1)) (S : Finset (Tile a n)) (anchor : Row a n) (R r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox anchor R e.1) (room : i.val+r < N)
    (j : Fin N) (buffer : j.val+1 < N) (e : Tile a n)
    (exterior : (j.succ,e) ∈ pinnedExteriorCollar (pinnedStencilShell i S r))
    (f : Face (Per n)) (hf : f ∈ Orient.through (plane a 1 e.1,e.2.val))
    (m : Fin 4) {v : PinnedLink N a n}
    (read : wilsonMiddleWindowHistoryMember j buffer
      (stapleRead (plane a 1 e.1,e.2.val) f m) = some v) :
    WilsonRowBox anchor (R+r+2) v.2.1 := by
  classical
  obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp exterior).1
  have inside := (pinned_stencil_shell_support_between i S hk he).1
  have center : WilsonRowBox anchor (R+r+1) e.1 := by
    simpa only [Nat.add_assoc] using pinned_stencil_shell_spatial_box
      i S anchor R seed (r+1) (by omega) inside
  obtain ⟨d,cap,addr⟩ := wilson_staple_decode_row_step e j buffer f hf m read
  exact wilson_row_box_local_step center d cap addr

/-- Indexed native refresh reads. The time component carries the
buffer proof required by the original three-slice update. -/
abbrev WilsonWindowRead (N : ℕ) (a : Axis) (n : Side) :=
  {j : Fin N // j.val+1 < N} × Tile a n × Face (Per n) × Fin 4

def wilsonWindowReadCentre (x : WilsonWindowRead N a n) : Edge (Site n) :=
  (plane a 1 x.2.1.1,x.2.1.2.val)

def wilsonWindowReadAddress (x : WilsonWindowRead N a n) : Option (PinnedLink N a n) :=
  wilsonMiddleWindowHistoryMember x.1.val x.1.property
    (stapleRead (wilsonWindowReadCentre x) x.2.2.1 x.2.2.2)

/-- Count the actual contributions to one original pinned member.
Different indices are kept even when they read the same member. -/
def wilsonWindowMemberReads (v : PinnedLink N a n) : Finset (WilsonWindowRead N a n) :=
  open Classical in Finset.univ.filter fun x =>
    x.2.2.1 ∈ Orient.through (wilsonWindowReadCentre x) ∧ x.2.2.2 ∈ ({1,2,3} : Finset (Fin 4)) ∧
      wilsonWindowReadAddress x = some v

/-- An original member has at most 72 incoming staple occurrences.
The code consists of its three possible time offsets, one of six
incident faces and one of four positions of the refreshed edge. -/
theorem wilson_window_member_reads_card (hn : 2 ≤ n.val) (v : PinnedLink N a n) :
    (wilsonWindowMemberReads v).card ≤ 72 := by
  classical
  let F := wilsonWindowMemberReads v
  let edge (t : Fin 3) : Edge (Site n) :=
    (plane a (t.val : Per n) v.2.1,v.2.2.val)
  let key (t : Fin 3) (d : {d : Axis // d ≠ v.2.2.val}) (s : Bool) : Face (Per n) :=
    ((edge t).1-(if s then step d.val else 0),PlaqAxes.ordered v.2.2.val d.val d.property.symm)
  have valid (x : ↥F) :
      x.1.2.2.1 ∈ Orient.through (wilsonWindowReadCentre x.1) ∧
        x.1.2.2.2 ∈ ({1,2,3} : Finset (Fin 4)) ∧ wilsonWindowReadAddress x.1 = some v :=
    (Finset.mem_filter.mp x.2).2
  have data (x : ↥F) :
      ∃ (t : Fin 3) (d : {d : Axis // d ≠ v.2.2.val}) (s : Bool),
        v.1.val = x.1.1.val.val+t.val ∧
        stapleRead (wilsonWindowReadCentre x.1) x.1.2.2.1 x.1.2.2.2 = edge t ∧
        x.1.2.2.1 = key t d s := by
    let l := wilsonWindowReadCentre x.1
    let f := x.1.2.2.1
    let m := x.1.2.2.2
    obtain ⟨t,tm,addr⟩ := wilson_middle_window_member_address x.1.1.val x.1.1.property
      (stapleRead l f m) (valid x).2.2
    change stapleRead l f m = edge t at addr
    have through : f ∈ Orient.through (edge t) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Orient.pos l f+m,addr⟩
    obtain ⟨d,s,e⟩ := Orient.wilson_through_address (edge t) f through
    exact ⟨t,d,s,tm,addr,e.symm⟩
  choose t direction side tm addr face using data
  let code (x : ↥F) : Fin 3 × ({d : Axis // d ≠ v.2.2.val} × Bool) × Fin 4 :=
    (t x,(direction x,side x),Orient.pos (wilsonWindowReadCentre x.1) x.1.2.2.1)
  have inj : Function.Injective code := by
    intro x y h
    have tt : t x = t y := congrArg Prod.fst h
    have dd : direction x = direction y := congrArg (fun z => z.2.1.1) h
    have ss : side x = side y := congrArg (fun z => z.2.1.2) h
    have kk : Orient.pos (wilsonWindowReadCentre x.1) x.1.2.2.1 =
        Orient.pos (wilsonWindowReadCentre y.1) y.1.2.2.1 := congrArg (fun z => z.2.2) h
    have jj : x.1.1 = y.1.1 := by
      apply Subtype.ext
      apply Fin.ext
      have h₁ := tm x
      have h₂ := tm y
      rw [tt] at h₁
      omega
    have ff : x.1.2.2.1 = y.1.2.2.1 := by rw [face x,face y,tt,dd,ss]
    have ll : wilsonWindowReadCentre x.1 = wilsonWindowReadCentre y.1 := by
      rw [← Orient.pos_spec _ _ (valid x).1, ← Orient.pos_spec _ _ (valid y).1, kk, ff]
    have ee : x.1.2.1 = y.1.2.1 := by
      apply Prod.ext
      · have h := congrArg (fun z : Edge (Site n) => drop a z.1) ll
        simpa only [wilsonWindowReadCentre,dropped] using h
      · exact Subtype.ext (congrArg Prod.snd ll)
    have mm : x.1.2.2.2 = y.1.2.2.2 := by
      have h := (addr x).trans ((congrArg edge tt).trans (addr y).symm)
      unfold stapleRead at h
      rw [kk,ff] at h
      exact add_left_cancel (Orient.flink_inj hn _ h)
    exact Subtype.ext (Prod.ext jj (Prod.ext ee (Prod.ext ff mm)))
  have bound := Fintype.card_le_of_injective code inj
  have axes : Fintype.card {d : Axis // d ≠ v.2.2.val} = 3 := by
    rw [Fintype.card_subtype_compl (fun j : Axis => j = v.2.2.val),Fintype.card_subtype_eq]
    decide
  simpa only [F,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,axes] using bound


/-- Sum a nonnegative link charge over the actual window reads.
Every distinct native member is charged at most 72 times, independent
of the torus, number of slices and chosen subset of refresh reads. -/
theorem wilson_window_read_sum_le_member_sum (hn : 2 ≤ n.val)
    (A : Finset (WilsonWindowRead N a n)) (members : Finset (PinnedLink N a n))
    (cost : PinnedLink N a n → ℝ) (cost0 : ∀ v, 0 ≤ cost v)
    (face : ∀ x ∈ A, x.2.2.1 ∈ Orient.through (wilsonWindowReadCentre x))
    (step : ∀ x ∈ A, x.2.2.2 ∈ ({1,2,3} : Finset (Fin 4)))
    (cover : ∀ x ∈ A, ∀ v, wilsonWindowReadAddress x = some v → v ∈ members) :
    (∑ x ∈ A, (wilsonWindowReadAddress x).elim 0 cost) ≤ 72*∑ v ∈ members,cost v := by
  classical
  let B := insert none (members.image some)
  let g := fun m : Option (PinnedLink N a n) => m.elim 0 cost
  have maps (x) (hx : x ∈ A) : wilsonWindowReadAddress x ∈ B := by
    cases h : wilsonWindowReadAddress x with
    | none => exact Finset.mem_insert_self _ _
    | some v =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,cover x hx v h,rfl⟩)
  have bound (v) : ((A.filter fun x => wilsonWindowReadAddress x = some v).card : ℝ) ≤ 72 := by
    exact_mod_cast (Finset.card_le_card (show _ ⊆ wilsonWindowMemberReads v from by
      intro x hx
      obtain ⟨ha,hv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,face x ha,step x ha,hv⟩)).trans
        (wilson_window_member_reads_card hn v)
  change (∑ x ∈ A,g (wilsonWindowReadAddress x)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' maps g]
  rw [Finset.sum_insert (by simp),Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
  simp only [g,Option.elim_none,Option.elim_some,Finset.sum_const,nsmul_eq_mul,mul_zero,zero_add,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (bound v) (cost0 v)


/-- The multiplicity bound applies directly to the nested face and
member sum used by the collar sweep. The selected refresh links can
be any subset of the buffered history. -/
theorem wilson_window_selected_staple_charge_le (hn : 2 ≤ n.val)
    (K : Finset ({j : Fin N // j.val+1 < N} × Tile a n))
    (members : Finset (PinnedLink N a n))
    (cost : PinnedLink N a n → ℝ) (cost0 : ∀ v, 0 ≤ cost v)
    (cover : ∀ x ∈ K, ∀ f ∈ Orient.through (plane a 1 x.2.1,x.2.2.val),
      ∀ m ∈ ({1,2,3} : Finset (Fin 4)), ∀ v,
        wilsonMiddleWindowHistoryMember x.1.val x.1.property
          (stapleRead (plane a 1 x.2.1,x.2.2.val) f m) = some v → v ∈ members) :
    (∑ x ∈ K, ∑ f ∈ Orient.through (plane a 1 x.2.1,x.2.2.val),
      ∑ m ∈ ({1,2,3} : Finset (Fin 4)),
        (wilsonMiddleWindowHistoryMember x.1.val x.1.property
          (stapleRead (plane a 1 x.2.1,x.2.2.val) f m)).elim 0 cost) ≤
      72*∑ v ∈ members,cost v := by
  classical
  let records (x : {j : Fin N // j.val+1 < N} × Tile a n) :=
    ((Orient.through (plane a 1 x.2.1,x.2.2.val)) ×ˢ ({1,2,3} : Finset (Fin 4))).image
      (fun f => (x.1,x.2,f.1,f.2) : Face (Per n) × Fin 4 → WilsonWindowRead N a n)
  let A := K.biUnion records
  have info (y) (hy : y ∈ A) :
      (y.1,y.2.1) ∈ K ∧ y.2.2.1 ∈ Orient.through (wilsonWindowReadCentre y) ∧
        y.2.2.2 ∈ ({1,2,3} : Finset (Fin 4)) := by
    obtain ⟨x,hx,rec⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp rec
    exact ⟨hx,(Finset.mem_product.mp hf).1,(Finset.mem_product.mp hf).2⟩
  have budget := wilson_window_read_sum_le_member_sum hn A members cost cost0
    (fun y hy => (info y hy).2.1) (fun y hy => (info y hy).2.2)
    (fun y hy => cover (y.1,y.2.1) (info y hy).1 y.2.2.1 (info y hy).2.1
      y.2.2.2 (info y hy).2.2)
  have dis : Set.PairwiseDisjoint (↑K : Set ({j : Fin N // j.val+1 < N} × Tile a n)) records := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro u h₁ h₂
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨g,_,eq⟩ := Finset.mem_image.mp h₂
    exact ne (congrArg (fun q : WilsonWindowRead N a n => (q.1,q.2.1)) eq).symm
  rw [Finset.sum_biUnion dis] at budget
  convert budget using 1
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [records]
  rw [Finset.sum_image (by
    intro f _ g _ e
    exact congrArg (fun q : WilsonWindowRead N a n => q.2.2) e),Finset.sum_product]
  rfl

/-- The actual plaquette read budget is the sum over indexed
occurrences of their pulled-back history discrepancies. Reads of
fixed temporal and padding links contribute zero. -/
theorem wilson_middle_window_budget_eq_history_reads (β : ℝ)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let H := Fin.cons (α := fun _ => Leaf SUtwo a n) p q
    let H' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q'
    let W := wilsonMiddleWindow (H j.castSucc) (q j) (q (nextHistoryRow j room))
    let V := wilsonMiddleWindow (H' j.castSucc) (q' j) (q' (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    stapleReadBudget β W V l =
      ∑ f ∈ Orient.through l, ∑ k ∈ ({1,2,3} : Finset (Fin 4)),
        match wilsonMiddleWindowHistoryMember (a := a) j room (stapleRead l f k) with
        | none => 0
        | some (t,v) => β^2*‖SUtwo.mat (H t v)-SUtwo.mat (H' t v)‖^2 := by
  intro H H' W V l
  unfold stapleReadBudget
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun k _ => ?_))
  unfold Orient.dlink
  dsimp only [W,V,H,H']
  rw [wilson_middle_window_reads_history_member p q j room,
    wilson_middle_window_reads_history_member p' q' j room]
  cases wilsonMiddleWindowHistoryMember (a := a) j room (stapleRead l f k) with
  | none => simp
  | some member => rcases member with ⟨t,v⟩; rfl


section PhysicalDrawReadouts

attribute [local irreducible] wilsonSingleShellExteriorLaw wilsonCollarFirstDrawLaw joinSingleShell joinStationaryShell
  wilsonMiddleWindow stapleReadBudget wilsonShellMemberDiscrepancy

set_option maxHeartbeats 1200000 in
/-- With the original source weight on the held pair, thermal readouts
of the first replica retain the native stationary history law
through any prefix of the shared collar sweep. -/
theorem wilson_stationary_first_readout_after_collar_draws
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (G : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) → ℝ) (Gb : BM G)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ) :
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} =>
      SUtwo.probHaar.prod SUtwo.probHaar)
    (∫ w : PairedHistory N a n, G (w.1.1,fun j => (w.2 j).1)
      ∂wilsonStationaryPairPathLaw β N) =
      ∫ x : ShellInteriorField R, wilsonHeldPairWeight β R x *
        (∫ h, G (joinSingleShell R (fun v => (x v).1)
          (collarDrawState (wilsonCollarDrawEdit R order) k h).1)
          ∂wilsonCollarFirstDrawLaw β R x order k) ∂interior := by
  intro interior
  let F := fun w : PairedHistory N a n => G (w.1.1,fun j => (w.2 j).1)
  have πm : Measurable (fun w : PairedHistory N a n => (w.1.1,fun j => (w.2 j).1)) :=
    measurable_fst.fst.prodMk (measurable_pi_lambda _ fun j => by
      have ev : Measurable (fun w : PairedHistory N a n => w.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      exact ev.fst)
  have Fb : BM F := Replica.bm_comp Gb πm
  change (∫ w,F w ∂wilsonStationaryPairPathLaw β N) = _
  rw [wilson_stationary_pair_path_integral_normalized_shell hβ R F Fb]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  apply congrArg (fun t => wilsonHeldPairWeight β R x*t)
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R (fun v => (x v).1)
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R (fun v => (x v).2)
  let g := fun y : WilsonShellExteriorLeaf R => G (joinSingleShell R (fun v => (x v).1) y)
  have gm : Measurable g := Gb.1.comp
    ((join_single_shell_measurable R).comp (measurable_const.prodMk measurable_id))
  let read := Prod.fst ∘ collarDrawState (wilsonCollarDrawEdit R order) k
  have rm : Measurable read := measurable_fst.comp
    (measurable_collar_draw_state _ (measurable_wilson_collar_draw_edit R order) k)
  have eq (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      F (joinStationaryShell R (x,zipShellExterior R y)) = g y.1 :=
    congrArg G (join_shell_replica_projection R x y).1
  simp_rw [eq]
  change (∫ y,g y.1 ∂L.prod Q) = ∫ h,g (read h) ∂wilsonCollarFirstDrawLaw β R x order k
  rw [← integral_map measurable_fst.aemeasurable gm.aestronglyMeasurable,
    (measurePreserving_fst (μ := L) (ν := Q)).map_eq,
    ← integral_map rm.aemeasurable gm.aestronglyMeasurable,
    wilson_collar_first_draw_marginal hβ R x order k]


set_option maxHeartbeats 1200000 in
/-- The whole numerator of the native affinity cost is inherited
from the seed. Its indexed plaquette reads are preserved literally,
so repeated reads contribute with their actual multiplicities. -/
theorem wilson_collar_staple_read_budget_le_seed
    (β : ℝ) (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (k : ℕ)
    (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El k)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let z := collarDrawState (wilsonCollarDrawEdit R order) k h
    let A := joinSingleShell R (fun v => (x v).1) z.1
    let B := joinSingleShell R (fun v => (x v).2) z.2
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) A.1 A.2 j.castSucc
    let Y := Fin.cons (α := fun _ => Leaf SUtwo a n) B.1 B.2 j.castSucc
    let W := wilsonMiddleWindow X (A.2 j) (A.2 (nextHistoryRow j room))
    let V := wilsonMiddleWindow Y (B.2 j) (B.2 (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    stapleReadBudget β W V l ≤
      ∑ f ∈ Orient.through l, ∑ m ∈ ({1,2,3} : Finset (Fin 4)),
        match wilsonMiddleWindowHistoryMember (a := a) j room (stapleRead l f m) with
        | none => 0
        | some v => β^2 * wilsonShellMemberDiscrepancy R x (collarDrawInitial k h) v := by
  intro z A B X Y W V l
  change stapleReadBudget β
    (wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) A.1 A.2 j.castSucc) (A.2 j) (A.2 (nextHistoryRow j room)))
    (wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) B.1 B.2 j.castSucc) (B.2 j) (B.2 (nextHistoryRow j room)))
    (plane a 1 e.1,e.2.val) ≤ _
  rw [wilson_middle_window_budget_eq_history_reads β A.1 B.1 A.2 B.2 j room e]
  refine Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun m _ => ?_))
  change (match wilsonMiddleWindowHistoryMember (a := a) j room (stapleRead l f m) with
    | none => 0
    | some (t,v) => β^2 * ‖SUtwo.mat (Fin.cons (α := fun _ => Leaf SUtwo a n) A.1 A.2 t v) -
      SUtwo.mat (Fin.cons (α := fun _ => Leaf SUtwo a n) B.1 B.2 t v)‖^2) ≤ _
  cases member : wilsonMiddleWindowHistoryMember (a := a) j room (stapleRead l f m) with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨t,v⟩
      have bound := wilson_collar_member_discrepancy_le_initial R x order k h (t,v)
      let w := joinStationaryShell R (x,zipShellExterior R z)
      have proj := join_shell_replica_projection R x z
      have hA : (w.1.1,fun k => (w.2 k).1) = A := proj.1
      have hB : (w.1.2,fun k => (w.2 k).2) = B := proj.2
      let atNode := fun c : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) =>
        Fin.cons (α := fun _ => Leaf SUtwo a n) c.1 c.2 t v
      have ha := congrArg atNode hA
      have hb := congrArg atNode hB
      have r :
          ‖SUtwo.mat (Fin.cons (α := fun _ => Leaf SUtwo a n) A.1 A.2 t v)-SUtwo.mat (Fin.cons (α := fun _ => Leaf SUtwo a n) B.1 B.2 t v)‖^2 =
            wilsonShellMemberDiscrepancy R x z (t,v) := by
        change ‖SUtwo.mat (atNode A)-SUtwo.mat (atNode B)‖^2 = _
        rw [← ha,← hb]
        unfold wilsonShellMemberDiscrepancy
        induction t using Fin.cases <;> rfl
      have d : wilsonShellMemberDiscrepancy R x z (t,v) ≤
          wilsonShellMemberDiscrepancy R x (collarDrawInitial k h) (t,v) := bound
      change β^2*(‖SUtwo.mat (atNode A)-SUtwo.mat (atNode B)‖^2) ≤
        β^2*wilsonShellMemberDiscrepancy R x (collarDrawInitial k h) (t,v)
      change ‖SUtwo.mat (atNode A)-SUtwo.mat (atNode B)‖^2 =
        wilsonShellMemberDiscrepancy R x z (t,v) at r
      rw [r]
      exact mul_le_mul_of_nonneg_left d (sq_nonneg β)


universe uSweep

private theorem collar_draw_cost_le_initial_sum {Z A : Type uSweep}
    (edit : ℕ → Z × A → Z) (loss : ℕ → Z → ℝ) (bill : ℕ → Z → ℝ)
    (K : ℕ) (h : CollarDrawHistory Z A K)
    (pay : ∀ k < K, ∀ y : CollarDrawHistory Z A k,
      loss k (collarDrawState edit k y) ≤ bill k (collarDrawInitial k y)) :
    collarDrawCost edit loss K h ≤ ∑ k : Fin K,bill k (collarDrawInitial K h) := by
  induction K with
  | zero => simp [collarDrawCost]
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    change collarDrawCost edit loss K h.1 + loss K (collarDrawState edit K h.1) ≤
      (∑ k : Fin K,bill k (collarDrawInitial K h.1))+bill K (collarDrawInitial K h.1)
    exact add_le_add (ih h.1 (fun k hk => pay k (by omega))) (pay K (by omega) h.1)

/-- An injective buffered sweep pays its entire adaptive staple
numerator from the original pinned seed, with one bounded factor
per distinct seed address rather than one factor per sweep step. -/
theorem wilson_collar_total_staple_budget_le_seed
    (hn : 2 ≤ n.val) (β : ℝ) (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (room : ∀ k, (order k).1.1.val+1 < N) (K : ℕ)
    (injective : Function.Injective (fun k : Fin K => (order k).1))
    (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El K)
    (members : Finset (PinnedLink N a n))
    (cover : ∀ k : Fin K, ∀ f ∈ Orient.through (plane a 1 (order k).1.2.1,(order k).1.2.2.val),
      ∀ m ∈ ({1,2,3} : Finset (Fin 4)), ∀ v,
        wilsonMiddleWindowHistoryMember (order k).1.1 (room k)
          (stapleRead (plane a 1 (order k).1.2.1,(order k).1.2.2.val) f m) = some v → v ∈ members) :
    let loss := fun k (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) =>
      let j := (order k).1.1
      let e := (order k).1.2
      let A := joinSingleShell R (fun v => (x v).1) z.1
      let B := joinSingleShell R (fun v => (x v).2) z.2
      let X := Fin.cons (α := fun _ => Leaf SUtwo a n) A.1 A.2 j.castSucc
      let Y := Fin.cons (α := fun _ => Leaf SUtwo a n) B.1 B.2 j.castSucc
      let W := wilsonMiddleWindow X (A.2 j) (A.2 (nextHistoryRow j (room k)))
      let V := wilsonMiddleWindow Y (B.2 j) (B.2 (nextHistoryRow j (room k)))
      stapleReadBudget β W V (plane a 1 e.1,e.2.val)
    collarDrawCost (wilsonCollarDrawEdit R order) loss K h ≤
      72*∑ v ∈ members, β^2 * wilsonShellMemberDiscrepancy R x (collarDrawInitial K h) v := by
  classical
  intro loss
  let Z := WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R
  let A := {j : Fin N // j.val+1 < N} × Tile a n
  let visit (k : ℕ) : A := (⟨(order k).1.1,room k⟩,(order k).1.2)
  let loc (o : A) : Edge (Site n) := (plane a 1 o.2.1,o.2.2.val)
  let charge (z : Z) (v : PinnedLink N a n) := β^2 * wilsonShellMemberDiscrepancy R x z v
  let bill (k : ℕ) (z : Z) :=
    ∑ f ∈ Orient.through (loc (visit k)), ∑ m ∈ ({1,2,3} : Finset (Fin 4)),
      (wilsonMiddleWindowHistoryMember (visit k).1.val (visit k).1.property
        (stapleRead (loc (visit k)) f m)).elim 0 (charge z)
  have stage (k : ℕ) (_ : k < K) (y : CollarDrawHistory Z SUtwo.El k) :
      loss k (collarDrawState (wilsonCollarDrawEdit R order) k y) ≤
        bill k (collarDrawInitial k y) := by
    have s := wilson_collar_staple_read_budget_le_seed β R x order k y
      (order k).1.1 (room k) (order k).1.2
    dsimp [loss,bill,visit,loc,charge]
    refine s.trans_eq ?_
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro m _
    cases wilsonMiddleWindowHistoryMember (order k).1.1 (room k)
      (stapleRead (plane a 1 (order k).1.2.1,(order k).1.2.2.val) f m) <;> rfl
  refine (collar_draw_cost_le_initial_sum (wilsonCollarDrawEdit R order) loss bill K h stage).trans ?_
  let visits := (Finset.univ : Finset (Fin K)).image (fun k : Fin K => visit k)
  have iv : Function.Injective (fun k : Fin K => visit k) := by
    intro i j eq
    exact injective (congrArg (fun v : A => (v.1.val,v.2)) eq)
  let z := collarDrawInitial K h
  have est := wilson_window_selected_staple_charge_le hn visits members (charge z)
    (fun v => by
      unfold charge wilsonShellMemberDiscrepancy
      exact mul_nonneg (sq_nonneg β) (sq_nonneg _))
    (by
      intro o ho
      change o ∈ (Finset.univ : Finset (Fin K)).image (fun k : Fin K => visit k) at ho
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp ho
      rw [← hk]
      exact cover k)
  dsimp only [visits] at est
  rw [Finset.sum_image (fun _ _ _ _ eq => iv eq)] at est
  exact est

end PhysicalDrawReadouts

private theorem inverse_staple_strength_le_receipt {β T A : ℝ}
    (hβ : 0 ≤ β) (T0 : 0 ≤ T) (A0 : 0 ≤ A) (deficit : 1-T ≤ A) :
    β/(1+β*T) ≤ 2*(1+β*A) := by
  have den : 0 < 1+β*T := by positivity
  by_cases strong : 1/2 ≤ T
  · have small : β/(1+β*T) ≤ 2 := (div_le_iff₀ den).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left strong hβ])
    exact small.trans (by nlinarith only [mul_nonneg hβ A0])
  · have vhalf : 1/2 ≤ A := by linarith only [deficit,lt_of_not_ge strong]
    have cap : β/(1+β*T) ≤ β :=
      (div_le_iff₀ den).mpr (by nlinarith only [mul_nonneg (sq_nonneg β) T0])
    exact cap.trans (by nlinarith only [mul_le_mul_of_nonneg_left vhalf hβ])

/-- A bounded source receipt pays the refresh even at a weak staple.
The exceptional loss is charged to the current physical plaquette
prices, whose stationary first moment is the native thermal bound. -/
theorem wilson_staple_read_cost_le_current_plaquette_charge
    (hn : 2 ≤ n.val) {β B : ℝ} (hβ : 0 ≤ β) (B0 : 0 ≤ B)
    (W V : Config SUtwo n) (l : Edge (Site n))
    (source : stapleReadBudget β W V l ≤ β*B) :
    let s := middleLinkTransportedStaple β W l 1 1
    let t := middleLinkTransportedStaple β V l 1 1
    9*stapleReadBudget β W V l/(1+‖s‖+‖t‖) ≤
      18*B*(1+β*∑ f ∈ Orient.through l, SUtwo.price (faceValue W f)) := by
  intro s t
  let V₀ := ∑ f ∈ Orient.through l, SUtwo.price (faceValue W f)
  let T := ‖Orient.sq W l‖
  have V0 : 0 ≤ V₀ := Finset.sum_nonneg (fun f _ => (SUtwo.price_range _).1)
  have T0 : 0 ≤ T := norm_nonneg _
  have card : (1 : ℝ) ≤ (Orient.through l).card := by
    exact_mod_cast (Orient.through_nonempty l).card_pos
  have deficit := Orient.local_le hn W l
  rw [Orient.D_through hn] at deficit
  change ((Orient.through l).card : ℝ)-T ≤ V₀ at deficit
  have sEq : ‖s‖ = β*T := by
    unfold s middleLinkTransportedStaple T
    simp only [Orient.lift_one,one_mul,star_one,mul_one,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hβ,norm_star]
  have rate : β/(1+β*T) ≤ 2*(1+β*V₀) :=
    inverse_staple_strength_le_receipt hβ T0 V0 ((sub_le_sub_right card T).trans deficit)
  have den1 : 0 ≤ 1+‖s‖+‖t‖ :=
    add_nonneg (add_nonneg zero_le_one (norm_nonneg s)) (norm_nonneg t)
  have den2 : 0 < 1+β*T := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ T0)
  have num : 0 ≤ 9*(β*B) := mul_nonneg (by norm_num) (mul_nonneg hβ B0)
  calc
    _ ≤ 9*(β*B)/(1+‖s‖+‖t‖) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left source (by norm_num)) den1
    _ ≤ 9*(β*B)/(1+β*T) := by
      rw [sEq]
      exact div_le_div_of_nonneg_left num den2 (le_add_of_nonneg_right (norm_nonneg t))
    _ = (9*B)*(β/(1+β*T)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left rate (by positivity : 0 ≤ 9*B)).trans_eq (by
      change (9*B)*(2*(1+β*V₀)) = 18*B*(1+β*V₀)
      ring)



/-- The native entropy bound also covers weak staples. The retained
factor is a local thermal plaquette sum of the first replica, whose
law is unchanged by the adaptive sweep. -/
theorem wilson_exterior_fibre_entropy_le_thermal_charge
    (hn : 3 ≤ n.val) {β B : ℝ} (hβ : 0 ≤ β) (B0 : 0 ≤ B)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (z : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (h : ¬ wilsonShellInterior R (j,e)) :
    let w := joinSingleShell R (fun v => (x v).1) z.1
    let w' := joinSingleShell R (fun v => (x v).2) z.2
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 j.castSucc
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) w'.1 w'.2 j.castSucc
    let W := wilsonMiddleWindow X (w.2 j) (w.2 (nextHistoryRow j room))
    let V := wilsonMiddleWindow X' (w'.2 j) (w'.2 (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let p := wilsonExteriorFibreDensity β R (fun v => (x v).1) ⟨(j,e),h⟩ z.1
    let q := wilsonExteriorFibreDensity β R (fun v => (x v).2) ⟨(j,e),h⟩ z.2
    stapleReadBudget β W V l ≤ β*B →
    (∫ u, (p u).toReal*Real.log ((p u).toReal/(q u).toReal) ∂SUtwo.probHaar) ≤
      (1728*max 1 Radial.K)*B*(1+β*∑ f ∈ Orient.through l, SUtwo.price (faceValue W f)) := by
  intro w w' X X' W V l p q source
  refine (wilson_exterior_fibre_entropy_le_staple_reads hn hβ R x z j room e h).trans ?_
  have cap := wilson_staple_read_cost_le_current_plaquette_charge (by omega : 2 ≤ n.val)
    hβ B0 W V l source
  exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 96*max 1 Radial.K)).trans_eq
    (by ring)

set_option maxHeartbeats 850000 in
/-- Each incident face of the three-slice buffer is read by the
physical stationary law as either a middle spatial plaquette or
one of the two genuine temporal plaquettes. -/
theorem wilson_middle_window_incident_thermal_read
    (hn : 3 ≤ n.val) (e : Tile a n) (f : Face (Per n))
    (hf : f ∈ Orient.through (plane a 1 e.1,e.2.val)) :
    (∃ p : SmallFace a n, ∀ X Y Z : Leaf SUtwo a n,
      SUtwo.price (faceValue (wilsonMiddleWindow X Y Z) f) = SUtwo.price (smallLoop a Y p)) ∨
    (∃ p : Tile a n, ∀ X Y Z : Leaf SUtwo a n,
      SUtwo.price (faceValue (wilsonMiddleWindow X Y Z) f) = SUtwo.price (connect a X Y 1 p)) ∨
    (∃ p : Tile a n, ∀ X Y Z : Leaf SUtwo a n,
      SUtwo.price (faceValue (wilsonMiddleWindow X Y Z) f) = SUtwo.price (connect a Y Z 1 p)) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  obtain ⟨i,far,addr⟩ := Orient.wilson_through_address l f hf
  have time : f.1 a = 1 ∨ f.1 a = 0 := by
    rw [← addr]
    cases far <;> by_cases ia : i.val = a
    all_goals first | (solve | simp [l,step_apply,ia]) | (solve | simp [l,step_apply,Ne.symm ia])
  have v0 : (0 : Per n).val = 0 := ZMod.val_zero
  have v1 : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have v2 : (2 : Per n).val = 2 := by
    have e : (2 : Per n) = ((2:ℕ) : Per n) := rfl
    rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have ne₁ : (1 : Per n) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [v1,v0] at e
    omega
  have ne₂ : (2 : Per n) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [v2,v0] at e
    omega
  have ne₂₁ : (2 : Per n) ≠ 1 := by
    intro h
    have e := congrArg ZMod.val h
    rw [v2,v1] at e
    omega
  obtain ⟨⟨t,p⟩ | ⟨t,p⟩, eq⟩ := (Slice.calendar (n := n) a).surjective f
  · change spatialFace a t p = f at eq
    have nometime : f.1 a = 1 := by
      by_contra! hz
      have ia : i.val = a := by
        by_contra ial
        exact hz (by rw [← addr]; cases far <;> simp [l,step_apply,Ne.symm ial])
      have ordered : (PlaqAxes.ordered l.2 i.val i.property.symm).val.1 = a ∨
          (PlaqAxes.ordered l.2 i.val i.property.symm).val.2 = a := by
        dsimp [PlaqAxes.ordered]
        rcases le_total l.2 i.val with le|le
        · right; rw [max_eq_right le,ia]
        · left; rw [min_eq_right le,ia]
      have eqA : f.2 = PlaqAxes.ordered l.2 i.val i.property.symm :=
        (congrArg Prod.snd addr).symm
      rw [← eqA,← eq] at ordered
      exact ordered.elim p.2.val.1.property p.2.val.2.property
    have ht : t = 1 := by simpa [← eq,spatialFace] using nometime
    subst t
    refine .inl ⟨p,fun X Y Z => ?_⟩
    rw [← eq,wilsonMiddleWindow,raw_cost]
    simp only [if_neg ne₁,if_true]
  · change timely a t p = f at eq
    have ht : t = 1 ∨ t = 0 := by simpa [← eq,timely] using time
    rcases ht with h|h <;> subst t
    · refine .inr (.inr ⟨p,fun X Y Z => ?_⟩)
      rw [← eq,wilsonMiddleWindow,recurring]
      simp only [one_add_one_eq_two,if_neg ne₁,if_neg ne₂,if_neg ne₂₁,if_true]
    · refine .inr (.inl ⟨p,fun X Y Z => ?_⟩)
      rw [← eq,wilsonMiddleWindow,recurring]
      simp only [zero_add,if_neg ne₁,if_true]


set_option maxHeartbeats 1000000 in
/-- The six physical faces which pay for a weak staple have a
cutoff-independent stationary mean, even at a selected interior
slice of a long path. -/
theorem wilson_middle_window_incident_thermal_mean
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    β*(∫ w : PairedHistory N a n,
      let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
      let W := wilsonMiddleWindow (node j.castSucc).1 (node j.succ).1
        (node (nextHistoryRow j room).succ).1
      ∑ f ∈ Orient.through l, SUtwo.price (faceValue W f)
      ∂wilsonStationaryPairPathLaw β N) ≤ 24*wilsonVacuumLocalThermalConstant a := by
  intro l
  let ν := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure ν := wilson_stationary_pair_path_probability β0 N
  let j' := nextHistoryRow j room
  let T := fun (v : Fin (N+1)) (w : PairedHistory N a n) =>
    (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 v).1
  have Tm (v : Fin (N+1)) : Measurable (T v) := by
    induction v using Fin.cases with
    | zero => exact measurable_fst.fst
    | succ u => exact ((measurable_pi_apply u).comp measurable_snd).fst
  have timeEq : j'.castSucc = j.succ := Fin.ext rfl
  let W := fun w => wilsonMiddleWindow (T j.castSucc w) (T j.succ w) (T j'.succ w)
  let price := fun f w => SUtwo.price (faceValue (W w) f)
  let C := wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by
    unfold C wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  let adj := fun (q : Fin N) w => (T q.castSucc w,T q.succ w)
  have adjM (q : Fin N) : Measurable (adj q) := (Tm q.castSucc).prodMk (Tm q.succ)
  let S := fun p (z : Leaf SUtwo a n × Leaf SUtwo a n) =>
    SUtwo.price (smallLoop a z.1 p)
  let U := fun p (z : Leaf SUtwo a n × Leaf SUtwo a n) =>
    SUtwo.price (connect a z.1 z.2 1 p)
  have Sb (p : SmallFace a n) : BM (S p) :=
    ⟨(SUtwo.continuous_price.comp ((small_con a p).comp continuous_fst)).measurable,2,fun z => by
      rw [abs_of_nonneg (SUtwo.price_range _).1]
      exact (SUtwo.price_range _).2⟩
  have Ub (p : Tile a n) : BM (U p) := by
    have uc : Continuous (U p) := by unfold U connect; fun_prop
    refine ⟨uc.measurable,2,fun z => ?_⟩
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2
  have per (f : Face (Per n)) (hf : f ∈ Orient.through l) :
      BM (price f) ∧ β*(∫ w,price f w ∂ν) ≤ 4*C := by
    rcases wilson_middle_window_incident_thermal_read hn e f hf with
      ⟨p,hs⟩ | ⟨p,ht⟩ | ⟨p,ht⟩
    · have eq : price f = S p ∘ adj j' := by
        funext w
        change SUtwo.price (faceValue (W w) f) = SUtwo.price (smallLoop a (T j'.castSucc w) p)
        rw [timeEq]
        exact hs _ _ _
      rw [eq]
      refine ⟨Replica.bm_comp (Sb p) (adjM j'),?_⟩
      have h := wilson_stationary_pair_path_adjacent_first_mean β0 j' (Sb p)
      change (∫ w,(S p ∘ adj j') w ∂ν) = _ at h
      rw [h]
      have b := wilson_vacuum_spatial_face_uniform_thermal_mean (by omega : 2 ≤ n.val) hβ p
      dsimp [S] at b ⊢
      linarith only [b]
    · have eq : price f = U p ∘ adj j := funext (fun w => ht _ _ _)
      rw [eq]
      refine ⟨Replica.bm_comp (Ub p) (adjM j),?_⟩
      have h := wilson_stationary_pair_path_adjacent_first_mean β0 j (Ub p)
      change (∫ w,(U p ∘ adj j) w ∂ν) = _ at h
      rw [h]
      have b := wilson_vacuum_temporal_link_uniform_thermal_mean (by omega : 2 ≤ n.val) hβ p
      dsimp [U] at b ⊢
      linarith only [b,C0]
    · have eq : price f = U p ∘ adj j' := by
        funext w
        change SUtwo.price (faceValue (W w) f) =
          SUtwo.price (connect a (T j'.castSucc w) (T j'.succ w) 1 p)
        rw [timeEq]
        exact ht _ _ _
      rw [eq]
      refine ⟨Replica.bm_comp (Ub p) (adjM j'),?_⟩
      have h := wilson_stationary_pair_path_adjacent_first_mean β0 j' (Ub p)
      change (∫ w,(U p ∘ adj j') w ∂ν) = _ at h
      rw [h]
      have b := wilson_vacuum_temporal_link_uniform_thermal_mean (by omega : 2 ≤ n.val) hβ p
      dsimp [U] at b ⊢
      linarith only [b,C0]
  change β*(∫ w,∑ f ∈ Orient.through l,price f w ∂ν) ≤ _
  rw [integral_finsetSum _ (fun f hf => (per f hf).1.int),Finset.mul_sum]
  calc
    _ ≤ ∑ _f ∈ Orient.through l, 4*C := Finset.sum_le_sum (fun f hf => (per f hf).2)
    _ = ((Orient.through l).card : ℝ)*(4*C) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have h : ((Orient.through l).card : ℝ) ≤ 6 :=
        by exact_mod_cast Orient.wilson_through_card_six l
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 4*C by positivity)]


open Classical in
set_option maxHeartbeats 1200000 in
/-- Under the actual first exterior draw law, the mean of the
current weak-staple charge equals the native stationary one.
This is uniform in the number of earlier adaptive draws. -/
theorem wilson_collar_first_draw_incident_thermal_mean
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (PinnedLink N a n)) (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (k : ℕ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} =>
      SUtwo.probHaar.prod SUtwo.probHaar)
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let cost := fun p : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) =>
      let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 p.2 j.castSucc
      let W := wilsonMiddleWindow X (p.2 j) (p.2 (nextHistoryRow j room))
      ∑ f ∈ Orient.through l,SUtwo.price (faceValue W f)
    β*(∫ x, wilsonHeldPairWeight β R x *
      (∫ h, cost (joinSingleShell R (fun v => (x v).1)
        (collarDrawState (wilsonCollarDrawEdit R order) k h).1)
        ∂wilsonCollarFirstDrawLaw β R x order k) ∂interior) ≤
      24*wilsonVacuumLocalThermalConstant a := by
  intro interior l cost
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let P := Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)
  let T (i : Fin (N+1)) (p : P) := Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 p.2 i
  let W := fun p : P => wilsonMiddleWindow (T j.castSucc p) (p.2 j) (p.2 (nextHistoryRow j room))
  have Tm (i : Fin (N+1)) : Measurable (T i) := by
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  have Wm : Measurable W := by
    apply measurable_pi_lambda
    rintro ⟨site,d⟩
    by_cases hd : d = a
    · simpa only [W,wilsonMiddleWindow,chain,dif_pos hd,Pi.one_apply] using
        (measurable_const : Measurable (fun _ : P => (1 : SUtwo.El)))
    · unfold W wilsonMiddleWindow chain
      simp only [dif_neg hd]
      split_ifs
      · exact (measurable_pi_apply _).comp (Tm j.castSucc)
      · exact (measurable_pi_apply _).comp (Tm j.succ)
      · exact (measurable_pi_apply _).comp (Tm (nextHistoryRow j room).succ)
      · exact measurable_const
  have constantFace (f : Face (Per n)) (_ : f ∈ Orient.through l) :
      Measurable (fun p : P => SUtwo.price (faceValue (W p) f)) := by
    have read : Continuous (fun U : Config SUtwo n => faceValue U f) := by unfold faceValue; fun_prop
    exact (SUtwo.continuous_price.comp read).measurable.comp Wm
  have cb : BM cost := by
    refine ⟨Finset.measurable_sum _ constantFace, (Orient.through l).card*2,?_⟩
    intro p
    have h : 0 ≤ cost p := Finset.sum_nonneg fun f _ => (SUtwo.price_range _).1
    rw [abs_of_nonneg h]
    change (∑ f ∈ Orient.through l,SUtwo.price (faceValue (W p) f)) ≤ _
    exact (Finset.sum_le_sum fun f _ => (SUtwo.price_range (faceValue (W p) f)).2).trans_eq
      (by simp [nsmul_eq_mul])
  rw [← wilson_stationary_first_readout_after_collar_draws β0 R cost cb order k]
  have node (w : PairedHistory N a n) (i : Fin (N+1)) :
      (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i).1 =
        Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.1 (fun j => (w.2 j).1) i := by
    induction i using Fin.cases <;> rfl
  simpa only [cost,l,node,Fin.cons_succ] using
    wilson_middle_window_incident_thermal_mean hn hβ j room e

end CollarRead

end

end Foundations.Substitutions.WilsonTick
