import Foundations.Substitutions.WilsonTick.ReturnRefinement
import Foundations.Substitutions.WilsonTick.BlockProj
import Foundations.Substitutions.WilsonTick.Refined
import Foundations.Substitutions.WilsonTick.Decor
import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation

/-! Exact Haar coordinates for the ordered Wilson blocking. The
physical parent return is one coordinate. The remaining fine links
are retained as its fibre coordinates. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {c f : Side}

/-- Use the first fine link of each actual ordered parent path. -/
def returnFirstLink (g : Ratio c f) (e : Edge (Site c)) : Edge (Site f) :=
  (g.embed e.1,e.2)

theorem returnFirstLink_injective (g : Ratio c f) : Function.Injective (returnFirstLink g) := by
  intro e e' h
  have h₁ : g.embed e.1 = g.embed e'.1 := congrArg (fun p : Edge (Site f) => p.1) h
  have h₂ : e.2 = e'.2 := congrArg (fun p : Edge (Site f) => p.2) h
  exact Prod.ext (g.embed_injective h₁) h₂

/-- The uneliminated fine links in an actual parent return fibre. -/
abbrev ReturnFibreLink (g : Ratio c f) := {e : Edge (Site f) // e ∉ Set.range (returnFirstLink g)}

abbrev ReturnFibre (g : Ratio c f) := ReturnFibreLink g → SUtwo.El

private theorem residue_step (g : Ratio c f) (i : Axis) :
    g.residue (step i : Site f) = step i := by
  rw [← wrap_step f,g.residue_wrap,wrap_step]

private theorem return_tail_off_first (g : Ratio c f) (x : Site c) (i : Axis)
    (j : ℕ) (j0 : 0 < j) (jlt : j < g.count.val) :
    (g.embed x + j • step i,i) ∉ Set.range (returnFirstLink g) := by
  rintro ⟨e,he⟩
  have zero : g.residue (g.embed x + j • step i) = 0 := by
    have hx : g.embed e.1 = g.embed x + j • step i :=
      congrArg (fun p : Edge (Site f) => p.1) he
    rw [← hx]
    exact g.residue_embed e.1
  rw [map_add,map_nsmul,g.residue_embed,zero_add,residue_step] at zero
  have ej := congrFun zero i
  have m : (j : Per g.count) = 0 := by
    simpa only [Pi.smul_apply,nsmul_eq_mul,step_apply,eq_self,if_true,mul_one,Pi.zero_apply] using ej
  exact (not_le_of_gt jlt) (Nat.le_of_dvd j0 ((ZMod.natCast_eq_zero_iff _ _).mp m))

/-- The tail following the pivot in an ordered parent link. -/
def returnLinkTail (g : Ratio c f) (U : Config SUtwo f) (e : Edge (Site c)) : SUtwo.El :=
  travel U (g.embed e.1 + step e.2)
    (List.replicate (g.count.val-1) (posDir e.2))

theorem cubic_return_field_head_tail (g : Ratio c f) (U : Config SUtwo f)
    (e : Edge (Site c)) :
    cubicReturnField g U e = U (returnFirstLink g e) * returnLinkTail g U e := by
  unfold cubicReturnField pullReturnField cubicReturnPath returnFirstLink returnLinkTail
  have count : g.count.val = (g.count.val-1)+1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt g.count.property)).symm
  conv_lhs => rw [count]
  rw [List.replicate_succ]
  rfl

/-- Changing any pivot value leaves the remaining factor in the
ordered product fixed. -/
theorem return_link_tail_depends_on_fibre (g : Ratio c f) (U V : Config SUtwo f)
    (same : ∀ e : ReturnFibreLink g, U e = V e) (e : Edge (Site c)) :
    returnLinkTail g U e = returnLinkTail g V e := by
  have step_eq (j m : ℕ) (j0 : 0 < j) (hm : j+m ≤ g.count.val) :
      travel U (g.embed e.1 + j • step e.2) (List.replicate m (posDir e.2)) =
        travel V (g.embed e.1 + j • step e.2) (List.replicate m (posDir e.2)) := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      have jj : j < g.count.val := by omega
      have no := return_tail_off_first g e.1 e.2 j j0 jj
      simp only [List.replicate_succ, travel, Step.pos_read, Step.vec_pos]
      rw [same ⟨_,no⟩,
        show g.embed e.1 + j • step e.2 + step e.2 = g.embed e.1 + (j+1) • step e.2 by
          rw [add_nsmul,one_nsmul,add_assoc],
        ih (j+1) (by omega) (by omega)]
  unfold returnLinkTail
  simpa only [one_nsmul] using step_eq 1 (g.count.val-1) (by decide)
    ((Nat.add_comm _ _).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt g.count.property))).le

/-- Haar law of the uneliminated coordinates. -/
def returnFibreHaar (g : Ratio c f) : Measure (ReturnFibre g) :=
  Measure.pi (fun _ : ReturnFibreLink g => SUtwo.probHaar)

instance (g : Ratio c f) : IsProbabilityMeasure (returnFibreHaar g) := by
  unfold returnFibreHaar
  infer_instance

private noncomputable def splitReturnPivots (g : Ratio c f) :
    Config SUtwo f ≃ᵐ (Config SUtwo c × ReturnFibre g) := by
  classical
  exact
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge (Site f) => SUtwo.El)
        (fun e => e ∈ Set.range (returnFirstLink g))).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Edge (Site c) => SUtwo.El)
          (Equiv.ofInjective _ (returnFirstLink_injective g)).symm).prodCongr
        (MeasurableEquiv.refl _))

private theorem splitReturnPivots_apply (g : Ratio c f) (U : Config SUtwo f) :
    splitReturnPivots g U =
      ((fun i => U (returnFirstLink g i)), fun e : ReturnFibreLink g => U e) := by
  classical
  apply Prod.ext
  · funext i
    let P := Equiv.ofInjective (returnFirstLink g) (returnFirstLink_injective g)
    change (MeasurableEquiv.piCongrLeft (fun _ : Edge (Site c) => SUtwo.El) P.symm)
      (fun e => U e.val) i = U (returnFirstLink g i)
    have eq := MeasurableEquiv.piCongrLeft_apply_apply P.symm
      (β := fun _ : Edge (Site c) => SUtwo.El)
      (fun e : Set.range (returnFirstLink g) => U e.val) (P i)
    simpa only [Equiv.symm_apply_apply,P,Equiv.ofInjective_apply,Equiv.ofInjective_symm_apply] using eq
  · rfl

private theorem splitReturnPivots_haar (g : Ratio c f) :
    MeasurePreserving (splitReturnPivots g) (prior SUtwo f)
      ((prior SUtwo c).prod (returnFibreHaar g)) := by
  classical
  let : Fintype (Set.range (returnFirstLink g)) := Subtype.fintype _
  let W := fun _ : Edge (Site f) => SUtwo.probHaar
  let V := fun _ : Edge (Site c) => SUtwo.probHaar
  have h₁ := measurePreserving_piEquivPiSubtypeProd W (fun e => e ∈ Set.range (returnFirstLink g))
  have h₂ := measurePreserving_piCongrLeft V (Equiv.ofInjective _ (returnFirstLink_injective g)).symm
  exact (h₂.prod (MeasurePreserving.id (returnFibreHaar g))).comp h₁

private def fibreTail (g : Ratio c f) (F : ReturnFibre g) : Config SUtwo c :=
  returnLinkTail g ((splitReturnPivots g).symm (1,F))

private theorem fibreTail_measurable (g : Ratio c f) : Measurable (fibreTail g) := by
  apply measurable_pi_lambda
  intro e
  exact (continuous_travel (G := SUtwo) (List.replicate (g.count.val-1) (posDir e.2))
      (g.embed e.1+step e.2)).measurable.comp
    ((splitReturnPivots g).symm.measurable.comp (measurable_const.prodMk measurable_id))

private def shearReturnPivots (g : Ratio c f) :
    (Config SUtwo c × ReturnFibre g) ≃ᵐ (Config SUtwo c × ReturnFibre g) where
  toFun p := (p.1 * fibreTail g p.2,p.2)
  invFun p := (p.1 * (fibreTail g p.2)⁻¹,p.2)
  left_inv p := Prod.ext (by change p.1 * fibreTail g p.2 * (fibreTail g p.2)⁻¹ = p.1; group) rfl
  right_inv p := Prod.ext (by change p.1 * (fibreTail g p.2)⁻¹ * fibreTail g p.2 = p.1; group) rfl
  measurable_toFun := (measurable_fst.mul ((fibreTail_measurable g).comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.mul ((fibreTail_measurable g).comp measurable_snd).inv).prodMk measurable_snd

private theorem shearReturnPivots_haar (g : Ratio c f) :
    let μ := (prior SUtwo c).prod (returnFibreHaar g)
    MeasurePreserving (shearReturnPivots g) μ μ := by
  intro μ
  let ρ := returnFibreHaar g
  let ν := prior SUtwo c
  have shear : MeasurePreserving
      (fun p : ReturnFibre g × Config SUtwo c => (p.1,p.2 * fibreTail g p.1))
      (ρ.prod ν) (ρ.prod ν) :=
    (MeasurePreserving.id ρ).skew_product
      (g := fun F (v : Config SUtwo c) => v * fibreTail g F)
      (measurable_snd.mul ((fibreTail_measurable g).comp measurable_fst))
      (Filter.Eventually.of_forall fun F => by
        have h : MeasurePreserving (fun v : Config SUtwo c => v * fibreTail g F) ν ν :=
          measurePreserving_pi _ _ (fun e => measurePreserving_mul_right SUtwo.probHaar (fibreTail g F e))
        exact h.map_eq)
  exact Measure.measurePreserving_swap.comp (shear.comp Measure.measurePreserving_swap)

/-- Actual ordered return and retained fibre are independent under
fine Haar. This is an exact parametrization before the Wilson action
is applied. -/
def wilsonReturnFibreChart (g : Ratio c f) :
    Config SUtwo f ≃ᵐ (Config SUtwo c × ReturnFibre g) :=
  (splitReturnPivots g).trans (shearReturnPivots g)

theorem wilson_return_fibre_chart_apply (g : Ratio c f) (U : Config SUtwo f) :
    wilsonReturnFibreChart g U =
      (cubicReturnField g U, fun e : ReturnFibreLink g => U e) := by
  unfold wilsonReturnFibreChart
  change shearReturnPivots g (splitReturnPivots g U) = _
  rw [splitReturnPivots_apply]
  apply Prod.ext
  · funext i
    change U (returnFirstLink g i) * fibreTail g (fun e => U e) i = cubicReturnField g U i
    let W := (splitReturnPivots g).symm (1,fun e => U e)
    have h := congrArg Prod.snd ((splitReturnPivots g).apply_symm_apply (1,fun e => U e))
    rw [splitReturnPivots_apply] at h
    have ht := return_link_tail_depends_on_fibre g W U (congrFun h) i
    rw [cubic_return_field_head_tail]
    exact congrArg (fun r => U (returnFirstLink g i)*r) ht
  · rfl

theorem wilson_return_fibre_chart_haar (g : Ratio c f) :
    MeasurePreserving (wilsonReturnFibreChart g) (prior SUtwo f)
      ((prior SUtwo c).prod (returnFibreHaar g)) :=
  (shearReturnPivots_haar g).comp (splitReturnPivots_haar g)

/-- Reconstruction fixes the actual ordered parent value and every
fine fibre coordinate. -/
theorem wilson_return_fibre_reconstruction (g : Ratio c f)
    (C : Config SUtwo c) (F : ReturnFibre g) :
    let U := (wilsonReturnFibreChart g).symm (C,F)
    cubicReturnField g U = C ∧ ∀ e : ReturnFibreLink g, U e = F e := by
  intro U
  have h := (wilsonReturnFibreChart g).apply_symm_apply (C,F)
  rw [wilson_return_fibre_chart_apply] at h
  exact ⟨congrArg Prod.fst h,congrFun (congrArg Prod.snd h)⟩

/-- Compare two parent returns with the same fibre draw. Their
reconstructions differ only on the pivots of changed parent edges. -/
theorem wilson_return_fibre_shared_draw (g : Ratio c f)
    (C D : Config SUtwo c) (F : ReturnFibre g) :
    let U := (wilsonReturnFibreChart g).symm (C,F)
    let V := (wilsonReturnFibreChart g).symm (D,F)
    (∀ e : ReturnFibreLink g, U e = V e) ∧
    ∀ e : Edge (Site c),
      V (returnFirstLink g e) = D e * (C e)⁻¹ * U (returnFirstLink g e) := by
  intro U V
  obtain ⟨cu,fu⟩ := wilson_return_fibre_reconstruction g C F
  obtain ⟨cv,fv⟩ := wilson_return_fibre_reconstruction g D F
  have shared (e : ReturnFibreLink g) : U e = V e := (fu e).trans (fv e).symm
  refine ⟨shared,fun e => ?_⟩
  have eq := return_link_tail_depends_on_fibre g U V shared e
  have c := cubic_return_field_head_tail g U e
  have d := cubic_return_field_head_tail g V e
  change cubicReturnField g U = C at cu
  change cubicReturnField g V = D at cv
  rw [cu,eq] at c
  rw [cv] at d
  rw [c,d]
  group

/-- The actual Wilson density in ordered-return and fine-fibre
coordinates. The action is evaluated on the fully reconstructed
fine field. -/
def wilsonReturnFibreDensity (g : Ratio c f) (β : ℝ)
    (p : Config SUtwo c × ReturnFibre g) : ℝ≥0∞ :=
  YM.Wilson.weight β ((wilsonReturnFibreChart g).symm p)

theorem wilson_return_fibre_density_measurable (g : Ratio c f) (β : ℝ) :
    Measurable (wilsonReturnFibreDensity g β) :=
  (YM.Wilson.weight_meas β).comp (wilsonReturnFibreChart g).symm.measurable

/-- Before adding any effective-action approximation, the pushforward
of the original Wilson law is exactly its density on the physical
parent return and the retained fine fibre. -/
theorem wilson_return_fibre_law (g : Ratio c f) (β : ℝ) :
    (YM.Wilson.law SUtwo f β).map (wilsonReturnFibreChart g) =
      ((prior SUtwo c).prod (returnFibreHaar g)).withDensity (wilsonReturnFibreDensity g β) := by
  let T := wilsonReturnFibreChart g
  let D := wilsonReturnFibreDensity g β
  have ht := wilson_return_fibre_chart_haar g
  have dm := wilson_return_fibre_density_measurable g β
  unfold YM.Wilson.law
  have w (U : Config SUtwo f) : YM.Wilson.weight β U = D (T U) := by
    unfold D T wilsonReturnFibreDensity
    rw [MeasurableEquiv.symm_apply_apply]
  rw [show (YM.Wilson.weight β : Config SUtwo f → ℝ≥0∞) = (fun U => D (T U)) from funext w]
  ext S hS
  rw [Measure.map_apply ht.measurable hS,withDensity_apply _ (ht.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (ht.measurable hS), ← lintegral_indicator hS,
    ← ht.lintegral_comp (dm.indicator hS)]
  apply lintegral_congr
  intro U
  change (T ⁻¹' S).indicator (fun y => D (T y)) U = S.indicator D (T U)
  by_cases h : T U ∈ S
  · have h' : U ∈ T ⁻¹' S := h
    rw [Set.indicator_of_mem h',Set.indicator_of_mem h]
  · have h' : U ∉ T ⁻¹' S := h
    rw [Set.indicator_of_notMem h',Set.indicator_of_notMem h]

/-- The affected plaquettes of two parent values with a shared
fine-fibre draw. -/
noncomputable def returnFibreChangedFaces (g : Ratio c f)
    (C D : Config SUtwo c) : Finset (Face (Per f)) := by
  classical
  exact Finset.univ.filter fun p =>
    ∃ k : Fin 4, ∃ e, Orient.flink p k = returnFirstLink g e ∧ C e ≠ D e

set_option maxHeartbeats 1000000 in
/-- The action difference of the shared-fibre pairing is localized
to the plaquettes through changed parent pivots. -/
theorem wilson_return_fibre_energy_difference (g : Ratio c f)
    (C D : Config SUtwo c) (F : ReturnFibre g) :
    let U := (wilsonReturnFibreChart g).symm (C,F)
    let V := (wilsonReturnFibreChart g).symm (D,F)
    energy V - energy U =
      ∑ p ∈ returnFibreChangedFaces g C D,
        (SUtwo.price (faceValue V p) - SUtwo.price (faceValue U p)) := by
  classical
  intro U V
  obtain ⟨shared,pivots⟩ := wilson_return_fibre_shared_draw g C D F
  unfold energy
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
  apply sub_eq_zero.mpr
  rw [Orient.price_fq,Orient.price_fq]
  apply congrArg (fun q : ℍ[ℝ] => 1 - q.re)
  apply Orient.fq_congr
  intro k
  by_cases h : Orient.flink p k ∈ Set.range (returnFirstLink g)
  · obtain ⟨e,he⟩ := h
    have same : C e = D e := by
      by_contra hne
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,e,he.symm,hne⟩)
    have pivot : V (returnFirstLink g e) = D e * (C e)⁻¹ * U (returnFirstLink g e) := pivots e
    rw [← he, pivot, ← same, mul_inv_cancel,one_mul]
  · exact (shared ⟨Orient.flink p k,h⟩).symm

/-- The full Wilson density ratio of two matched fibre draws pays
exactly those changed plaquettes. -/
theorem wilson_return_fibre_density_ratio (g : Ratio c f) (β : ℝ)
    (C D : Config SUtwo c) (F : ReturnFibre g) :
    let U := (wilsonReturnFibreChart g).symm (C,F)
    let V := (wilsonReturnFibreChart g).symm (D,F)
    wilsonReturnFibreDensity g β (D,F) =
      ENNReal.ofReal (Real.exp (-β *
        ∑ p ∈ returnFibreChangedFaces g C D,
          (SUtwo.price (faceValue V p) - SUtwo.price (faceValue U p)))) *
          wilsonReturnFibreDensity g β (C,F) := by
  intro U V
  change ENNReal.ofReal (bare β V / partition SUtwo f β) =
    ENNReal.ofReal (Real.exp (-β * ∑ p ∈ returnFibreChangedFaces g C D,
      (SUtwo.price (faceValue V p) - SUtwo.price (faceValue U p)))) *
      ENNReal.ofReal (bare β U / partition SUtwo f β)
  have changeEnergy :
      (∑ p ∈ returnFibreChangedFaces g C D,
        (SUtwo.price (faceValue V p) - SUtwo.price (faceValue U p))) = energy V - energy U :=
    (wilson_return_fibre_energy_difference g C D F).symm
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, changeEnergy]
  unfold bare
  rw [← mul_div_assoc,← Real.exp_add]
  congr 2
  ring

/-- The actual parent density obtained by integrating the retained
fine fields. -/
def wilsonReturnMarginalDensity (g : Ratio c f) (β : ℝ) (C : Config SUtwo c) : ℝ≥0∞ :=
  ∫⁻ F, wilsonReturnFibreDensity g β (C,F) ∂returnFibreHaar g

/-- The Gibbs law inside a specified ordered-return fibre. -/
def wilsonConditionalReturnFibre (g : Ratio c f) (β : ℝ) (C : Config SUtwo c) :
    Measure (ReturnFibre g) :=
  (returnFibreHaar g).withDensity
    (fun F => wilsonReturnFibreDensity g β (C,F) / wilsonReturnMarginalDensity g β C)

private theorem wilson_return_marginal_pos (g : Ratio c f) (β : ℝ) (C : Config SUtwo c) :
    0 < wilsonReturnMarginalDensity g β C := by
  let d F := wilsonReturnFibreDensity g β (C,F)
  have dm : Measurable d := (wilson_return_fibre_density_measurable g β).comp
    (measurable_const.prodMk measurable_id)
  have hp (F : ReturnFibre g) : 0 < d F :=
    ENNReal.ofReal_pos.mpr (div_pos (bare_pos _ _) (partition_pos _))
  change 0 < ∫⁻ F, d F ∂returnFibreHaar g
  rw [lintegral_pos_iff_support dm,show Function.support d = Set.univ from
    Set.eq_univ_of_forall fun F => (hp F).ne',measure_univ]
  exact zero_lt_one

private theorem wilson_return_marginal_lt_top (g : Ratio c f) {β : ℝ} (hβ : 0 ≤ β)
    (C : Config SUtwo c) : wilsonReturnMarginalDensity g β C < ∞ := by
  let Z := partition SUtwo f β
  have Zpos : 0 < Z := partition_pos _
  let d : ℝ≥0∞ := ENNReal.ofReal (1/Z)
  have h (F : ReturnFibre g) : wilsonReturnFibreDensity g β (C,F) ≤ d := by
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ Zpos.le
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul]
    change -(β * energy ((wilsonReturnFibreChart g).symm (C,F))) ≤ 0
    exact neg_nonpos.mpr (mul_nonneg hβ (energy_nonneg _))
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

theorem wilson_conditional_return_fibre_probability (g : Ratio c f) {β : ℝ} (hβ : 0 ≤ β)
    (C : Config SUtwo c) : IsProbabilityMeasure (wilsonConditionalReturnFibre g β C) := by
  let Z := wilsonReturnMarginalDensity g β C
  have dm : Measurable (fun F => wilsonReturnFibreDensity g β (C,F)) :=
    (wilson_return_fibre_density_measurable g β).comp (measurable_const.prodMk measurable_id)
  constructor
  unfold wilsonConditionalReturnFibre
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [div_eq_mul_inv,lintegral_mul_const _ dm]
  change Z * Z⁻¹ = 1
  exact ENNReal.mul_inv_cancel (wilson_return_marginal_pos g β C).ne'
    (wilson_return_marginal_lt_top g hβ C).ne

/-- Exact disintegration of the original Wilson law on a parent
return event and a fine-fibre event. -/
theorem wilson_return_fibre_disintegration (g : Ratio c f) {β : ℝ} (hβ : 0 ≤ β)
    {A : Set (Config SUtwo c)} {B : Set (ReturnFibre g)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((YM.Wilson.law SUtwo f β).map (wilsonReturnFibreChart g)) (A ×ˢ B) =
      ∫⁻ C in A, wilsonReturnMarginalDensity g β C * wilsonConditionalReturnFibre g β C B
        ∂prior SUtwo c := by
  rw [wilson_return_fibre_law,withDensity_apply _ (hA.prod hB),← Measure.prod_restrict]
  rw [lintegral_prod _ (wilson_return_fibre_density_measurable g β).aemeasurable]
  apply lintegral_congr
  intro C
  let Z := wilsonReturnMarginalDensity g β C
  have dm : Measurable (fun F => wilsonReturnFibreDensity g β (C,F)) :=
    (wilson_return_fibre_density_measurable g β).comp (measurable_const.prodMk measurable_id)
  unfold wilsonConditionalReturnFibre
  rw [withDensity_apply _ hB]
  simp_rw [div_eq_mul_inv,lintegral_mul_const _ dm]
  change _ = Z * (_ * Z⁻¹)
  rw [mul_comm _ Z⁻¹,← mul_assoc,ENNReal.mul_inv_cancel
    (wilson_return_marginal_pos g β C).ne' (wilson_return_marginal_lt_top g hβ C).ne,one_mul]

/-- Parent disagreement carried by one reconstructed fine link.
A retained fibre link contributes zero. -/
noncomputable def returnFibreLinkChord (g : Ratio c f) (C D : Config SUtwo c) (e : Edge (Site f)) : ℝ := by
  classical
  exact ∑ i : Edge (Site c), if returnFirstLink g i = e then
    ‖(Orient.lift (D i) : ℍ[ℝ]) - (Orient.lift (C i) : ℍ[ℝ])‖ else 0

/-- With the same fibre draw, the parent difference is moved to its
single pivot isometrically. No extra fine link receives that difference. -/
theorem wilson_return_fibre_link_chord (g : Ratio c f) (C D : Config SUtwo c)
    (F : ReturnFibre g) (e : Edge (Site f)) :
    let U := (wilsonReturnFibreChart g).symm (C,F)
    let V := (wilsonReturnFibreChart g).symm (D,F)
    ‖(Orient.lift (V e) : ℍ[ℝ]) - (Orient.lift (U e) : ℍ[ℝ])‖ = returnFibreLinkChord g C D e := by
  classical
  intro U V
  obtain ⟨shared,pivots⟩ := wilson_return_fibre_shared_draw g C D F
  by_cases he : e ∈ Set.range (returnFirstLink g)
  · obtain ⟨i,rfl⟩ := he
    let u := (C i)⁻¹ * U (returnFirstLink g i)
    have ec : U (returnFirstLink g i) = C i * u := by unfold u; group
    have ed : V (returnFirstLink g i) = D i * u := by
      change (wilsonReturnFibreChart g).symm (D,F) (returnFirstLink g i) = _
      rw [pivots i]
      unfold u
      rw [mul_assoc]
    unfold returnFibreLinkChord
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      calc
        _ = ‖(Orient.lift (D i * u) : ℍ[ℝ]) - (Orient.lift (C i * u) : ℍ[ℝ])‖ := by
          rw [← ed,← ec]
        _ = _ := by
          simp only [Orient.lift_mul,← sub_mul,norm_mul,Orient.lift_norm,mul_one]
    · intro j _ h
      rw [if_neg (fun e => h (returnFirstLink_injective g e))]
    · simp
  · have e' : U e = V e := shared ⟨e,he⟩
    rw [e',sub_self,norm_zero]
    unfold returnFibreLinkChord
    exact (Finset.sum_eq_zero fun i _ => by
      rw [if_neg (fun h => he ⟨i,h⟩)]).symm

/-- The absolute action cost of matching the free coordinates is
bounded by the coarse chords charged once per incident fine face.
Its summands vanish away from the actual changed pivots. -/
theorem wilson_return_fibre_action_budget (g : Ratio c f) (C D : Config SUtwo c)
    (F : ReturnFibre g) :
    let U := (wilsonReturnFibreChart g).symm (C,F)
    let V := (wilsonReturnFibreChart g).symm (D,F)
    |energy V-energy U| ≤
      ∑ p ∈ returnFibreChangedFaces g C D, ∑ k : Fin 4,
        returnFibreLinkChord g C D (Orient.flink p k) := by
  intro U V
  rw [wilson_return_fibre_energy_difference g C D F]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  have bound := Orient.price_lip V U p
  refine bound.trans_eq ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [← Orient.lift_dist]
  exact wilson_return_fibre_link_chord g C D F (Orient.flink p k)

/-- Shared fibre draws give a pointwise minorization of the actual
conditional law. The price is twice the changed-plaquette budget:
one payment for the weight and one for normalization. -/
theorem wilson_conditional_return_fibre_minorization (g : Ratio c f) {β : ℝ}
    (hβ : 0 ≤ β) (C D : Config SUtwo c) :
    let B := β * ∑ p ∈ returnFibreChangedFaces g C D, ∑ k : Fin 4,
      returnFibreLinkChord g C D (Orient.flink p k)
    ENNReal.ofReal (Real.exp (-(2*B))) • wilsonConditionalReturnFibre g β C ≤
      wilsonConditionalReturnFibre g β D := by
  intro B
  let q := fun F => wilsonReturnFibreDensity g β (D,F)
  let p := fun F => wilsonReturnFibreDensity g β (C,F)
  let M := wilsonReturnMarginalDensity g β C
  let N := wilsonReturnMarginalDensity g β D
  let K := ENNReal.ofReal (Real.exp B)
  have K0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have Kf : K ≠ ∞ := ENNReal.ofReal_ne_top
  have inv : ENNReal.ofReal (Real.exp (-B)) = K⁻¹ := by
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  have point (F : ReturnFibre g) : K⁻¹ * p F ≤ q F ∧ q F ≤ K * p F := by
    let U := (wilsonReturnFibreChart g).symm (C,F)
    let V := (wilsonReturnFibreChart g).symm (D,F)
    let Δ := β * (energy V - energy U)
    have hΔ : |Δ| ≤ B := by
      unfold Δ B
      rw [abs_mul, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left (wilson_return_fibre_action_budget g C D F) hβ
    have e := wilson_return_fibre_density_ratio g β C D F
    change q F = ENNReal.ofReal (Real.exp (-β * ∑ p ∈ returnFibreChangedFaces g C D,
      (SUtwo.price (faceValue V p) - SUtwo.price (faceValue U p)))) * p F at e
    rw [show (∑ p ∈ returnFibreChangedFaces g C D,
      (SUtwo.price (faceValue V p) - SUtwo.price (faceValue U p))) = energy V-energy U from
      (wilson_return_fibre_energy_difference g C D F).symm,
      show -β * (energy V - energy U) = -Δ by unfold Δ; ring] at e
    obtain ⟨lo,hi⟩ := abs_le.mp hΔ
    rw [← inv,e]
    exact ⟨mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hi))) le_rfl,
      mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) le_rfl⟩
  have dp : Measurable p := (wilson_return_fibre_density_measurable g β).comp
    (measurable_const.prodMk measurable_id)
  have nle : N ≤ K * M := by
    have e : (∫⁻ F, q F ∂returnFibreHaar g) ≤ ∫⁻ F, K * p F ∂returnFibreHaar g :=
      lintegral_mono fun F => (point F).2
    rw [lintegral_const_mul K dp] at e
    exact e
  have coeff : ENNReal.ofReal (Real.exp (-(2*B))) = K⁻¹ * K⁻¹ := by
    rw [← inv,← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have bound (F : ReturnFibre g) : (K⁻¹*K⁻¹) * (p F / M) ≤ q F / N := by
    calc
      _ = (K⁻¹ * p F) / (K*M) := by
        rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (.inl K0) (.inl Kf)]
        calc
          _ = p F * ((K⁻¹ * K⁻¹) * M⁻¹) := by
            rw [mul_left_comm (p F)]
          _ = p F * (K⁻¹ * (K⁻¹ * M⁻¹)) := by rw [mul_assoc]
          _ = _ := by rw [mul_left_comm (p F) K⁻¹, ← mul_assoc]
      _ ≤ _ := ENNReal.div_le_div (point F).1 nle
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply,smul_eq_mul,coeff]
  unfold wilsonConditionalReturnFibre
  rw [withDensity_apply _ hS,withDensity_apply _ hS,
    ← lintegral_const_mul _ (dp.div_const M)]
  exact lintegral_mono bound

/-- Count the ordered plaquette incidences of each coarse return
pivot in an arbitrary selected set of fine faces. -/
private theorem return_fibre_incidence_budget (g : Ratio c f) (S : Finset (Face (Per f)))
    (chord : Edge (Site c) → ℝ) (nonneg : ∀ e, 0 ≤ chord e) :
    (∑ p ∈ S, ∑ k : Fin 4, ∑ e : Edge (Site c),
      if returnFirstLink g e = Orient.flink p k then chord e else 0) ≤
      96 * ∑ e, chord e := by
  classical
  let count (e : Edge (Site c)) (p : Face (Per f)) :=
    ∑ k : Fin 4, if returnFirstLink g e = Orient.flink p k then chord e else 0
  have bound (e : Edge (Site c)) (p : Face (Per f)) : count e p ≤ 4 * chord e := by
    calc
      _ ≤ ∑ _ : Fin 4, chord e :=
        Finset.sum_le_sum fun k _ => by
          split_ifs
          · exact le_rfl
          · exact nonneg e
      _ = _ := by simp [Finset.sum_const]
  have none (e : Edge (Site c)) (p : Face (Per f))
      (hp : p ∉ Orient.through (returnFirstLink g e)) : count e p = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    refine if_neg (fun h => hp ?_)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, k, h.symm⟩
  have main (e : Edge (Site c)) : (∑ p ∈ S, count e p) ≤ 96 * chord e := by
    have prop (p) : 0 ≤ count e p := Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact nonneg e
      · exact le_rfl
    calc
      _ = ∑ p ∈ S ∩ Orient.through (returnFirstLink g e), count e p := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro p hp notin
        exact none e p (fun hb => notin (Finset.mem_inter.mpr ⟨hp,hb⟩))
      _ ≤ ∑ p ∈ Orient.through (returnFirstLink g e), count e p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => prop p)
      _ ≤ ∑ _p ∈ Orient.through (returnFirstLink g e), 4 * chord e :=
        Finset.sum_le_sum fun p _ => bound e p
      _ = ((Orient.through (returnFirstLink g e)).card : ℝ) * (4 * chord e) := by simp
      _ ≤ 24 * (4 * chord e) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Orient.card_through_le (returnFirstLink g e)) (mul_nonneg (by norm_num) (nonneg e))
      _ = _ := by ring
  have expand (p : Face (Per f)) :
      (∑ k : Fin 4, ∑ e : Edge (Site c),
        if returnFirstLink g e = Orient.flink p k then chord e else 0) = ∑ e, count e p := by
    unfold count
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => main e

/-- Each coarse difference is charged at its single fine pivot.
The charge counts actual ordered incidences, with a bound independent
of the refinement factor and the size of the fine torus. -/
theorem wilson_return_fibre_budget_le_coarse_chords (g : Ratio c f)
    (C D : Config SUtwo c) :
    (∑ p ∈ returnFibreChangedFaces g C D, ∑ k : Fin 4,
      returnFibreLinkChord g C D (Orient.flink p k)) ≤
      96 * ∑ e : Edge (Site c), ‖(Orient.lift (D e) : ℍ[ℝ]) - Orient.lift (C e)‖ :=
  return_fibre_incidence_budget g _ _ (fun _ => norm_nonneg _)

/-- A bounded thermal coarse discrepancy gives one common draw
for the actual fine conditional laws at every compatible refinement. -/
theorem wilson_refinement_shared_fibre_mass (g : Ratio c f) {β B : ℝ} (hβ : 0 ≤ β)
    (C D : Config SUtwo c)
    (hb : β * ∑ e : Edge (Site c), ‖(Orient.lift (D e) : ℍ[ℝ]) - Orient.lift (C e)‖ ≤ B) :
    ENNReal.ofReal (Real.exp (-(192*B))) • wilsonConditionalReturnFibre g β C ≤
      wilsonConditionalReturnFibre g β D := by
  have p := wilson_conditional_return_fibre_minorization g hβ C D
  dsimp only at p
  refine le_trans (b := _) ?_ p
  rw [Measure.le_iff]
  intro S _
  simp only [Measure.smul_apply,smul_eq_mul]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (wilson_return_fibre_budget_le_coarse_chords g C D) hβ
  rw [← mul_assoc, mul_comm β 96, mul_assoc] at h
  linarith only [h,hb]


/-- Apply a coarse rotation at its own fine pivot. All free fine
coordinates, including the remainder of every ordered return, stay fixed. -/
def returnPivotRotation (g : Ratio c f) (R : Config SUtwo c) : Config SUtwo f := by
  classical
  exact fun e => if h : e ∈ Set.range (returnFirstLink g) then
    R ((Equiv.ofInjective _ (returnFirstLink_injective g)).symm ⟨e,h⟩) else 1

theorem return_pivot_rotation_pivot (g : Ratio c f) (R : Config SUtwo c) (e : Edge (Site c)) :
    returnPivotRotation g R (returnFirstLink g e) = R e := by
  classical
  unfold returnPivotRotation
  rw [dif_pos (Set.mem_range_self e)]
  exact congrArg R ((Equiv.ofInjective _ (returnFirstLink_injective g)).symm_apply_apply e)

theorem return_pivot_rotation_off (g : Ratio c f) (R : Config SUtwo c) (e : ReturnFibreLink g) :
    returnPivotRotation g R e = 1 := by
  classical
  unfold returnPivotRotation
  rw [dif_neg e.property]

theorem return_pivot_rotation_inv (g : Ratio c f) (R : Config SUtwo c) :
    returnPivotRotation g R⁻¹ = (returnPivotRotation g R)⁻¹ := by
  classical
  funext e
  unfold returnPivotRotation
  rw [Pi.inv_apply]
  split_ifs <;> simp

/-- The two symmetric fine edits are the two opposite rotations
of the actual coarse return, with the original fine fibre retained. -/
theorem return_pivot_rotation_chart (g : Ratio c f) (R : Config SUtwo c) (U : Config SUtwo f) :
    wilsonReturnFibreChart g (returnPivotRotation g R * U) =
      (R * (wilsonReturnFibreChart g U).1, (wilsonReturnFibreChart g U).2) := by
  classical
  let V := returnPivotRotation g R * U
  have same (e : ReturnFibreLink g) : V e = U e := by
    change returnPivotRotation g R e * U e = U e
    rw [return_pivot_rotation_off,one_mul]
  rw [wilson_return_fibre_chart_apply,wilson_return_fibre_chart_apply]
  apply Prod.ext
  · funext e
    change cubicReturnField g V e = R e * cubicReturnField g U e
    rw [cubic_return_field_head_tail,cubic_return_field_head_tail, return_link_tail_depends_on_fibre g V U same e]
    unfold V
    rw [Pi.mul_apply,return_pivot_rotation_pivot,mul_assoc]
  · exact funext same

/-- Haar translations on the actual fine pivots preserve the
unconditional fine reference law, fibre by fibre. -/
theorem return_pivot_rotation_preserving (g : Ratio c f) (R : Config SUtwo c) :
    MeasurePreserving (fun U => returnPivotRotation g R * U) (prior SUtwo f) (prior SUtwo f) := by
  exact measurePreserving_pi _ _ fun e => measurePreserving_mul_left SUtwo.probHaar (returnPivotRotation g R e)


/-- Choose the coarse rotation using precisely the retained fibre.
These coordinates are fixed by the edit, and coarse Haar is preserved
conditionally on them. -/
theorem return_pivot_family_preserving (g : Ratio c f)
    (R : ReturnFibre g → Config SUtwo c) (Rm : Measurable R) :
    MeasurePreserving (fun U => returnPivotRotation g (R ((wilsonReturnFibreChart g U).2)) * U)
      (prior SUtwo f) (prior SUtwo f) := by
  let ρ := returnFibreHaar g
  let ν := prior SUtwo c
  let E := wilsonReturnFibreChart g
  let V := fun (p : ReturnFibre g × Config SUtwo c) => (p.1,R p.1*p.2)
  have h : MeasurePreserving V (ρ.prod ν) (ρ.prod ν) :=
    (MeasurePreserving.id ρ).skew_product (g := fun F C => R F * C)
      ((Rm.comp measurable_fst).mul measurable_snd)
      (Eventually.of_forall fun F => by
        have ht : MeasurePreserving (fun C : Config SUtwo c => R F * C) ν ν :=
          measurePreserving_pi _ _ (fun e => measurePreserving_mul_left SUtwo.probHaar (R F e))
        exact ht.map_eq)
  let S := (MeasurableEquiv.prodComm : Config SUtwo c × ReturnFibre g ≃ᵐ
    ReturnFibre g × Config SUtwo c)
  have hs : MeasurePreserving S (ν.prod ρ) (ρ.prod ν) := Measure.measurePreserving_swap
  have he : MeasurePreserving E (prior SUtwo f) (ν.prod ρ) := wilson_return_fibre_chart_haar g
  have comp := he.symm.comp (hs.symm.comp (h.comp (hs.comp he)))
  have eq (U : Config SUtwo f) :
      E.symm (S.symm (V (S (E U)))) = returnPivotRotation g (R (E U).2) * U := by
    change E.symm (R (E U).2 * (E U).1,(E U).2) = _
    rw [← return_pivot_rotation_chart g (R (E U).2) U, MeasurableEquiv.symm_apply_apply]
  exact (funext eq) ▸ comp

private theorem return_pivot_chord_sq_at (g : Ratio c f) (R : Config SUtwo c) (e : Edge (Site f)) :
    ‖(Orient.lift (returnPivotRotation g R e) : ℍ[ℝ]) - 1‖^2 =
      ∑ i : Edge (Site c), if returnFirstLink g i = e then ‖(Orient.lift (R i) : ℍ[ℝ])-1‖^2 else 0 := by
  classical
  by_cases h : e ∈ Set.range (returnFirstLink g)
  · obtain ⟨i,rfl⟩ := h
    rw [return_pivot_rotation_pivot,Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg (fun he => hj (returnFirstLink_injective g he))]
    · simp
  · have e₀ : returnPivotRotation g R e = 1 := return_pivot_rotation_off g R ⟨e,h⟩
    rw [e₀,Orient.lift_one,sub_self,norm_zero,zero_pow (by decide)]
    exact (Finset.sum_eq_zero fun i _ => if_neg (fun ei => h ⟨i,ei⟩)).symm

/-- Pivot transport preserves the sum of squared rotation chords
exactly. Repeated refinement therefore keeps the original coarse
budget, without charging again at an intermediate scale. -/
theorem return_pivot_rotation_chord_sq_sum (g : Ratio c f) (R : Config SUtwo c) :
    (∑ e : Edge (Site f), ‖(Orient.lift (returnPivotRotation g R e) : ℍ[ℝ]) - 1‖^2) =
      ∑ i : Edge (Site c), ‖(Orient.lift (R i) : ℍ[ℝ])-1‖^2 := by
  classical
  simp_rw [return_pivot_chord_sq_at g R]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (returnFirstLink g i)]
  · rw [if_pos rfl]
  · intro j _ h
    rw [if_neg h.symm]
  · simp

/-- The rotation cost stays at the coarse scale. A fine refinement
adds no multiplicative cost, even when the rotations are noncommuting. -/
theorem return_pivot_symmetric_action_quadratic (g : Ratio c f)
    (R : Config SUtwo c) (U : Config SUtwo f) :
    let r := returnPivotRotation g R
    energy (r * U) + energy (r⁻¹ * U) - 2*energy U ≤
      384 * ∑ e : Edge (Site c), ‖(Orient.lift (R e) : ℍ[ℝ]) - 1‖^2 := by
  classical
  intro r
  let d (e : Edge (Site c)) := ‖(Orient.lift (R e) : ℍ[ℝ]) - 1‖^2
  let D (e : Edge (Site f)) := ‖(Orient.lift (r e) : ℍ[ℝ]) - 1‖
  have atEdge (e : Edge (Site f)) : D e ^ 2 =
      ∑ i : Edge (Site c), if returnFirstLink g i = e then d i else 0 :=
    return_pivot_chord_sq_at g R e
  have perFace (p : Face (Per f)) :
      (∑ k : Fin 4, D (Orient.flink p k))^2 ≤ 4 * ∑ k : Fin 4, D (Orient.flink p k)^2 := by
    simp only [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (D (Orient.flink p 0)-D (Orient.flink p 1)),
      sq_nonneg (D (Orient.flink p 0)-D (Orient.flink p 2)),
      sq_nonneg (D (Orient.flink p 0)-D (Orient.flink p 3)),
      sq_nonneg (D (Orient.flink p 1)-D (Orient.flink p 2)),
      sq_nonneg (D (Orient.flink p 1)-D (Orient.flink p 3)),
      sq_nonneg (D (Orient.flink p 2)-D (Orient.flink p 3))]
  refine (config_symmetric_action_bound r U).trans ?_
  calc
    _ ≤ 4 * ∑ p : Face (Per f), ∑ k : Fin 4, D (Orient.flink p k)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => perFace p
    _ ≤ 4 * (96 * ∑ e, d e) := by
      simp_rw [atEdge]
      exact mul_le_mul_of_nonneg_left (return_fibre_incidence_budget g Finset.univ d (fun _ => sq_nonneg _))
        (by norm_num)
    _ = _ := by unfold d; ring


private def returnFineDensity (β : ℝ) (U : Config SUtwo f) : ℝ :=
  bare β U / partition SUtwo f β

private theorem return_fine_density_bm {β : ℝ} (hβ : 0 ≤ β) :
    BM (returnFineDensity (f := f) β) := by
  refine ⟨(measurable_bare β).div_const _,(partition SUtwo f β)⁻¹,fun U => ?_⟩
  unfold returnFineDensity
  rw [abs_of_nonneg (div_nonneg (bare_pos β U).le (partition_pos β).le)]
  exact (div_le_div_of_nonneg_right (Orient.bare_le_one hβ U) (partition_pos β).le).trans_eq (one_div _)

/-- The two edited fields carry the original Gibbs densities on
one shared free fibre. Their common part is computed before any
coarse marginal is integrated out. -/
def returnPivotPairMeasure (g : Ratio c f) (R : ReturnFibre g → Config SUtwo c)
    (d : Config SUtwo f → ℝ) :
    Measure (Config SUtwo f × Config SUtwo f) :=
  let r := fun U => returnPivotRotation g (R ((wilsonReturnFibreChart g U).2))
  let P := fun U : Config SUtwo f => r U*U
  let Q := fun U : Config SUtwo f => (r U)⁻¹*U
  ((prior SUtwo f).withDensity (fun U =>
    ENNReal.ofReal (min (d (P U)) (d (Q U))))).map
      (fun U => (P U,Q U))

def wilsonReturnPivotPair (g : Ratio c f) (R : ReturnFibre g → Config SUtwo c) (β : ℝ) :
    Measure (Config SUtwo f × Config SUtwo f) :=
  returnPivotPairMeasure g R (returnFineDensity β)

theorem return_pivot_pair_marginals (g : Ratio c f) (R : ReturnFibre g → Config SUtwo c) (Rm : Measurable R)
    (density : Config SUtwo f → ℝ) (densityM : Measurable density) :
    let Γ := returnPivotPairMeasure g R density
    let law := (prior SUtwo f).withDensity (fun U => ENNReal.ofReal (density U))
    Γ.map Prod.fst ≤ law ∧ Γ.map Prod.snd ≤ law := by
  intro Γ law
  let r := fun U => returnPivotRotation g (R ((wilsonReturnFibreChart g U).2))
  let P := fun U : Config SUtwo f => r U*U
  let Q := fun U : Config SUtwo f => (r U)⁻¹*U
  let μ := prior SUtwo f
  let q := fun U => ENNReal.ofReal (density U)
  let d := fun U => ENNReal.ofReal (min (density (P U)) (density (Q U)))
  have pP : MeasurePreserving P μ μ := return_pivot_family_preserving g R Rm
  have pQ : MeasurePreserving Q μ μ := by
    have heq (U : Config SUtwo f) :
        Q U = returnPivotRotation g ((R ((wilsonReturnFibreChart g U).2))⁻¹) * U := by
      unfold Q r
      rw [return_pivot_rotation_inv]
    rw [funext heq]
    exact return_pivot_family_preserving g (fun F => (R F)⁻¹) Rm.inv
  let pair := fun U => (P U,Q U)
  have pairM : Measurable pair := pP.measurable.prodMk pQ.measurable
  have dom (T : Config SUtwo f → Config SUtwo f) (Tp : MeasurePreserving T μ μ)
      (leq : ∀ U, d U ≤ q (T U)) : (μ.withDensity d).map T ≤ μ.withDensity q :=
    (Measure.map_mono (withDensity_mono (Eventually.of_forall leq)) Tp.measurable).trans_eq
      (map_density_composition Tp q densityM.ennreal_ofReal)
  change ((μ.withDensity d).map pair).map Prod.fst ≤ _ ∧
    ((μ.withDensity d).map pair).map Prod.snd ≤ _
  rw [Measure.map_map measurable_fst pairM,Measure.map_map measurable_snd pairM]
  exact ⟨dom P pP (fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    dom Q pQ (fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))⟩

theorem wilson_return_pivot_pair_marginals (g : Ratio c f) (R : ReturnFibre g → Config SUtwo c) (Rm : Measurable R) (β : ℝ) :
    let Γ := wilsonReturnPivotPair g R β
    Γ.map Prod.fst ≤ YM.Wilson.law SUtwo f β ∧ Γ.map Prod.snd ≤ YM.Wilson.law SUtwo f β :=
  return_pivot_pair_marginals g R Rm (returnFineDensity β) ((measurable_bare β).div_const _)

/-- The unchanged fibre itself carries the lower bound. In particular
it holds on every measurable event in the retained fine coordinates
with the same constant, independent of the refinement ratio. -/
theorem wilson_return_pivot_pair_fibre_minorization (g : Ratio c f) (R : ReturnFibre g → Config SUtwo c)
    (Rm : Measurable R) {β B : ℝ} (hβ : 0 ≤ β)
    (budget : ∀ F, β * (∑ e : Edge (Site c), ‖(Orient.lift (R F e) : ℍ[ℝ]) - 1‖^2) ≤ B) :
    let read := fun U : Config SUtwo f => (wilsonReturnFibreChart g U).2
    let Γ := wilsonReturnPivotPair g R β
    let law := (YM.Wilson.law SUtwo f β).map read
    ENNReal.ofReal (Real.exp (-(384*B))/2) • law ≤ Γ.map (read ∘ Prod.fst) ∧
      Γ.map (read ∘ Prod.fst) = Γ.map (read ∘ Prod.snd) := by
  intro read Γ law
  let r := fun U => returnPivotRotation g (R ((wilsonReturnFibreChart g U).2))
  let P := fun U : Config SUtwo f => r U*U
  let Q := fun U : Config SUtwo f => (r U)⁻¹*U
  let μ := prior SUtwo f
  let d := returnFineDensity (f := f) β
  let common := fun U => ENNReal.ofReal (min (d (P U)) (d (Q U)))
  let pair := fun U => (P U,Q U)
  have pP : MeasurePreserving P μ μ := return_pivot_family_preserving g R Rm
  have pQ : MeasurePreserving Q μ μ := by
    have heq (U : Config SUtwo f) :
        Q U = returnPivotRotation g ((R ((wilsonReturnFibreChart g U).2))⁻¹) * U := by
      unfold Q r
      rw [return_pivot_rotation_inv]
    rw [funext heq]
    exact return_pivot_family_preserving g (fun F => (R F)⁻¹) Rm.inv
  have pairM : Measurable pair := pP.measurable.prodMk pQ.measurable
  have readM : Measurable read := (wilsonReturnFibreChart g).measurable.snd
  have pe : (read ∘ Prod.fst) ∘ pair = read := by
    funext U
    have eq := congrArg Prod.snd (return_pivot_rotation_chart g (R (read U)) U)
    exact eq
  have qe : (read ∘ Prod.snd) ∘ pair = read := by
    funext U
    change (wilsonReturnFibreChart g ((r U)⁻¹*U)).2 = _
    unfold r
    rw [← return_pivot_rotation_inv]
    have eq := congrArg Prod.snd (return_pivot_rotation_chart g (R (read U))⁻¹ U)
    exact eq
  change _ ≤ ((μ.withDensity common).map pair).map (read ∘ Prod.fst) ∧
    ((μ.withDensity common).map pair).map (read ∘ Prod.fst) =
    ((μ.withDensity common).map pair).map (read ∘ Prod.snd)
  rw [Measure.map_map (readM.comp measurable_fst) pairM,
    Measure.map_map (readM.comp measurable_snd) pairM, pe, qe]
  refine ⟨Measure.le_iff.mpr fun T hT => ?_,rfl⟩
  let E := read ⁻¹' T
  have hE : MeasurableSet E := readM hT
  let w := E.indicator (fun _ => (1:ℝ))
  have wb : BM w := by
    refine ⟨measurable_const.indicator hE,1,fun U => ?_⟩
    by_cases hu : U ∈ E <;> simp [w, hu,Set.indicator_of_mem,Set.indicator_of_notMem]
  have w0 (U) : 0 ≤ w U := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have fixed (T₀ : Config SUtwo f → Config SUtwo f) (e : ∀ U, read (T₀ U) = read U) (U) :
      w (T₀ U) = w U := by
    have mem : T₀ U ∈ E ↔ U ∈ E := by change read (T₀ U) ∈ T ↔ read U ∈ T; rw [e]
    by_cases hu : U ∈ E
    · simp [w,hu,mem.mpr hu,Set.indicator_of_mem]
    · simp [w,hu,mt mem.mp hu,Set.indicator_of_notMem]
  have fixP := fixed P (congrFun pe)
  have fixQ := fixed Q (congrFun qe)
  let k := Real.exp (-(384*B)/2)
  have db : BM d := return_fine_density_bm hβ
  have pos (U) : 0 ≤ d U := div_nonneg (bare_pos β U).le (partition_pos β).le
  have pt (U) : k * d U ≤ √(d (P U) * d (Q U)) := by
    have h := mul_le_mul_of_nonneg_left (return_pivot_symmetric_action_quadratic g (R (read U)) U) hβ
    change β * (energy (P U) + energy (Q U) - 2*energy U) ≤
      β * (384 * ∑ e : Edge (Site c), ‖(Orient.lift (R (read U) e) : ℍ[ℝ])-1‖^2) at h
    have bound : β * (energy (P U) + energy (Q U) - 2*energy U) ≤ 384*B := by
      have e := mul_le_mul_of_nonneg_left (budget (read U)) (by norm_num : (0:ℝ) ≤ 384)
      nlinarith only [h,e]
    let Z := partition SUtwo f β
    have Zp : 0 < Z := partition_pos β
    change k * (Real.exp (-β*energy U)/Z) ≤
      √((Real.exp (-β*energy (P U))/Z)*(Real.exp (-β*energy (Q U))/Z))
    rw [div_mul_div_comm,← Real.exp_add,Real.sqrt_div (Real.exp_pos _).le,← Real.exp_half,
      ← pow_two,Real.sqrt_sq Zp.le,← mul_div_assoc]
    unfold k
    rw [← Real.exp_add]
    apply div_le_div_of_nonneg_right _ Zp.le
    exact Real.exp_le_exp.mpr (by nlinarith only [bound])
  have h := symmetric_weighted_density_match (μ := μ) db wb pos w0 P Q pP pQ fixP fixQ
    (Real.exp_pos (-(384*B)/2)) pt
  change (k^2/2) * (∫ U, w U * d U ∂μ) ≤ _ at h
  have eqK : k^2 = Real.exp (-(384*B)) := by unfold k; rw [pow_two,← Real.exp_add]; congr 1; ring
  rw [eqK] at h
  have eqW (F : Config SUtwo f → ℝ) (U : Config SUtwo f) : w U * F U = E.indicator F U := by
    by_cases hu : U ∈ E <;> simp [w, hu,Set.indicator_of_mem,Set.indicator_of_notMem]
  let m := fun U => min (d (P U)) (d (Q U))
  change _ ≤ ∫ U, w U * m U ∂μ at h
  have eqD : (fun U => w U * d U) = E.indicator d := funext (eqW d)
  have eqM : (fun U => w U * m U) = E.indicator m := funext (eqW m)
  rw [eqD,eqM,integral_indicator hE,integral_indicator hE] at h
  have pI := (Replica.bm_comp db pP.measurable).int (μ := μ)
  have qI := (Replica.bm_comp db pQ.measurable).int (μ := μ)
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply readM hT,Measure.map_apply readM hT]
  unfold YM.Wilson.law
  change ENNReal.ofReal (Real.exp (-(384*B))/2) * (μ.withDensity (fun U => ENNReal.ofReal (d U))) E ≤
    (μ.withDensity common) E
  rw [withDensity_apply _ hE,withDensity_apply _ hE]
  change ENNReal.ofReal (Real.exp (-(384*B))/2) * (∫⁻ U in E, ENNReal.ofReal (d U) ∂μ) ≤
    ∫⁻ U in E, ENNReal.ofReal (m U) ∂μ
  have mI : Integrable m (μ.restrict E) := (pI.inf qI).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal (db.int (μ := μ)).integrableOn
      (Eventually.of_forall pos),
    ← ofReal_integral_eq_lintegral_ofReal mI
      (Eventually.of_forall fun U => le_min (pos (P U)) (pos (Q U))),
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (by norm_num))]
  exact ENNReal.ofReal_le_ofReal h


/-- The exact pair used in the coupling has the same retained fibre
on both sides. Its coarse return differs by the square of the rotation. -/
theorem return_pivot_pair_coordinate_relation (g : Ratio c f)
    (R : ReturnFibre g → Config SUtwo c) (U : Config SUtwo f) :
    let T := wilsonReturnFibreChart g
    let r := returnPivotRotation g (R (T U).2)
    let P := T (r*U)
    let Q := T (r⁻¹*U)
    P.2 = Q.2 ∧ P.1 = (R Q.2)^2 * Q.1 := by
  intro T r P Q
  have left : P = (R (T U).2 * (T U).1,(T U).2) :=
    return_pivot_rotation_chart g _ U
  have right : Q = ((R (T U).2)⁻¹ * (T U).1,(T U).2) := by
    unfold Q r
    rw [← return_pivot_rotation_inv]
    exact return_pivot_rotation_chart g _ U
  rw [left,right]
  constructor
  · rfl
  · simp only [pow_two]
    group

set_option maxHeartbeats 1200000 in
/-- Earlier losses are charged solely to the same observed fibre.
This inequality keeps the original pairing and both marginal
constraints under restriction by an arbitrary available density. -/
theorem return_pivot_pair_deletion_cost (g : Ratio c f)
    (R : ReturnFibre g → Config SUtwo c) (Rm : Measurable R)
    {d s : Config SUtwo f → ℝ} (dm : Measurable d) (sm : Measurable s)
    (s0 : ∀ U, 0 ≤ s U) (sub : ∀ U, s U ≤ d U) :
    let read := fun U : Config SUtwo f => (wilsonReturnFibreChart g U).2
    let F := read ∘ Prod.fst
    let loss := ((prior SUtwo f).withDensity (fun U => ENNReal.ofReal (d U - s U))).map read
    (returnPivotPairMeasure g R d).map F ≤ (returnPivotPairMeasure g R s).map F + loss + loss := by
  intro read F loss
  let r := fun U => returnPivotRotation g (R (read U))
  let P := fun U : Config SUtwo f => r U*U
  let Q := fun U : Config SUtwo f => (r U)⁻¹*U
  let μ := prior SUtwo f
  let pair := fun U => (P U,Q U)
  let diag (v : Config SUtwo f → ℝ) := fun U => ENNReal.ofReal (min (v (P U)) (v (Q U)))
  let L := fun U => ENNReal.ofReal (d U - s U)
  have pP : MeasurePreserving P μ μ := return_pivot_family_preserving g R Rm
  have pQ : MeasurePreserving Q μ μ := by
    have eq (U : Config SUtwo f) : Q U = returnPivotRotation g ((R (read U))⁻¹)*U := by
      unfold Q r
      rw [return_pivot_rotation_inv]
    rw [funext eq]
    exact return_pivot_family_preserving g (fun F => (R F)⁻¹) Rm.inv
  have pairM : Measurable pair := pP.measurable.prodMk pQ.measurable
  have readM : Measurable read := (wilsonReturnFibreChart g).measurable.snd
  have pf : read ∘ P = read := funext fun U => by
    have eq := congrArg Prod.snd (return_pivot_rotation_chart g (R (read U)) U)
    exact eq
  have qf : read ∘ Q = read := funext fun U => by
    change (wilsonReturnFibreChart g ((r U)⁻¹*U)).2 = read U
    unfold r
    rw [← return_pivot_rotation_inv]
    have eq := congrArg Prod.snd (return_pivot_rotation_chart g (R (read U))⁻¹ U)
    exact eq
  have Lm : Measurable L := (dm.sub sm).ennreal_ofReal
  have dsm : Measurable (diag s) :=
    ((sm.comp pP.measurable).min (sm.comp pQ.measurable)).ennreal_ofReal
  have recover (T : Config SUtwo f → Config SUtwo f) (pres : MeasurePreserving T μ μ)
      (fix : read ∘ T = read) : (μ.withDensity (L ∘ T)).map read = loss := by
    conv_lhs => rw [← fix, ← Measure.map_map readM pres.measurable]
    have eq : (μ.withDensity (L ∘ T)).map T = μ.withDensity L := map_density_composition pres L Lm
    rw [eq]
  have bound (U) : diag d U ≤ diag s U + (L ∘ P) U + (L ∘ Q) U := by
    have sP := sub (P U)
    have sQ := sub (Q U)
    have le : min (d (P U)) (d (Q U)) ≤
        min (s (P U)) (s (Q U)) + (d (P U) - s (P U)) + (d (Q U) - s (Q U)) := by
      rcases le_total (s (P U)) (s (Q U)) with order | order
      · rw [min_eq_left order]
        exact (min_le_left _ _).trans (by linarith only [sQ])
      · rw [min_eq_right order]
        exact (min_le_right _ _).trans (by linarith only [sP])
    unfold diag L
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_add (le_min (s0 (P U)) (s0 (Q U))) (sub_nonneg.mpr sP),
      ← ENNReal.ofReal_add (add_nonneg (le_min (s0 (P U)) (s0 (Q U))) (sub_nonneg.mpr sP))
        (sub_nonneg.mpr sQ)]
    exact ENNReal.ofReal_le_ofReal le
  have le : μ.withDensity (diag d) ≤ μ.withDensity (diag s + (L ∘ P) + (L ∘ Q)) :=
    withDensity_mono (Eventually.of_forall bound)
  change ((μ.withDensity (diag d)).map pair).map F ≤
    ((μ.withDensity (diag s)).map pair).map F + loss + loss
  have comp : F ∘ pair = read := pf
  rw [Measure.map_map (readM.comp measurable_fst) pairM,
    Measure.map_map (readM.comp measurable_fst) pairM,comp]
  have mapped := Measure.map_mono le readM
  rw [withDensity_add_right _ (Lm.comp pQ.measurable),
    withDensity_add_left dsm,Measure.map_add _ _ readM,Measure.map_add _ _ readM,
    recover P pP pf,recover Q pQ qf] at mapped
  exact mapped

/-- The quadratic, refinement-independent match survives deletions
charged against the same physical fibre. -/
theorem wilson_return_pivot_pair_after_removal (g : Ratio c f)
    (R : ReturnFibre g → Config SUtwo c) (Rm : Measurable R) {β B : ℝ} (hβ : 0 ≤ β)
    (budget : ∀ F, β * (∑ e : Edge (Site c), ‖(Orient.lift (R F e) : ℍ[ℝ]) - 1‖^2) ≤ B)
    (s : Config SUtwo f → ℝ) (sm : Measurable s) (s0 : ∀ U, 0 ≤ s U)
    (sub : ∀ U, s U ≤ bare β U / partition SUtwo f β) :
    let read := fun U : Config SUtwo f => (wilsonReturnFibreChart g U).2
    let law := (YM.Wilson.law SUtwo f β).map read
    let loss := ((prior SUtwo f).withDensity
      (fun U => ENNReal.ofReal (bare β U / partition SUtwo f β - s U))).map read
    ENNReal.ofReal (Real.exp (-(384*B))/2) • law ≤
      (returnPivotPairMeasure g R s).map (read ∘ Prod.fst) + loss + loss :=
  (wilson_return_pivot_pair_fibre_minorization g R Rm hβ budget).1.trans
    (return_pivot_pair_deletion_cost g R Rm (return_fine_density_bm hβ).1 sm s0 sub)

section OrderedPaths

variable {n : Side}

/-- The actual link addresses read by the ordered walk, including
repeated occurrences and links read backwards. -/
def returnReadLinks (b : Site n) : Walk → List (Edge (Site n))
  | [] => []
  | s::w => s.used b :: returnReadLinks (b+s.vec) w

theorem return_travel_eq_of_agree_links {H : Type*} [Group H] {U V : Links (Per n) H} (b : Site n) (w : Walk)
    (agree : ∀ e ∈ returnReadLinks b w, U e = V e) : travel U b w = travel V b w := by
  induction w generalizing b with
  | nil => rfl
  | cons s w ih =>
    have h := agree (s.used b) (List.mem_cons_self ..)
    have tail : travel U (b+s.vec) w = travel V (b+s.vec) w :=
      ih _ (fun e he => agree e (List.mem_cons_of_mem _ he))
    simp only [travel,Step.read,h,tail]

theorem return_travel_eq_of_agree {U V : Config SUtwo n} (b : Site n) (w : Walk)
    (agree : ∀ e ∈ returnReadLinks b w, U e = V e) : travel U b w = travel V b w :=
  return_travel_eq_of_agree_links b w agree

/-- The selected occurrence has its original prefix and suffix.
Its physical address is computed from the prefix endpoint. -/
structure OrderedReturnOccurrence (n : Side) where
  base : Site n
  lead : Walk
  step : Step
  trail : Walk

namespace OrderedReturnOccurrence

def pivot (r : OrderedReturnOccurrence n) : Edge (Site n) :=
  r.step.used (stop r.base r.lead)

def before (r : OrderedReturnOccurrence n) (U : Config SUtwo n) : SUtwo.El :=
  travel U r.base r.lead

def after (r : OrderedReturnOccurrence n) (U : Config SUtwo n) : SUtwo.El :=
  travel U (stop r.base r.lead+r.step.vec) r.trail

def word (r : OrderedReturnOccurrence n) : Walk := r.lead ++ r.step::r.trail

theorem read (r : OrderedReturnOccurrence n) (U : Config SUtwo n) :
    travel U r.base r.word = r.before U * (if r.step.neg then (U r.pivot)⁻¹ else U r.pivot) * r.after U := by
  simp only [word,travel_append,travel,Step.read,before,after,pivot,mul_assoc]

/-- Refreshing a uniquely occurring pivot changes exactly the
central factor in the ordered return. -/
theorem read_update (r : OrderedReturnOccurrence n) (U : Config SUtwo n)
    (lead_free : r.pivot ∉ returnReadLinks r.base r.lead)
    (trail_free : r.pivot ∉ returnReadLinks (stop r.base r.lead+r.step.vec) r.trail)
    (u : SUtwo.El) :
    travel (Function.update U r.pivot u) r.base r.word =
      r.before U * (if r.step.neg then u⁻¹ else u) * r.after U := by
  classical
  have a : r.before (Function.update U r.pivot u) = r.before U :=
    return_travel_eq_of_agree _ _ fun e he => by
      have ne : e ≠ r.pivot := fun h => lead_free (h ▸ he)
      exact Function.update_of_ne ne u U
  have b : r.after (Function.update U r.pivot u) = r.after U :=
    return_travel_eq_of_agree _ _ fun e he => by
      have ne : e ≠ r.pivot := fun h => trail_free (h ▸ he)
      exact Function.update_of_ne ne u U
  rw [r.read,a,b,Function.update_self]

end OrderedReturnOccurrence

/-- A family of actual return occurrences licenses a common Haar
chart if its selected pivots are distinct and each remaining read
belongs to the retained coordinates. -/
structure OrderedReturnPivots (I : Type) (n : Side) where
  occurrence : I → OrderedReturnOccurrence n
  injective : Function.Injective (fun i => (occurrence i).pivot)
  prefix_free : ∀ i e, e ∈ returnReadLinks (occurrence i).base (occurrence i).lead →
    e ∉ Set.range (fun j => (occurrence j).pivot)
  suffix_free : ∀ i e, e ∈ returnReadLinks
      (stop (occurrence i).base (occurrence i).lead+(occurrence i).step.vec) (occurrence i).trail →
    e ∉ Set.range (fun j => (occurrence j).pivot)

private theorem measurePreserving_fibre_shear {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {T : X × Y → X × Y}
    (meas : Measurable T) (keep : ∀ p, (T p).2 = p.2)
    (fibre : ∀ y, MeasurePreserving (fun x => (T (x,y)).1) μ μ) :
    MeasurePreserving T (μ.prod ν) (μ.prod ν) := by
  let B (p : Y × X) := (T p.swap).1
  have bm : Measurable B := measurable_fst.comp (meas.comp measurable_swap)
  have skew : MeasurePreserving (fun p : Y × X => (p.1,B p)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product
      (g := fun y x => (T (x,y)).1) bm (Filter.Eventually.of_forall fun y => (fibre y).map_eq)
  have swap : MeasurePreserving (Prod.swap : X × Y → Y × X) (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  have back : MeasurePreserving (Prod.swap : Y × X → X × Y) (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  have eq : Prod.swap ∘ (fun p : Y × X => (p.1,B p)) ∘ Prod.swap = T := by
    funext p
    exact Prod.ext rfl (keep p).symm
  rw [← eq]
  exact back.comp (skew.comp swap)

namespace OrderedReturnPivots

variable {I : Type} [Fintype I] (g : OrderedReturnPivots I n)

abbrev Pivot := fun i : I => (g.occurrence i).pivot
abbrev Fibre := {e : Edge (Site n) // e ∉ Set.range g.Pivot} → SUtwo.El

def parentHaar : Measure (I → SUtwo.El) := Measure.pi (fun _ : I => SUtwo.probHaar)
def fibreHaar : Measure g.Fibre := by
  classical
  exact Measure.pi (fun _ : {e : Edge (Site n) // e ∉ Set.range g.Pivot} => SUtwo.probHaar)

instance : IsProbabilityMeasure (parentHaar (I := I)) := by
  unfold parentHaar
  infer_instance

instance : IsProbabilityMeasure g.fibreHaar := by
  classical
  unfold fibreHaar
  infer_instance

private def split : Config SUtwo n ≃ᵐ ((I → SUtwo.El) × g.Fibre) := by
  classical
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge (Site n) => SUtwo.El)
    (fun e => e ∈ Set.range g.Pivot)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : I => SUtwo.El) (Equiv.ofInjective _ g.injective).symm).prodCongr
      (MeasurableEquiv.refl _))

private theorem split_apply (U : Config SUtwo n) : g.split U = ((fun i => U (g.Pivot i)),fun e => U e.val) := by
  classical
  apply Prod.ext
  · funext i
    let P := Equiv.ofInjective _ g.injective
    change (MeasurableEquiv.piCongrLeft (fun _ : I => SUtwo.El) P.symm)
      (fun e => U e.val) i = U (g.Pivot i)
    have eq := MeasurableEquiv.piCongrLeft_apply_apply P.symm
      (β := fun _ : I => SUtwo.El) (fun e : Set.range g.Pivot => U e.val) (P i)
    simpa only [Equiv.symm_apply_apply,P,Equiv.ofInjective_apply,Equiv.ofInjective_symm_apply] using eq
  · rfl

private theorem split_haar : MeasurePreserving g.split (prior SUtwo n) ((parentHaar (I := I)).prod g.fibreHaar) := by
  classical
  let _ : Fintype (Set.range g.Pivot) := Subtype.fintype _
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : Edge (Site n) => SUtwo.probHaar)
    (fun e => e ∈ Set.range g.Pivot)
  have h₂ := measurePreserving_piCongrLeft (fun _ : I => SUtwo.probHaar) (Equiv.ofInjective _ g.injective).symm
  exact (h₂.prod (MeasurePreserving.id g.fibreHaar)).comp h₁

private def before (F : g.Fibre) (i : I) : SUtwo.El := (g.occurrence i).before (g.split.symm (1,F))
private def after (F : g.Fibre) (i : I) : SUtwo.El := (g.occurrence i).after (g.split.symm (1,F))

private theorem before_measurable (i : I) : Measurable (g.before · i) :=
  (continuous_travel (G := SUtwo) _ _).measurable.comp
    (g.split.symm.measurable.comp (measurable_const.prodMk measurable_id))

private theorem after_measurable (i : I) : Measurable (g.after · i) :=
  (continuous_travel (G := SUtwo) _ _).measurable.comp
    (g.split.symm.measurable.comp (measurable_const.prodMk measurable_id))

private def orient (i : I) (u : SUtwo.El) : SUtwo.El := if (g.occurrence i).step.neg then u⁻¹ else u

omit [Fintype I] in
private theorem orient_involutive (i : I) : Function.Involutive (g.orient i) := by
  intro u
  unfold orient
  split_ifs <;> simp

omit [Fintype I] in
private theorem orient_haar (i : I) : MeasurePreserving (g.orient i) SUtwo.probHaar SUtwo.probHaar := by
  unfold orient
  split_ifs
  · exact Measure.measurePreserving_inv _
  · exact MeasurePreserving.id _

private def shear : ((I → SUtwo.El) × g.Fibre) ≃ᵐ ((I → SUtwo.El) × g.Fibre) where
  toFun p := (fun i => g.before p.2 i*g.orient i (p.1 i)*g.after p.2 i,p.2)
  invFun p := (fun i => g.orient i ((g.before p.2 i)⁻¹*p.1 i*(g.after p.2 i)⁻¹),p.2)
  left_inv p := Prod.ext (funext fun i => by
    change g.orient i ((g.before p.2 i)⁻¹*(g.before p.2 i*g.orient i (p.1 i)*g.after p.2 i)*
      (g.after p.2 i)⁻¹) = p.1 i
    rw [show (g.before p.2 i)⁻¹*(g.before p.2 i*g.orient i (p.1 i)*g.after p.2 i)*
      (g.after p.2 i)⁻¹ = g.orient i (p.1 i) by group, g.orient_involutive]) rfl
  right_inv p := Prod.ext (funext fun i => by
    change g.before p.2 i*g.orient i (g.orient i ((g.before p.2 i)⁻¹*p.1 i*(g.after p.2 i)⁻¹))*
      g.after p.2 i = p.1 i
    rw [g.orient_involutive]
    group) rfl
  measurable_toFun := (measurable_pi_lambda _ fun i =>
    (((g.before_measurable i).comp measurable_snd).mul
      ((g.orient_haar i).measurable.comp ((measurable_pi_apply i).comp measurable_fst))).mul
        ((g.after_measurable i).comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_pi_lambda _ fun i => (g.orient_haar i).measurable.comp
    ((((g.before_measurable i).comp measurable_snd).inv.mul ((measurable_pi_apply i).comp measurable_fst)).mul
      ((g.after_measurable i).comp measurable_snd).inv)).prodMk measurable_snd

private theorem shear_haar :
    MeasurePreserving g.shear ((parentHaar (I := I)).prod g.fibreHaar)
      ((parentHaar (I := I)).prod g.fibreHaar) := by
  apply measurePreserving_fibre_shear g.shear.measurable (fun _ => rfl)
  intro F
  have slot (i : I) : MeasurePreserving (fun u => g.before F i*g.orient i u*g.after F i)
      SUtwo.probHaar SUtwo.probHaar :=
    (measurePreserving_mul_right SUtwo.probHaar (g.after F i)).comp
      ((measurePreserving_mul_left SUtwo.probHaar (g.before F i)).comp (g.orient_haar i))
  change MeasurePreserving (fun v : I → SUtwo.El => fun i => g.before F i*g.orient i (v i)*g.after F i)
    (parentHaar (I := I)) parentHaar
  exact measurePreserving_pi (fun _ : I => SUtwo.probHaar) (fun _ : I => SUtwo.probHaar) slot

/-- A change of coordinates on the fine Wilson field by actual
ordered returns in place of their pivot occurrences. -/
def chart : Config SUtwo n ≃ᵐ ((I → SUtwo.El) × g.Fibre) := g.split.trans g.shear

theorem chart_apply (U : Config SUtwo n) :
    g.chart U = ((fun i => travel U (g.occurrence i).base (g.occurrence i).word),fun e => U e.val) := by
  unfold chart
  change g.shear (g.split U) = _
  rw [g.split_apply]
  apply Prod.ext
  · funext i
    let F : g.Fibre := fun e => U e.val
    let V := g.split.symm (1,F)
    have off (e : {e : Edge (Site n) // e ∉ Set.range g.Pivot}) : V e.val = U e.val := by
      have h := congrArg Prod.snd (g.split.apply_symm_apply (1,F))
      rw [g.split_apply] at h
      exact congrFun h e
    have a : g.before F i = (g.occurrence i).before U :=
      return_travel_eq_of_agree _ _ fun e he => off ⟨e,g.prefix_free i e he⟩
    have b : g.after F i = (g.occurrence i).after U :=
      return_travel_eq_of_agree _ _ fun e he => off ⟨e,g.suffix_free i e he⟩
    change g.before F i*g.orient i (U (g.Pivot i))*g.after F i =
      travel U (g.occurrence i).base (g.occurrence i).word
    rw [a,b]
    exact ((g.occurrence i).read U).symm
  · rfl

theorem chart_haar : MeasurePreserving g.chart (prior SUtwo n) ((parentHaar (I := I)).prod g.fibreHaar) :=
  g.shear_haar.comp g.split_haar

/-- This changes coordinates of the original weighted fine law.
In particular the marginal is obtained from its true action by
integrating the retained coordinates. -/
theorem chart_density (D : Config SUtwo n → ℝ≥0∞) (Dm : Measurable D) :
    ((prior SUtwo n).withDensity D).map g.chart =
      ((parentHaar (I := I)).prod g.fibreHaar).withDensity (D ∘ g.chart.symm) := by
  let T := g.chart
  let P := D ∘ T.symm
  have ht := g.chart_haar
  have hp := Dm.comp T.symm.measurable
  have w (U : Config SUtwo n) : D U = P (T U) := by simp [P]
  change ((prior SUtwo n).withDensity D).map T = _
  change _ = ((parentHaar (I := I)).prod g.fibreHaar).withDensity P
  have replace : ((prior SUtwo n).withDensity D).map T =
      ((prior SUtwo n).withDensity (fun U => P (T U))).map T :=
    congrArg (fun f : Config SUtwo n → ℝ≥0∞ => ((prior SUtwo n).withDensity f).map T) (funext w)
  rw [replace]
  ext S hS
  rw [Measure.map_apply ht.measurable hS,withDensity_apply _ (ht.measurable hS),
    withDensity_apply _ hS,← lintegral_indicator (ht.measurable hS),← lintegral_indicator hS,
    ← ht.lintegral_comp (hp.indicator hS)]
  apply lintegral_congr
  intro U
  change (T ⁻¹' S).indicator (fun y => P (T y)) U = S.indicator P (T U)
  by_cases h : T U ∈ S
  · exact (Set.indicator_of_mem (show U ∈ T ⁻¹' S from h) _).trans (Set.indicator_of_mem h _).symm
  · exact (Set.indicator_of_notMem (show U ∉ T ⁻¹' S from h) _).trans (Set.indicator_of_notMem h _).symm

theorem chart_wilson_law (β : ℝ) :
    (YM.Wilson.law SUtwo n β).map g.chart =
      ((parentHaar (I := I)).prod g.fibreHaar).withDensity (YM.Wilson.weight β ∘ g.chart.symm) :=
  g.chart_density _ (YM.Wilson.weight_meas β)

end OrderedReturnPivots

private theorem positive_return_read_link (b : Site n) (w : List Axis) (e : Edge (Site n))
    (he : e ∈ returnReadLinks b (positiveWalk w)) :
    ∃ (lead trail : List Axis) (a : Axis), w = lead++a::trail ∧ e = (stop b (positiveWalk lead),a) := by
  induction w generalizing b with
  | nil => simp [positiveWalk,returnReadLinks] at he
  | cons a w ih =>
    simp only [positiveWalk,List.map_cons,returnReadLinks,List.mem_cons] at he
    rcases he with eq|h
    · exact ⟨[],w,a,rfl,eq⟩
    · obtain ⟨lead,trail,d,eq,link⟩ := ih (b+step a) (by simpa only [positiveWalk,Step.vec_pos] using h)
      refine ⟨a::lead,trail,d,by rw [eq]; rfl,?_⟩
      change e = (stop (b+step a) (positiveWalk lead),d)
      exact link

/-- A positive return shorter than a period has a first occurrence
that its own tail cannot read again. -/
theorem positive_return_head_absent_from_tail (b : Site n) (a : Axis) (w : List Axis)
    (room : w.length+1 ≤ n.val) : (b,a) ∉ returnReadLinks (b+step a) (positiveWalk w) := by
  intro h
  obtain ⟨lead,trail,d,eq,link⟩ := positive_return_read_link (b+step a) w (b,a) h
  have where_ : b a = stop (b+step a) (positiveWalk lead) a := congrFun (congrArg Prod.fst link) a
  rw [positive_stop_count,Pi.add_apply,step_apply,if_pos rfl,add_assoc,← Nat.cast_one,← Nat.cast_add] at where_
  have cancelled := add_left_cancel (show b a+0 = b a+((1+lead.count a : ℕ) : Per n) from by simpa using where_)
  have len : lead.length+1 ≤ w.length := by rw [eq,List.length_append,List.length_cons]; omega
  have fit : 1+lead.count a < n.val := by have := List.count_le_length (a := a) (l := lead); omega
  have v := congrArg ZMod.val cancelled
  rw [ZMod.val_zero,ZMod.val_natCast_of_lt fit] at v
  omega

/-- The concrete occurrence separation test places each other base
outside the forward coordinate box of a source word. All actual
prefix and tail occurrences are then licensed for the Haar chart. -/
def separatedPositiveReturnPivots {I : Type} (base : I → Site n) (head : I → Axis)
    (tail : I → List Axis) (room : ∀ i, (tail i).length+1 ≤ n.val)
    (separated : ∀ i j, i ≠ j → ∃ a : Axis, ∀ d : ℕ, d ≤ (tail i).length+1 →
      base i a+(d : Per n) ≠ base j a) : OrderedReturnPivots I n where
  occurrence i := ⟨base i,[],posDir (head i),positiveWalk (tail i)⟩
  injective := by
    intro i j h
    by_contra ne
    obtain ⟨a,apart⟩ := separated i j ne
    have b : base i a = base j a := congrFun (congrArg Prod.fst h) a
    exact apart 0 (Nat.zero_le _) (by simpa using b)
  prefix_free := by simp [returnReadLinks]
  suffix_free := by
    intro i e he
    rintro ⟨j,rfl⟩
    change (base j,head j) ∈ returnReadLinks (base i+step (head i)) (positiveWalk (tail i)) at he
    by_cases same : i = j
    · subst j
      exact positive_return_head_absent_from_tail (base i) (head i) (tail i) (room i) he
    · obtain ⟨a,apart⟩ := separated i j same
      obtain ⟨lead,trail,d,word,link⟩ := positive_return_read_link _ _ _ he
      have eq : base j a = stop (base i+step (head i)) (positiveWalk lead) a :=
        congrFun (congrArg Prod.fst link) a
      have len : lead.length+1 ≤ (tail i).length := by rw [word,List.length_append,List.length_cons]; omega
      let r := (if head i = a then 1 else 0) + lead.count a
      have cap : r ≤ (tail i).length+1 := by
        unfold r
        split_ifs <;> have := List.count_le_length (a := a) (l := lead) <;> omega
      apply apart r cap
      rw [eq,positive_stop_count,Pi.add_apply,step_apply,add_assoc]
      unfold r
      rw [Nat.cast_add]
      by_cases h : head i = a
      · simp [h]
      · simp [h,Ne.symm h]

/-- Read a simultaneous family of actual substitution words as
coordinates of one fine Wilson field. The pivot is the literal first
occurrence in its own word, with separation checked at its original
base point. -/
theorem substitution_ordered_return_pivots {I : Type} (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ} (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (m : ℕ) (base : I → Site n) (axis : I → Axis)
    (room : ∀ i, (sigma.iter m (axis i)).length ≤ n.val)
    (separated : ∀ i j, i ≠ j → ∃ a : Axis, ∀ d : ℕ, d ≤ (sigma.iter m (axis i)).length →
      base i a+(d : Per n) ≠ base j a) :
    ∃ g : OrderedReturnPivots I n, ∀ i, (g.occurrence i).base = base i ∧
      (g.occurrence i).word = substitutionReturnPath sigma m (axis i) := by
  classical
  have nonempty (i : I) : sigma.iter m (axis i) ≠ [] := by
    intro empty
    have h := sigma.len_iter lengths m (axis i)
    rw [empty] at h
    simp only [PisotSpec.Subst.len,List.map_nil,List.sum_nil] at h
    exact (mul_pos (pow_pos hb m) (lengths.1 _)).ne' h.symm
  choose head tail shape using fun i => List.exists_cons_of_ne_nil (nonempty i)
  have r (i : I) : (tail i).length+1 ≤ n.val := by simpa only [shape i,List.length_cons] using room i
  have apart (i j : I) (ne : i ≠ j) : ∃ a : Axis, ∀ d : ℕ, d ≤ (tail i).length+1 →
      base i a+(d : Per n) ≠ base j a := by
    simpa only [shape i,List.length_cons] using separated i j ne
  let g := separatedPositiveReturnPivots base head tail r apart
  refine ⟨g,fun i => ⟨rfl,?_⟩⟩
  change positiveWalk (head i::tail i) = substitutionReturnPath sigma m (axis i)
  rw [substitutionReturnPath,shape i]

end OrderedPaths

end
end Foundations.Substitutions.WilsonTick
