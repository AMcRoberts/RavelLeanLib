import Foundations.Substitutions.WilsonTick.RavelWilsonResponse

/-! # Nested Wilson projections and the variance of a reflected trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℝ)

abbrev LinkSet (l : ℕ+) := Finset (Site l × Axis)

theorem slabRead_outside (A : LinkSet l) (F : Configuration g l → ℝ) :
    DependsOn (wilsonSlabRead haar β A F) (↑A : Set (Site l × Axis))ᶜ := by
  intro U V same
  unfold wilsonSlabRead
  rw [integrateLinks_congr haar _ same, integrateLinks_congr haar _ same]

theorem slabRead_empty (F : Configuration g l → ℝ) (W : Configuration g l) :
    wilsonSlabRead haar β ∅ F W = F W := by
  unfold wilsonSlabRead integrateLinks
  have e (a : (∅ : LinkSet l) → g.image) : Function.updateFinset W ∅ a = W := by
    funext i
    simp [Function.updateFinset]
  simp_rw [e,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact mul_div_cancel_left₀ _ (Real.exp_pos (-β * wilsonEnergy W)).ne'

theorem slabRead_pairing (A : LinkSet l) {F G : Configuration g l → ℝ}
    (hf : Continuous F) (hg : Continuous G) (ext : DependsOn G (↑A : Set (Site l × Axis))ᶜ) :
    (∫ U, F U * G U ∂wilsonLaw g l β haar) =
      ∫ U, wilsonSlabRead haar β A F U * G U ∂wilsonLaw g l β haar := by
  have h := wilson_moment_on_exterior haar β (A := A) (B := ∅) (by simp)
    (fun _ => Or.inr (by simp)) hf hg
    (fun {x y} eq => congrArg F (funext fun i => eq i (by simp))) ext
  simp only [slabRead_empty,Finset.union_empty] at h
  exact h.trans (wilsonExteriorAverage_eq_integral haar β A
    (H := fun W => wilsonSlabRead haar β A F W * G W)
    ((wilsonSlabRead_continuous haar β A hf).mul hg)
    (fun {_ _} eq => congrArg₂ (· * ·) (slabRead_outside haar β A F eq) (ext eq)))

def survivingSquare (A : LinkSet l) (F : Configuration g l → ℝ) :=
  ∫ U, wilsonSlabRead haar β A F U ^ 2 ∂wilsonLaw g l β haar

def layerSquare (A B : LinkSet l) (F : Configuration g l → ℝ) :=
  ∫ U, (wilsonSlabRead haar β A F U - wilsonSlabRead haar β B F U)^2 ∂wilsonLaw g l β haar

theorem layerSquare_exact {A B : LinkSet l} (hab : A ⊆ B) {F : Configuration g l → ℝ}
    (hf : Continuous F) :
    layerSquare haar β A B F = survivingSquare haar β A F - survivingSquare haar β B F := by
  let μ := wilsonLaw g l β haar
  let X := wilsonSlabRead haar β A F
  let Y := wilsonSlabRead haar β B F
  have hx : Continuous X := wilsonSlabRead_continuous haar β A hf
  have hy : Continuous Y := wilsonSlabRead_continuous haar β B hf
  have ht : DependsOn Y (↑A : Set (Site l × Axis))ᶜ :=
    fun {_ _} eq => slabRead_outside haar β B F fun i hi => eq i fun ha => hi (hab ha)
  have pairing : (∫ U, X U * Y U ∂μ) = ∫ U, Y U ^ 2 ∂μ := by
    simp only [pow_two]
    exact (slabRead_pairing haar β A hf hy ht).symm.trans
      (slabRead_pairing haar β B hf hy (slabRead_outside haar β B F))
  have hi {v : Configuration g l → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : Integrable (fun U => X U ^ 2) μ := hi (hx.pow 2)
  have b : Integrable (fun U => Y U ^ 2) μ := hi (hy.pow 2)
  have c : Integrable (fun U => 2 * (X U * Y U)) μ := hi ((hx.mul hy).const_mul _)
  have e (U) : (X U - Y U)^2 = (X U ^ 2 - 2 * (X U * Y U)) + Y U ^ 2 := by ring
  have add := integral_add (a.sub c) b
  simp only [Pi.sub_apply] at add
  change (∫ U, (X U - Y U)^2 ∂μ) = (∫ U, X U ^ 2 ∂μ) - ∫ U, Y U ^ 2 ∂μ
  simp_rw [e]
  rw [add,integral_sub a c,integral_const_mul,pairing]
  ring

theorem nested_variance (A : ℕ → LinkSet l) (start : A 0 = ∅) (inc : Monotone A)
    {F : Configuration g l → ℝ} (hf : Continuous F) (n : ℕ) :
    (∫ U, F U ^ 2 ∂wilsonLaw g l β haar) =
      survivingSquare haar β (A n) F +
        ∑ j ∈ Finset.range n, layerSquare haar β (A j) (A (j+1)) F := by
  have e (j) := layerSquare_exact haar β (inc (Nat.le_succ j)) hf
  simp_rw [e]
  rw [Finset.sum_range_sub' (fun j => survivingSquare haar β (A j) F),add_sub_cancel,start]
  simp only [survivingSquare,slabRead_empty]


variable [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h)

private theorem pz_outside_after {e : Site l × Axis} (hp : PZ h e) :
    e ∉ traceSlabAfter l h := by
  simp only [traceSlabAfter,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold PZ linkPosS linkPlaneS at hp
  split_ifs <;> rcases hp with (⟨_,_,_⟩ | ⟨_,_⟩) | ⟨_,_⟩ <;> first | contradiction | omega

include hl hh in
private theorem pz_mirror_outside_before {e : Site l × Axis} (hp : PZ h e) :
    reflLinkS e ∉ traceSlabBefore l h := by
  simp only [traceSlabBefore,Finset.mem_filter,Finset.mem_univ,true_and,reflLinkS_snd]
  obtain ⟨a,b,c⟩ := reflLinkS_time_rel hl (by omega) e
  rcases hp with (⟨he,h₀,h₁⟩ | ⟨he,h₁⟩) | hp
  · rw [if_neg he]
    have := c he h₀.ne'
    omega
  · rw [if_pos he]
    have := a he
    omega
  · rw [reflLinkS_plane hl hp,if_neg hp.1]
    rcases hp.2 with ha|ha <;> omega

include hl hh in
/-- For a reflected pair the surviving square is the correlation itself.
Only the original Wilson law and the two exact boundary planes enter. -/
theorem reflected_surviving_square {F : Configuration g l → ℝ} (hf : Continuous F)
    (loc : ∀ U V : Configuration g l, (∀ e, PZ h e → U e = V e) → F U = F V) :
    survivingSquare haar β (traceSlabBefore l h) F =
      ∫ U, F U * F (reflConf U) ∂wilsonLaw g l β haar := by
  let A := traceSlabBefore l h
  let B := traceSlabAfter l h
  let P := wilsonSlabRead haar β A F
  let μ := wilsonLaw g l β haar
  have pc : Continuous P := wilsonSlabRead_continuous haar β A hf
  have ext : DependsOn F (↑B : Set (Site l × Axis))ᶜ :=
    fun {_ _} eq => loc _ _ fun _ hp => eq _ (pz_outside_after hp)
  have mirror : DependsOn (fun U => F (reflConf U)) (↑A : Set (Site l × Axis))ᶜ := by
    intro U V eq
    apply loc
    intro e hp
    unfold reflConf
    rw [eq _ (pz_mirror_outside_before hl hh hp)]
  have plane : DependsOn P (↑(A ∪ B) : Set (Site l × Axis))ᶜ :=
    wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h)
      (traceSlabs_separated (by omega)) hf ext
  have fixed (U : Configuration g l) : P (reflConf U) = P U := by
    apply plane
    intro e he
    have hp : linkPlaneS h e := by
      have hh' : e ∈ Finset.univ \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩
      rw [show Finset.univ \ (A ∪ B) = tracePlaneLinks l h from traceSlabs_exterior h] at hh'
      exact (Finset.mem_filter.mp hh').2
    simp only [reflConf,reflLinkS_plane hl hp,orientAxis,if_neg hp.1]
  have hrefl : μ.map reflConf = μ := wilsonLaw_map_reflConf hl (by omega) haar
  have e : (∫ U, P U * F (reflConf U) ∂μ) = ∫ U, F U * P U ∂μ := by
    have hc : Continuous (fun U => F U * P U) := hf.mul pc
    have eq := integral_map (μ := μ) reflConf_continuous.measurable.aemeasurable hc.aestronglyMeasurable
    rw [hrefl] at eq
    refine Eq.trans ?_ eq.symm
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [fixed,mul_comm]
  rw [slabRead_pairing haar β A hf (hg := (show Continuous (fun U => F (reflConf U)) from
    hf.comp reflConf_continuous)) mirror]
  change (∫ U, P U ^ 2 ∂μ) = ∫ U, P U * F (reflConf U) ∂μ
  rw [e,slabRead_pairing haar β A hf pc (slabRead_outside haar β A F)]
  simp only [pow_two,P,μ]

include hl hh in
theorem slabProfile_surviving_square (w : SlabWeight l) {t : ZMod l.val} (ht : t.val < h) :
    let μ := wilsonLaw g l β haar
    weightedSlabCorr w μ (2*t+1) =
      survivingSquare haar β (traceSlabBefore l h) (weightedSlabRead w μ t) := by
  let μ := wilsonLaw g l β haar
  have loc (U V : Configuration g l) (same : ∀ e, PZ h e → U e = V e) :
      weightedSlabRead w μ t U = weightedSlabRead w μ t V := by
    have a : posPartS (h := h) U = posPartS V := funext fun e => same _ (Or.inl e.2)
    have b : planePart (h := h) U = planePart V := funext fun e => same _ (Or.inr e.2)
    unfold weightedSlabRead
    rw [← (slab_site_reads hl hh w ht U).1, ← (slab_site_reads hl hh w ht V).1,a,b]
  dsimp only
  rw [reflected_surviving_square haar β hl hh (weightedSlabRead_continuous w _ t) loc]
  simp_rw [weightedSlabRead_refl hl hh]
  rw [weightedSlabCorr_pair,show t-(-1-t) = 2*t+1 by ring]


/-- Integrate complete layers of the positive interior in order of the
base time of the link. The tangential links on the cuts are never removed. -/
def interiorLayers (l : ℕ+) (h j : ℕ) :=
  (traceSlabBefore l h).filter fun e => siteTime e.1 < j

theorem interiorLayers_mono (l : ℕ+) (h : ℕ) : Monotone (interiorLayers l h) := by
  intro i j hij e he
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hp,lt_of_lt_of_le ht hij⟩

theorem interiorLayers_full (l : ℕ+) (h : ℕ) :
    interiorLayers l h h = traceSlabBefore l h := by
  apply Finset.filter_true_of_mem
  intro e he
  by_cases hax : e.2 = timeAxis <;> simp [traceSlabBefore,hax] at he <;> tauto

include hl hh in
theorem slab_loss_identity (w : SlabWeight l) {t : ZMod l.val} (ht : t.val < h) :
    let μ := wilsonLaw g l β haar
    weightedSlabCorr w μ 0 = weightedSlabCorr w μ (2*t+1) +
      ∑ j ∈ Finset.range h, layerSquare haar β (interiorLayers l h j)
        (interiorLayers l h (j+1)) (weightedSlabRead w μ t) := by
  let μ := wilsonLaw g l β haar
  have eq := nested_variance haar β (interiorLayers l h) (by simp [interiorLayers])
    (interiorLayers_mono l h) (weightedSlabRead_continuous w μ t) h
  have start : (∫ U, weightedSlabRead w μ t U ^ 2 ∂μ) = weightedSlabCorr w μ 0 := by
    have e := weightedSlabCorr_pair w (β := β) haar t t
    rw [sub_self] at e
    simp only [pow_two]
    exact e
  have last : weightedSlabCorr w μ (2*t+1) =
      survivingSquare haar β (traceSlabBefore l h) (weightedSlabRead w μ t) :=
    slabProfile_surviving_square haar β hl hh w ht
  rw [interiorLayers_full,← last] at eq
  exact start.symm.trans eq

/-- Native renormalized contact strength is the sum of the correlation
at odd separation and the squared losses of every integrated layer. -/
theorem cellMoment_loss_identity (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (he : (C.period p * C.denominator N).val = 2*h) (hh' : 2 ≤ h)
    {t : ℕ} (ht : t < h) :
    let L := C.period p * C.denominator N
    let μ := wilsonLaw g L (C.beta N p) C.haar
    let w := tracePointWeight L (Z N)
    cellMomentProfile C Z N p 0 =
      cellMomentProfile C Z N p (2*t+1) + ∑ j ∈ Finset.range h,
        @layerSquare g L C.haar C.probability (C.beta N p) (interiorLayers L h j) (interiorLayers L h (j+1))
          (weightedSlabRead w μ t) := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let L := C.period p * C.denominator N
  have fit : (t : ZMod L.val).val < h := by
    have lt : t < L.val := ht.trans_le (he.symm ▸ (by omega : h ≤ 2*h))
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
    exact ht
  dsimp only
  rw [cellMomentProfile_eq]
  simp only [slabProfile,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact slab_loss_identity C.haar (C.beta N p) he hh' _ fit

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.nested_variance

#print axioms Foundations.Substitutions.WilsonTick.slabProfile_surviving_square

#print axioms Foundations.Substitutions.WilsonTick.cellMoment_loss_identity
