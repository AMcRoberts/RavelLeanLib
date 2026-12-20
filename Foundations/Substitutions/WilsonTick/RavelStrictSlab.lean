import Foundations.Substitutions.WilsonTick.RavelStrictPeak
import Foundations.Substitutions.WilsonTick.RavelContactTrace

/-! # Positive separated Wilson cell covariance from a spatial face -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h) {β : ℝ}

def spatialFace : Directions := ⟨(0,1),by decide⟩

private theorem face_share (U : Configuration g l) :
    plaqEnergy 0 spatialFace U / 16 ≤ cellEnergy 0 U := by
  let b : Corner := fun _ => false
  have hb : cellOffset (l := l) spatialFace b = 0 := by
    funext i
    simp [cellOffset,b]
  have hs (d : Directions) : 0 ≤ ∑ c : Corner, plaqEnergy (0 + cellOffset d c) d U :=
    Finset.sum_nonneg fun _ _ => plaqEnergy_nonneg _ _ _
  unfold cellEnergy
  apply le_trans _ (Finset.single_le_sum (fun d _ => div_nonneg (hs d) (by norm_num))
    (Finset.mem_univ spatialFace))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have e := Finset.single_le_sum (f := fun c : Corner => plaqEnergy (0 + cellOffset spatialFace c)
    spatialFace U) (fun _ _ => plaqEnergy_nonneg _ _ _) (Finset.mem_univ b)
  rwa [hb,zero_add] at e

include hl hh in
theorem peak_config_price (u : g.image) :
    ∃ z : PosLink (l := l) h → g.image, ∀ X : PosLink (l := l) h → g.image, feat X = feat z →
      holonomyEnergy u = plaqEnergy 0 spatialFace (recon X 1 1) := by
  let V : Configuration g l := editLink (0,0) u 1
  let z : PosLink (l := l) h → g.image := posPart V
  refine ⟨z,fun X he => ?_⟩
  have fix (x : Site l) (hx : siteTime x = 0) (i : Axis) (hi : i ≠ timeAxis) :
      recon X 1 1 (x,i) = V (x,i) := by
    rw [feat_plane hl hh he x hx i hi,
      recon_posLink (show linkPos h (x,i) from Or.inl ⟨hi,by simp [hx]; omega⟩)]
    rfl
  have zero : siteTime (0 : Site l) = 0 := by simp [siteTime]
  have f (i : Axis) (hi : i ≠ timeAxis) : siteTime ((0:Site l) + Pi.single i 1) = 0 :=
    (siteTime_add_space _ hi).trans zero
  have eq : plaquette (recon X 1 1) 0 0 1 = plaquette V 0 0 1 := by
    rw [plaquette,fix _ zero _ (by decide),fix _ (f _ (by decide)) _ (by decide),
      fix _ (f _ (by decide)) _ (by decide),fix _ zero _ (by decide)]
    rfl
  have val : plaquette V 0 0 1 = u := by
    have e := first_edit (l := l) (by omega) 0 spatialFace u 1
    simpa [spatialFace,show plaquette (1 : Configuration g l) 0 0 1 = 1 by simp [plaquette]] using e
  exact congrArg holonomyEnergy (eq.trans val).symm

omit [haar.IsHaarMeasure] in
private theorem zero_read (U : Configuration g l) :
    let μ := wilsonLaw g l β haar
    weightedSlabRead (tracePointWeight l 1) μ 0 U = centeredCell μ 0 U := by
  have h : OnSlice (tracePointSource l 1 0) 0 := by
    intro x hx
    have ne : x ≠ Pi.single timeAxis 0 := by
      rintro rfl
      simp at hx
    simp only [tracePointSource,if_neg ne]
  have e := centered_slice_source (β := β) haar h U
  unfold tracePointWeight
  simpa [tracePointSource] using e.symm

include hl hh in
theorem strict_cell_two (hb : 0 < β) (u : g.image)
    (small : (∫ U, cellEnergy 0 U ∂wilsonLaw g l β haar) < holonomyEnergy u / 16) :
    0 < slabProfile (tracePointWeight l 1) (wilsonLaw g l β haar) 2 := by
  let μ := wilsonLaw g l β haar
  let w := tracePointWeight l 1
  let F (X : PosLink (l := l) h → g.image) := centeredCell μ 0 (recon X 1 1)
  have cf : Continuous F := (centeredCell_continuous μ 0).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  have ht : (0 : ZMod l.val).val+1 < h := by simp; omega
  have a (U : Configuration g l) : F (posPart U) = weightedSlabRead w μ 0 U := by
    unfold F
    rw [← zero_read (β := β) haar]
    exact congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w ht U).1
  have b (U : Configuration g l) : F (mirPart U) = weightedSlabRead w μ (-2-0) U := by
    unfold F
    rw [← zero_read (β := β) haar]
    exact congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w ht U).2
  have eq (X Y : PosLink (l := l) h → g.image) (W : CrossLink (l := l) h → g.image) :
      F X = centeredCell μ 0 (recon X Y W) := by
    have e : posPart (h := h) (recon X Y W) = X := by
      funext i
      exact recon_posLink i.property
    have h' := a (recon X Y W)
    rw [e] at h'
    exact h'.trans (zero_read (β := β) haar _)
  have inv (W X) : F (gam W X) = F X := by
    rw [eq _ (gam 1 1) (W * 1⁻¹),recon_gauge hl hh W 1 X 1]
    unfold F centeredCell gaugeAct
    rw [cellEnergy_invariant]
  obtain ⟨z,hz⟩ := peak_config_price hl hh u
  have hpos := strict_reflection hl hh hb haar F cf inv z
    (fun X hx => sub_pos.mpr (small.trans_le (by rw [hz X hx]; exact face_share _)))
  simp_rw [a,b] at hpos
  have e := weightedSlabCorr_pair w (β := β) haar 0 (-2-0)
  rw [show (0:ZMod l.val)-(-2-0) = 2 by ring] at e
  simpa [slabProfile,μ,w] using hpos.trans_eq e

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.strict_cell_two
