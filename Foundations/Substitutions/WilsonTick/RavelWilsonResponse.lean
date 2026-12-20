import Foundations.Substitutions.WilsonTick.RavelTraceBoundary
import Foundations.Substitutions.WilsonTick.RavelColorScale

/-! # Exact finite Wilson variations and separated contacts -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

def editLink (e : Site l × Axis) (u : g.image) (U : Configuration g l) : Configuration g l :=
  Function.update U e (u * U e)

theorem editLink_continuous (e : Site l × Axis) (u : g.image) :
    Continuous (editLink e u) := by
  apply continuous_pi
  intro i
  by_cases hi : i = e
  · subst i
    simp only [editLink,Function.update_self]
    exact continuous_const.mul (continuous_apply _)
  · simp only [editLink,Function.update_of_ne hi]
    exact continuous_apply _

theorem editLink_inverse (e : Site l × Axis) (u : g.image) (U : Configuration g l) :
    editLink e u⁻¹ (editLink e u U) = U := by
  simp [editLink]

def incidentFaces (e : Site l × Axis) : Finset (Site l × Directions) :=
  Finset.univ.filter fun p => e ∈ tracePlaquetteLinks p

def linkActionChange (e : Site l × Axis) (u : g.image) (U : Configuration g l) :=
  ∑ p ∈ incidentFaces e, (plaqEnergy p.1 p.2 (editLink e u U) - plaqEnergy p.1 p.2 U)

theorem linkActionChange_eq (e : Site l × Axis) (u : g.image) (U : Configuration g l) :
    linkActionChange e u U = wilsonEnergy (editLink e u U) - wilsonEnergy U := by
  rw [wilsonEnergy_eq_sum,wilsonEnergy_eq_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p hp he
  apply sub_eq_zero.mpr
  apply plaqEnergy_depends_on_links p
  intro i hi
  have ne : i ≠ e := fun eq => he (Finset.mem_filter.mpr ⟨hp,eq ▸ hi⟩)
  exact Function.update_of_ne ne _ _

def linkRatio (β : ℝ) (e : Site l × Axis) (u : g.image) (U : Configuration g l) :=
  Real.exp (-β * linkActionChange e u U)

theorem linkRatio_continuous (β : ℝ) (e : Site l × Axis) (u : g.image) :
    Continuous (linkRatio β e u) := by
  unfold linkRatio
  simp_rw [linkActionChange_eq]
  exact Real.continuous_exp.comp (((wilsonEnergy_continuous.comp
    (editLink_continuous e u)).sub wilsonEnergy_continuous).const_mul _)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

omit [IsProbabilityMeasure haar] in
theorem editLink_preserves (e : Site l × Axis) (u : g.image) :
    MeasurePreserving (editLink e u) (Measure.pi fun _ => haar) (Measure.pi fun _ => haar) := by
  let m (i : Site l × Axis) := if i = e then u else 1
  have eq : editLink e u = (fun U : Configuration g l => fun i => m i * U i) := by
    funext U i
    by_cases h : i = e
    · subst i; simp [editLink,m]
    · simp [editLink,m,h]
  rw [eq]
  exact measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ => haar)
    (f := fun i v => m i * v) fun i => measurePreserving_mul_left haar (m i)

/-- The finite change of variables with the action ratio localized to the
precise incident faces. -/
theorem link_response (β : ℝ) (e : Site l × Axis) (u : g.image)
    {F : Configuration g l → ℝ} (hc : Continuous F) :
    (∫ U, linkRatio β e u U * F U ∂wilsonLaw g l β haar) =
      ∫ U, F (editLink e u⁻¹ U) ∂wilsonLaw g l β haar := by
  let f (U : Configuration g l) :=
    Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * F (editLink e u⁻¹ U)
  have hf : Continuous f :=
    ((Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)).div_const _).mul
      (hc.comp (editLink_continuous e _))
  have mp := editLink_preserves haar e u
  have h := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar)
    mp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [mp.map_eq] at h
  rw [integral_wilsonLaw,integral_wilsonLaw]
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [f,linkRatio]
  rw [linkActionChange_eq,editLink_inverse,mul_sub,Real.exp_sub]
  have hp := Real.exp_pos (-β * wilsonEnergy U)
  field_simp

def linkScore (β : ℝ) (e : Site l × Axis) (u : g.image) (U : Configuration g l) :=
  linkRatio β e u U - 1

theorem linkScore_continuous (β : ℝ) (e : Site l × Axis) (u : g.image) :
    Continuous (linkScore β e u) := (linkRatio_continuous β e u).sub continuous_const

theorem linkScore_response (β : ℝ) (e : Site l × Axis) (u : g.image)
    {F : Configuration g l → ℝ} (hc : Continuous F) :
    (∫ U, linkScore β e u U * F U ∂wilsonLaw g l β haar) =
      (∫ U, F (editLink e u⁻¹ U) ∂wilsonLaw g l β haar) -
      (∫ U, F U ∂wilsonLaw g l β haar) := by
  unfold linkScore
  simp only [sub_mul,one_mul]
  rw [integral_sub,link_response haar β e u hc]
  · exact ((linkRatio_continuous β e u).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem linkScore_mean_zero (β : ℝ) (e : Site l × Axis) (u : g.image) :
    (∫ U, linkScore β e u U ∂wilsonLaw g l β haar) = 0 := by
  simpa using linkScore_response haar β e u (F := fun _ => 1) continuous_const


/-- Mixed action increment supported on the intersection of the incident
face sets. The inverse first edit is the change of variables in the law. -/
def sharedFaceChange (e f : Site l × Axis) (u v : g.image) (U : Configuration g l) :=
  ∑ p ∈ incidentFaces e ∩ incidentFaces f,
    ((plaqEnergy p.1 p.2 (editLink f v (editLink e u⁻¹ U)) -
      plaqEnergy p.1 p.2 (editLink e u⁻¹ U)) -
     (plaqEnergy p.1 p.2 (editLink f v U) - plaqEnergy p.1 p.2 U))

theorem sharedFaceChange_eq (e f : Site l × Axis) (u v : g.image) (U : Configuration g l) :
    sharedFaceChange e f u v U =
      linkActionChange f v (editLink e u⁻¹ U) - linkActionChange f v U := by
  unfold sharedFaceChange linkActionChange
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_subset Finset.inter_subset_right fun p hp he => ?_
  have away (i : Site l × Axis) (hi : i ∈ tracePlaquetteLinks p) : i ≠ e := by
    rintro rfl
    exact he (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hp⟩)
  have ne := away f (Finset.mem_filter.mp hp).2
  apply sub_eq_zero.mpr
  apply congrArg₂ (· - ·)
  · apply plaqEnergy_depends_on_links p
    intro i hi
    by_cases h : i = f
    · subst i; simp [editLink,ne]
    · simp [editLink,h,away i hi]
  · exact plaqEnergy_depends_on_links p fun i hi => Function.update_of_ne (away i hi) _ _

/-- Two finite variations interact exactly through the mixed Wilson action
of their common faces. This also covers repeated edits of a single link. -/
theorem linkScore_covariance (β : ℝ) (e f : Site l × Axis) (u v : g.image) :
    (∫ U, linkScore β e u U * linkScore β f v U ∂wilsonLaw g l β haar) =
      ∫ U, linkRatio β f v U * (Real.exp (-β * sharedFaceChange e f u v U) - 1)
        ∂wilsonLaw g l β haar := by
  let μ := wilsonLaw g l β haar
  have hi : Integrable (linkScore β f v) μ :=
    (linkScore_continuous _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => linkScore β f v (editLink e u⁻¹ U)) μ :=
    ((linkScore_continuous _ _ _).comp (editLink_continuous e u⁻¹)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [linkScore_response haar β e u (linkScore_continuous β f v),← integral_sub hj hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  dsimp only [linkScore,linkRatio]
  rw [sharedFaceChange_eq,mul_sub (-β),Real.exp_sub]
  have pos := Real.exp_pos (-β * linkActionChange f v U)
  field_simp
  ring

theorem linkScore_orthogonal (β : ℝ) (e f : Site l × Axis) (u v : g.image)
    (sep : Disjoint (incidentFaces e) (incidentFaces f)) :
    (∫ U, linkScore β e u U * linkScore β f v U ∂wilsonLaw g l β haar) = 0 := by
  rw [linkScore_covariance]
  simp [sharedFaceChange,Finset.disjoint_iff_inter_eq_empty.mp sep]

def cellLinks (x : Site l) :=
  Finset.univ.biUnion fun d : Directions => Finset.univ.biUnion fun b : Corner =>
    tracePlaquetteLinks (x + cellOffset d b,d)

theorem cellEnergy_edit_away {x : Site l} {e : Site l × Axis} (he : e ∉ cellLinks x)
    (u : g.image) (U : Configuration g l) : cellEnergy x (editLink e u U) = cellEnergy x U := by
  refine Finset.sum_congr rfl fun d _ => congrArg (· / 16) (Finset.sum_congr rfl fun b _ => ?_)
  apply plaqEnergy_depends_on_links (x + cellOffset d b,d)
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  exact he (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨b,Finset.mem_univ _,hi⟩⟩)

/-- The finite variation is orthogonal to every remote centered trace,
for the same Wilson law at every coupling. -/
theorem linkScore_cell_zero (β : ℝ) (e : Site l × Axis) (u : g.image) (x : Site l)
    (he : e ∉ cellLinks x) :
    let μ := wilsonLaw g l β haar
    (∫ U, linkScore β e u U * centeredCell μ x U ∂μ) = 0 := by
  dsimp only
  rw [linkScore_response haar β e u (centeredCell_continuous _ _)]
  simp only [centeredCell,cellEnergy_edit_away he,sub_self]

theorem real_pair_cs {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ U, f U * g U ∂μ)^2 ≤ (∫ U, f U ^ 2 ∂μ) * (∫ U, g U ^ 2 ∂μ) := by
  have hi {v : X → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos (t : ℝ) : 0 ≤ (∫ U, f U ^ 2 ∂μ) * (t*t) + (2*(∫ U, f U * g U ∂μ))*t +
      (∫ U, g U ^ 2 ∂μ) := by
    have h : 0 ≤ ∫ U, (f U * t + g U)^2 ∂μ := integral_nonneg fun U => sq_nonneg _
    have e (U) : (f U * t + g U)^2 = (f U ^ 2 * (t*t) + 2*(f U * g U)*t) + g U ^ 2 := by ring
    have i₁ : Integrable (fun U => f U ^ 2 * (t*t)) μ := hi ((hf.pow _).mul_const _)
    have i₂ : Integrable (fun U => 2*(f U * g U)*t) μ := hi (((hf.mul hg).const_mul _).mul_const _)
    have it := integral_add (i₁.add i₂) (hi (hg.pow 2))
    simp only [Pi.add_apply, Pi.pow_apply] at it
    simp_rw [e] at h
    rw [it,integral_add i₁ i₂,integral_mul_const,integral_mul_const,integral_const_mul] at h
    exact h
  have d := discrim_le_zero pos
  unfold discrim at d
  linarith

/-- Every multiple of the link response can be removed before applying
Cauchy–Schwarz. The removed direction has zero pairing with the remote
cell even when it has nonzero pairing with the source. -/
theorem cellPair_subtract_score (β : ℝ) (x y : Site l) (e : Site l × Axis)
    (u : g.image) (hy : e ∉ cellLinks y) (a : ℝ) :
    let μ := wilsonLaw g l β haar
    cellPair μ x y ^ 2 ≤
      (cellPair μ x x - 2*a*((∫ U, cellEnergy x (editLink e u⁻¹ U) ∂μ) -
        (∫ U, cellEnergy x U ∂μ)) + a^2 * ∫ U, linkScore β e u U ^ 2 ∂μ) *
        cellPair μ y y := by
  let μ := wilsonLaw g l β haar
  let X := centeredCell μ x
  let Y := centeredCell μ y
  let R := linkScore β e u
  have hx : Continuous X := centeredCell_continuous _ _
  have hY : Continuous Y := centeredCell_continuous _ _
  have hr : Continuous R := linkScore_continuous _ _ _
  have hi {v : Configuration g l → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cs := real_pair_cs μ (show Continuous (fun U => X U - a * R U) from
    hx.sub (hr.const_mul _)) hY
  have cross : ∫ U, (X U - a * R U) * Y U ∂μ = cellPair μ x y := by
    simp only [sub_mul,mul_assoc]
    have aux := integral_sub (hi (hx.mul hY)) (hi ((hr.mul hY).const_mul a))
    simp only [Pi.mul_apply] at aux
    rw [aux,integral_const_mul]
    have z : (∫ U, R U * Y U ∂μ) = 0 := linkScore_cell_zero haar β e u y hy
    rw [z,mul_zero,sub_zero]
    rfl
  have localTerm : (∫ U, R U * X U ∂μ) =
      (∫ U, cellEnergy x (editLink e u⁻¹ U) ∂μ) - (∫ U, cellEnergy x U ∂μ) := by
    have q := linkScore_response haar β e u hx
    have ic := cellEnergy_continuous (g := g) x
    unfold X centeredCell at q
    have aux : Integrable (fun U => cellEnergy x (editLink e u⁻¹ U)) (wilsonLaw g l β haar) :=
      hi (ic.comp (editLink_continuous e u⁻¹))
    rw [integral_sub aux (integrable_const _),
      integral_sub (hi ic) (integrable_const _),sub_sub_sub_cancel_right] at q
    exact q
  have diag : (∫ U, (X U - a * R U)^2 ∂μ) =
      cellPair μ x x - 2*a*((∫ U, cellEnergy x (editLink e u⁻¹ U) ∂μ) -
      (∫ U, cellEnergy x U ∂μ)) + a^2 * ∫ U, R U ^ 2 ∂μ := by
    have eq (U) : (X U - a * R U)^2 = (X U * X U - 2*a * (R U * X U)) + a^2 * R U^2 := by ring
    have i₁ : Integrable (fun U => X U * X U) μ := hi (hx.mul hx)
    have i₂ : Integrable (fun U => 2*a*(R U*X U)) μ := hi ((hr.mul hx).const_mul (2*a))
    have it := integral_add (i₁.sub i₂) (hi ((hr.pow 2).const_mul (a^2)))
    simp only [Pi.sub_apply,Pi.pow_apply] at it
    simp_rw [eq]
    rw [it,integral_sub i₁ i₂,integral_const_mul,integral_const_mul,localTerm]
    rfl
  rw [cross,diag] at cs
  have ey : (∫ U, Y U ^ 2 ∂μ) = cellPair μ y y := by simp only [pow_two]; rfl
  rw [ey] at cs
  exact cs


/-- The optimal single response subtraction is valid also for a zero
response, by totalized division. -/
theorem cellPair_projected_bound (β : ℝ) (x y : Site l) (e : Site l × Axis)
    (u : g.image) (hy : e ∉ cellLinks y) :
    let μ := wilsonLaw g l β haar
    let D := (∫ U, cellEnergy x (editLink e u⁻¹ U) ∂μ) - (∫ U, cellEnergy x U ∂μ)
    let V := ∫ U, linkScore β e u U ^ 2 ∂μ
    cellPair μ x y ^ 2 ≤ (cellPair μ x x - D ^ 2 / V) * cellPair μ y y := by
  intro μ D V
  have h : cellPair μ x y ^ 2 ≤
      (cellPair μ x x - 2*(D/V)*D + (D/V)^2 * V) * cellPair μ y y :=
    cellPair_subtract_score haar β x y e u hy (D/V)
  by_cases zero : V = 0
  · simpa [zero] using h
  · exact h.trans_eq (by field_simp; ring)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.linkScore_orthogonal

#print axioms Foundations.Substitutions.WilsonTick.linkScore_covariance
#print axioms Foundations.Substitutions.WilsonTick.linkScore_cell_zero

#print axioms Foundations.Substitutions.WilsonTick.cellPair_subtract_score

#print axioms Foundations.Substitutions.WilsonTick.cellPair_projected_bound
