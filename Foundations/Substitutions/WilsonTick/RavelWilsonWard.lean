import Foundations.Substitutions.WilsonTick.RavelWilsonResponse

/-! # Integration by parts for the finite Wilson law -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def linkFlow (e : Site l × Axis) (v : WilsonColor g) (t : ℝ) :=
  editLink e ((gaugeCore g).lieExp (t • v))

theorem linkFlow_zero (e : Site l × Axis) (v : WilsonColor g) (U : Configuration g l) :
    linkFlow e v 0 U = U := by
  have one : (gaugeCore g).lieExp 0 = 1 := (gaugeCore g).mat_injective (by simp)
  simp [linkFlow,editLink,one]
  exact one_mul (U e)

structure LinkDerivative (e : Site l × Axis) (v : WilsonColor g)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F D : Configuration g l → E) : Prop where
  value : Continuous F
  rate : Continuous D
  along (U) (t : ℝ) : HasDerivAt (fun s => F (linkFlow e v s U)) (D (linkFlow e v t U)) t

variable {e : Site l × Axis} {v : WilsonColor g}

theorem LinkDerivative.mul {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    {F D G H : Configuration g l → E} (f : LinkDerivative e v F D) (q : LinkDerivative e v G H) :
    LinkDerivative e v (fun U => F U * G U) (fun U => D U * G U + F U * H U) :=
  ⟨f.value.mul q.value,(f.rate.mul q.value).add (f.value.mul q.rate),
    fun U t => (f.along U t).mul (q.along U t)⟩

theorem LinkDerivative.starMat {F D : Configuration g l → (gaugeCore g).Mat}
    (f : LinkDerivative e v F D) :
    LinkDerivative e v (fun U => star (F U)) (fun U => star (D U)) :=
  ⟨f.value.star,f.rate.star,fun U t => (f.along U t).star⟩

def linkVelocity (e : Site l × Axis) (v : WilsonColor g) (i : Site l × Axis)
    (U : Configuration g l) : (gaugeCore g).Mat :=
  if i=e then (gaugeCore g).colorMat v * (gaugeCore g).mat (U i) else 0

theorem link_matrix_derivative (e : Site l × Axis) (v : WilsonColor g) (i : Site l × Axis) :
    LinkDerivative e v (fun U => (gaugeCore g).mat (U i)) (linkVelocity e v i) := by
  let G := gaugeCore g
  have hc : Continuous (fun U : Configuration g l => G.mat (U i)) :=
    G.continuous_mat.comp (continuous_apply i)
  refine ⟨hc,?_,?_⟩
  · unfold linkVelocity
    split_ifs
    · exact continuous_const.mul hc
    · exact continuous_const
  · intro U t
    by_cases h : i=e
    · subst i
      simp only [linkFlow,editLink,Function.update_self,linkVelocity,if_true]
      let z : G.El := U e
      have eq (s : ℝ) : G.mat (G.lieExp (s • v) * z) =
          NormedSpace.exp (s • G.colorMat v) * G.mat (U e) := by
        exact (G.mat_mul (G.lieExp (s • v)) (U e)).trans (by rw [G.mat_lieExp,map_smul])
      change HasDerivAt (fun s => G.mat (G.lieExp (s • v) * z))
        (G.colorMat v * G.mat (G.lieExp (t • v) * z)) t
      simp_rw [eq,← mul_assoc]
      exact (hasDerivAt_exp_smul_const' (G.colorMat v) t).mul_const (G.mat (U e))
    · simp only [linkFlow,editLink,Function.update_of_ne h,linkVelocity,h,if_false]
      exact hasDerivAt_const _ _

def faceVelocity (e : Site l × Axis) (v : WilsonColor g) (p : Site l × Directions)
    (U : Configuration g l) : (gaugeCore g).Mat :=
  let a := (p.1,p.2.val.1)
  let b := (p.1 + Pi.single p.2.val.1 1,p.2.val.2)
  let c := (p.1 + Pi.single p.2.val.2 1,p.2.val.1)
  let d := (p.1,p.2.val.2)
  let m := fun i => (gaugeCore g).mat (U i)
  let V := fun i => linkVelocity e v i U
  V a * (m b * (star (m c) * star (m d))) +
    m a * (V b * (star (m c) * star (m d)) +
      m b * (star (V c) * star (m d) + star (m c) * star (V d)))

theorem face_matrix_derivative (e : Site l × Axis) (v : WilsonColor g) (p : Site l × Directions) :
    LinkDerivative e v
      (fun U => (gaugeCore g).mat (plaquette U p.1 p.2.val.1 p.2.val.2))
      (faceVelocity e v p) := by
  let D := link_matrix_derivative e v
  exact (D (p.1,p.2.val.1)).mul ((D (p.1 + Pi.single p.2.val.1 1,p.2.val.2)).mul
    ((D (p.1 + Pi.single p.2.val.2 1,p.2.val.1)).starMat.mul (D (p.1,p.2.val.2)).starMat))

def faceForce (e : Site l × Axis) (v : WilsonColor g) (p : Site l × Directions)
    (U : Configuration g l) := -(faceVelocity e v p U).trace.re / ((g.n+1 : ℕ) : ℝ)

theorem face_energy_derivative (e : Site l × Axis) (v : WilsonColor g) (p : Site l × Directions) :
    LinkDerivative e v (plaqEnergy p.1 p.2) (faceForce e v p) := by
  have m := face_matrix_derivative e v p
  let T : (gaugeCore g).Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin (gaugeCore g).repDim) ℝ ℂ).toContinuousLinearMap
  refine ⟨plaqEnergy_continuous _ _,(T.continuous.comp m.rate).neg.div_const _,?_⟩
  intro U t
  have h := T.hasFDerivAt.comp_hasDerivAt t (m.along U t)
  have a := (h.div_const ((g.n+1 : ℕ) : ℝ)).const_sub 1
  rw [← neg_div] at a
  exact a

def wilsonForce (e : Site l × Axis) (v : WilsonColor g) (U : Configuration g l) :=
  ∑ p ∈ incidentFaces e, faceForce e v p U

theorem wilsonForce_derivative (e : Site l × Axis) (v : WilsonColor g) :
    LinkDerivative e v wilsonEnergy (wilsonForce e v) := by
  refine ⟨wilsonEnergy_continuous,continuous_finsetSum _ (fun p _ =>
    (face_energy_derivative e v p).rate),?_⟩
  intro U t
  have each (p : Site l × Directions) : HasDerivAt
      (fun s => plaqEnergy p.1 p.2 (linkFlow e v s U) - plaqEnergy p.1 p.2 U)
      (faceForce e v p (linkFlow e v t U)) t :=
    ((face_energy_derivative e v p).along U t).sub_const _
  have h := HasDerivAt.sum (u := incidentFaces e) (fun p _ => each p)
  have eq (s : ℝ) : wilsonEnergy (linkFlow e v s U) =
      (∑ p ∈ incidentFaces e, (plaqEnergy p.1 p.2 (linkFlow e v s U) - plaqEnergy p.1 p.2 U)) +
        wilsonEnergy U := by
    exact (sub_eq_iff_eq_add.mp (linkActionChange_eq e ((gaugeCore g).lieExp (s • v)) U).symm)
  simp_rw [eq]
  simpa only [Finset.sum_apply,wilsonForce] using h.add_const (wilsonEnergy U)


variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

private theorem prior_integration_by_parts {F D : Configuration g l → ℝ}
    (h : LinkDerivative e v F D) :
    (∫ U, D U ∂(Measure.pi fun _ : Site l × Axis => haar)) = 0 := by
  let μ := Measure.pi fun _ : Site l × Axis => haar
  let f (t : ℝ) (U : Configuration g l) := F (linkFlow e v t U)
  let d (t : ℝ) (U : Configuration g l) := D (linkFlow e v t U)
  have cf (t) : Continuous (f t) := h.value.comp (editLink_continuous _ _)
  have cd (t) : Continuous (d t) := h.rate.comp (editLink_continuous _ _)
  have fixed (t) : (∫ U, f t U ∂μ) = ∫ U, F U ∂μ := by
    have mp := editLink_preserves haar e ((gaugeCore g).lieExp (t • v))
    have eq := integral_map (μ := μ) mp.measurable.aemeasurable h.value.aestronglyMeasurable
    rw [mp.map_eq] at eq
    exact eq.symm
  obtain ⟨B,hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ h.rate.continuousOn
  have hd : HasDerivAt (fun t => ∫ U, f t U ∂μ) (∫ U, d 0 U ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := d)
      (bound := fun _ => B) (Filter.univ_mem : Set.univ ∈ 𝓝 (0:ℝ))
      (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
      ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cd 0).aestronglyMeasurable
      (Eventually.of_forall fun U t _ => hB (linkFlow e v t U) trivial)
      (integrable_const _) (Eventually.of_forall fun U t _ => h.along U t)).2
  simp_rw [fixed] at hd
  have eq := hd.unique (hasDerivAt_const _ _)
  simpa only [d,linkFlow_zero,μ] using eq

/-- Schwinger–Dyson identity for a single physical color variation. -/
theorem wilson_ward (β : ℝ) {F D : Configuration g l → ℝ} (h : LinkDerivative e v F D) :
    (∫ U, D U ∂wilsonLaw g l β haar) =
      β * ∫ U, wilsonForce e v U * F U ∂wilsonLaw g l β haar := by
  let μ := Measure.pi fun _ : Site l × Axis => haar
  let S := (wilsonEnergy : Configuration g l → ℝ)
  let V := wilsonForce e v
  let W (U : Configuration g l) := Real.exp (-β * S U) / wilsonPartition l β haar
  have ds : LinkDerivative e v S V := wilsonForce_derivative e v
  have dw : LinkDerivative e v W (fun U => -β * V U * W U) := by
    have cw : Continuous W := (Real.continuous_exp.comp (ds.value.const_mul _)).div_const _
    refine ⟨cw,(ds.rate.const_mul _).mul cw,fun U t => ?_⟩
    have dh := ((ds.along U t).const_mul (-β)).exp.div_const (wilsonPartition l β haar)
    unfold W
    convert dh using 1 <;> first | rfl | ring
  have hz := prior_integration_by_parts haar (dw.mul h)
  have eq (U) : -β * V U * W U * F U + W U * D U =
      W U * D U - β * (W U * (V U * F U)) := by ring
  simp_rw [eq] at hz
  have hi : Integrable (fun U => W U * D U) μ :=
    (dw.value.mul h.rate).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => β * (W U * (V U * F U))) μ :=
    ((dw.value.mul (ds.rate.mul h.value)).const_mul β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi hj,integral_const_mul] at hz
  rw [integral_wilsonLaw,integral_wilsonLaw]
  exact sub_eq_zero.mp hz


theorem linkDerivative_away {F : Configuration g l → ℝ} (hc : Continuous F)
    (fixed : ∀ u U, F (editLink e u U) = F U) :
    LinkDerivative e v F (fun _ => 0) := by
  refine ⟨hc,continuous_const,fun U t => ?_⟩
  have eq (s : ℝ) : F (linkFlow e v s U) = F U := fixed _ _
  simp_rw [eq]
  exact hasDerivAt_const _ _

theorem force_remote_cell (β : ℝ) (e : Site l × Axis) (v : WilsonColor g)
    (x : Site l) (hx : e ∉ cellLinks x) :
    let μ := wilsonLaw g l β haar
    β * (∫ U, wilsonForce e v U * centeredCell μ x U ∂μ) = 0 := by
  let μ := wilsonLaw g l β haar
  have h : LinkDerivative e v (centeredCell μ x) (fun _ => 0) :=
    linkDerivative_away (centeredCell_continuous _ _) (fun u U => by
      unfold centeredCell
      rw [cellEnergy_edit_away hx])
  exact (wilson_ward haar β h).symm.trans (by simp)

/-- The derivative on a plaquette beginning at the varied link. -/
theorem contact_matrix_derivative (hl : 2 ≤ l.val) (x : Site l) (d : Directions)
    (v : WilsonColor g) :
    LinkDerivative (x,d.val.1) v
      (fun U => (gaugeCore g).mat (plaquette U x d.val.1 d.val.2))
      (fun U => (gaugeCore g).colorMat v * (gaugeCore g).mat (plaquette U x d.val.1 d.val.2)) := by
  have ne : x + Pi.single d.val.2 1 ≠ x := by
    have : Fact (1 < l.val) := ⟨hl⟩
    intro eq
    have e := congrFun (add_left_cancel (eq.trans (add_zero x).symm)) d.val.2
    simp at e
  have hd := (ne_of_lt d.property).symm
  have eq : faceVelocity (x,d.val.1) v (x,d) =
      fun U => (gaugeCore g).colorMat v * (gaugeCore g).mat (plaquette U x d.val.1 d.val.2) := by
    funext U
    simp only [faceVelocity,linkVelocity,Prod.mk.injEq,ne,hd,if_true,if_false,and_false,false_and,
      star_zero,zero_mul,mul_zero,add_zero,mul_assoc]
    rfl
  rw [← eq]
  exact face_matrix_derivative (x,d.val.1) v (x,d)

theorem faceForce_first (hl : 2 ≤ l.val) (x : Site l) (d : Directions) (v : WilsonColor g)
    (U : Configuration g l) :
    faceForce (x,d.val.1) v (x,d) U =
      -((gaugeCore g).colorMat v * (gaugeCore g).mat (plaquette U x d.val.1 d.val.2)).trace.re /
        ((g.n+1 : ℕ) : ℝ) := by
  have he := ((face_matrix_derivative (x,d.val.1) v (x,d)).along U 0).unique
    ((contact_matrix_derivative hl x d v).along U 0)
  simp only [linkFlow_zero] at he
  unfold faceForce
  rw [he]

def faceContact (x : Site l) (d : Directions) (v w : WilsonColor g) (U : Configuration g l) :=
  -((gaugeCore g).colorMat w * ((gaugeCore g).colorMat v *
    (gaugeCore g).mat (plaquette U x d.val.1 d.val.2))).trace.re / ((g.n+1 : ℕ) : ℝ)

theorem contact_force_derivative (hl : 2 ≤ l.val) (x : Site l) (d : Directions)
    (v w : WilsonColor g) :
    LinkDerivative (x,d.val.1) v (faceForce (x,d.val.1) w (x,d)) (faceContact x d v w) := by
  let T : (gaugeCore g).Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin (gaugeCore g).repDim) ℝ ℂ).toContinuousLinearMap
  have h := contact_matrix_derivative hl x d v
  refine ⟨(face_energy_derivative _ _ _).rate,?_,?_⟩
  · exact (T.continuous.comp (h.rate.const_mul ((gaugeCore g).colorMat w))).neg.div_const _
  · intro U t
    simp_rw [faceForce_first hl]
    have dh := T.hasFDerivAt.comp_hasDerivAt t ((h.along U t).const_mul ((gaugeCore g).colorMat w))
    exact dh.neg.div_const _

theorem wilson_contact_identity (hl : 2 ≤ l.val) (β : ℝ) (x : Site l) (d : Directions)
    (v w : WilsonColor g) :
    let μ := wilsonLaw g l β haar
    β * (∫ U, wilsonForce (x,d.val.1) v U * faceForce (x,d.val.1) w (x,d) U ∂μ) =
      ∫ U, faceContact x d v w U ∂μ :=
  (wilson_ward haar β (contact_force_derivative hl x d v w)).symm

theorem contact_at_identity (x : Site l) (d : Directions) (v w : WilsonColor g)
    (U : Configuration g l) (flat : plaquette U x d.val.1 d.val.2 = 1) :
    faceContact x d v w U = inner ℝ w v := by
  let G := gaugeCore g
  unfold faceContact
  rw [flat]
  have e : G.mat 1 = 1 := G.mat_one
  change -(G.colorMat w * (G.colorMat v * G.mat 1)).trace.re / (G.repDim : ℝ) = _
  rw [e,mul_one,G.trace_color]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast G.dimPos.ne')


section Contact
attribute [local instance] YM.Gauge.frobInner

/-- The contact error on the diagonal is a squared matrix deviation. -/
theorem contact_loss_exact (x : Site l) (d : Directions) (v : WilsonColor g)
    (U : Configuration g l) :
    let G := gaugeCore g
    let A := G.mat (plaquette U x d.val.1 d.val.2)
    2 * (G.repDim : ℝ) * (‖v‖^2 - faceContact x d v v U) =
      ‖G.colorMat v * (A - 1)‖^2 := by
  let G := gaugeCore g
  let P : G.El := plaquette U x d.val.1 d.val.2
  let A := G.mat P
  let X := G.colorMat v
  have hp : (G.repDim : ℝ) ≠ 0 := by exact_mod_cast G.dimPos.ne'
  have hn : ‖X * A‖ = ‖X‖ := YM.Gauge.frob_mul_eq X A (G.mat_mul_star P)
  have e : inner ℝ (X * A) X = (G.repDim : ℝ) * faceContact x d v v U := by
    change (X * A * star X).trace.re = (G.repDim : ℝ) *
      (-(X * (X * A)).trace.re / (G.repDim : ℝ))
    rw [show star X = -X from G.colorMat_skew v, mul_neg, Matrix.trace_neg, Complex.neg_re,
      Matrix.trace_mul_comm (X * A), mul_div_cancel₀ _ hp]
  change 2 * (G.repDim : ℝ) * (‖v‖^2 - faceContact x d v v U) = ‖X * (A-1)‖^2
  rw [mul_sub X,mul_one,norm_sub_sq_real,hn,e,show ‖X‖ = G.colorScale * ‖v‖ from G.colorMat_norm v,
    mul_pow,G.colorScale_sq]
  ring

theorem contact_loss_bound (x : Site l) (d : Directions) (v : WilsonColor g)
    (U : Configuration g l) :
    0 ≤ ‖v‖^2 - faceContact x d v v U ∧
    ‖v‖^2 - faceContact x d v v U ≤ ((g.n+1 : ℕ) : ℝ) * ‖v‖^2 * plaqEnergy x d U := by
  let G := gaugeCore g
  let P : G.El := plaquette U x d.val.1 d.val.2
  have hp : 0 < (G.repDim : ℝ) := by exact_mod_cast G.dimPos
  have eq := contact_loss_exact x d v U
  dsimp only at eq
  have p : 0 < 2 * (G.repDim : ℝ) := by positivity
  have norm : ‖G.mat P - 1‖ ^ 2 = 2 * (G.repDim : ℝ) * plaqEnergy x d U := by
    have ch := G.chord_price P
    change (‖G.mat P-1‖ / Real.sqrt G.repDim)^2 = 2 * plaqEnergy x d U at ch
    rw [div_pow, Real.sq_sqrt hp.le] at ch
    exact ((div_eq_iff hp.ne').mp ch).trans (by ring)
  refine ⟨nonneg_of_mul_nonneg_right (eq.ge.trans' (sq_nonneg _)) p,?_⟩
  apply le_of_mul_le_mul_left _ p
  refine eq.trans_le ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul (G.colorMat v) (G.mat P - 1)) 2).trans
  rw [mul_pow, norm,G.colorMat_norm,mul_pow,G.colorScale_sq]
  change _ ≤ 2 * (G.repDim : ℝ) * ((G.repDim : ℝ) * ‖v‖^2 * plaqEnergy x d U)
  exact le_of_eq (by ring)

end Contact

/-- The Ward contact converges uniformly to the color metric with
inverse-coupling error, directly in the full finite-volume measure. -/
theorem wilson_contact_scale (g : GaugeGroup) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) →
      ∀ (x : Site l) (d : Directions) (v : WilsonColor g),
        let μ := wilsonLaw g l β ν
        let E := ‖v‖^2 - β * (∫ U, wilsonForce (x,d.val.1) v U * faceForce (x,d.val.1) v (x,d) U ∂μ)
        0 ≤ E ∧ β * E ≤ K * ‖v‖^2 := by
  obtain ⟨D,_,hm⟩ := wilson_plaquette_inverse_coupling_moments g ν
  let m : ℝ := (g.n+1 : ℕ)
  have hp : 0 < m := by unfold m; positivity
  refine ⟨2 * m * Real.exp D,by positivity,fun l h hl hh β hb hL x d v => ?_⟩
  let μ := wilsonLaw g l β ν
  let err (U : Configuration g l) := ‖v‖^2 - faceContact x d v v U
  have len : 2 ≤ l.val := by omega
  have hc := (contact_force_derivative len x d v v).rate
  have hi : Integrable (faceContact x d v v) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ‖v‖^2 - β * (∫ U, wilsonForce (x,d.val.1) v U * faceForce (x,d.val.1) v (x,d) U ∂μ) =
      ∫ U, err U ∂μ := by
    have eq := wilson_contact_identity ν len β x d v v
    unfold err
    rw [integral_sub (integrable_const _) hi,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact congrArg (‖v‖^2 - ·) eq
  dsimp only
  rw [he]
  refine ⟨integral_nonneg fun U => (contact_loss_bound x d v U).1,?_⟩
  have hi' : Integrable (fun U => m * ‖v‖^2 * plaqEnergy x d U) μ :=
    ((plaqEnergy_continuous _ _).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b : (∫ U, err U ∂μ) ≤ ∫ U, m * ‖v‖^2 * plaqEnergy x d U ∂μ :=
    integral_mono ((integrable_const _).sub hi) hi' (fun U => (contact_loss_bound x d v U).2)
  rw [integral_const_mul] at b
  have one := hm l h hl hh β hb hL x d 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,integral_const_mul] at one
  calc
    _ ≤ β * (m * ‖v‖^2 * ∫ U, plaqEnergy x d U ∂μ) := mul_le_mul_of_nonneg_left b (by linarith)
    _ = 2*m * (β/2 * ∫ U, plaqEnergy x d U ∂μ) * ‖v‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one (by positivity)) (sq_nonneg _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilsonForce_derivative

#print axioms Foundations.Substitutions.WilsonTick.wilson_ward

#print axioms Foundations.Substitutions.WilsonTick.wilson_contact_identity
#print axioms Foundations.Substitutions.WilsonTick.force_remote_cell

#print axioms Foundations.Substitutions.WilsonTick.wilson_contact_scale
