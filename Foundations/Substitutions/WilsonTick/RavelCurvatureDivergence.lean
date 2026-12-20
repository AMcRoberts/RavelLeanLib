import Foundations.Substitutions.WilsonTick.RavelWilsonWard

/-! # The Wilson force is the oriented covariant divergence of curvature -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
open scoped Matrix.Norms.Frobenius
noncomputable section

section Algebra
attribute [local instance] YM.Gauge.frobInner

theorem curvature_trace (G : YM.Gauge) (v : G.Color) (P : G.El) :
    -(G.colorMat v * G.mat P).trace.re / (G.repDim : ℝ) = inner ℝ v (G.curvature P) := by
  have h := Submodule.starProjection_inner_eq_zero (G.mat P - 1) _ (G.colorMat_mem v)
  rw [← skew_projection,inner_sub_left] at h
  have e : inner ℝ (G.colorMat (G.curvature P)) (G.colorMat v) =
      (G.repDim : ℝ) * inner ℝ v (G.curvature P) := by
    rw [real_inner_comm]
    exact G.inner_frob_color _ _
  have tr : (G.colorMat v).trace.re = 0 := by
    have q : (G.colorMat v).trace.re = (star (G.colorMat v)).trace.re := by
      rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose]
      rfl
    rw [G.colorMat_skew, Matrix.trace_neg,Complex.neg_re] at q
    linarith
  rw [e] at h
  change ((G.mat P - 1) * star (G.colorMat v)).trace.re - _ = 0 at h
  rw [G.colorMat_skew,mul_neg,Matrix.trace_neg,Complex.neg_re,sub_mul,one_mul,Matrix.trace_sub,
    Complex.sub_re,tr,sub_zero,Matrix.trace_mul_comm] at h
  rw [div_eq_iff (by exact_mod_cast G.dimPos.ne' : (G.repDim : ℝ) ≠ 0),mul_comm (inner ℝ _ _)]
  exact sub_eq_zero.mp h

end Algebra

variable {g : GaugeGroup} {l : ℕ+}

def faceColor (p : Site l × Directions) (U : Configuration g l) : WilsonColor g :=
  (gaugeCore g).curvature (plaquette U p.1 p.2.val.1 p.2.val.2)

/-- Parallel transport to the outgoing edge at the opposite corner. -/
def backColor (p : Site l × Directions) (i : Axis) (U : Configuration g l) : WilsonColor g :=
  (gaugeCore g).adjoint (U (p.1,i))⁻¹ (faceColor p U)

def orientedFace (e : Site l × Axis) (p : Site l × Directions) (U : Configuration g l) :
    WilsonColor g :=
  let i := p.2.val.1
  let j := p.2.val.2
  (if (p.1,i) = e then faceColor p U else 0) +
  (if (p.1 + Pi.single i 1,j) = e then backColor p i U else 0) -
  (if (p.1 + Pi.single j 1,i) = e then backColor p j U else 0) -
  (if (p.1,j) = e then faceColor p U else 0)

private theorem back_trace (G : YM.Gauge) (v : G.Color) (a b c d : G.El) :
    -(G.mat a * (G.colorMat v * G.mat b * (star (G.mat c) * star (G.mat d)))).trace.re /
      (G.repDim : ℝ) =
    inner ℝ v (G.adjoint a⁻¹ (G.curvature (a * (b * (c⁻¹*d⁻¹))))) := by
  rw [← G.curvature_conjugate, inv_mul_cancel_left, ← curvature_trace]
  rw [Matrix.trace_mul_comm (G.mat a)]
  simp only [G.mat_mul,G.mat_inv,mul_assoc,star_star]

private theorem back_trace_neg (G : YM.Gauge) (v : G.Color) (a b c d : G.El) :
    -(G.mat a * (G.mat b * (star (G.colorMat v * G.mat c) * star (G.mat d)))).trace.re /
      (G.repDim : ℝ) =
    -inner ℝ v (G.adjoint d⁻¹ (G.curvature (a * (b * (c⁻¹*d⁻¹))))) := by
  rw [← G.curvature_conjugate,← curvature_trace]
  rw [show d⁻¹ * (a * (b * (c⁻¹*d⁻¹))) * (d⁻¹)⁻¹ = d⁻¹ * (a * (b * c⁻¹)) by group]
  simp only [star_mul,G.colorMat_skew,G.mat_mul,G.mat_inv,mul_neg,neg_mul,
    Matrix.trace_neg,Complex.neg_re,neg_neg,neg_div]
  conv_rhs => rw [← mul_assoc (G.colorMat v),Matrix.trace_mul_comm]
  simp only [mul_assoc]

private theorem last_trace (G : YM.Gauge) (v : G.Color) (a b c d : G.El) :
    -(G.mat a * (G.mat b * (star (G.mat c) * star (G.colorMat v * G.mat d)))).trace.re /
      (G.repDim : ℝ) =
    -inner ℝ v (G.curvature (a * (b * (c⁻¹*d⁻¹)))) := by
  rw [← curvature_trace,Matrix.trace_mul_comm (G.colorMat v)]
  simp only [star_mul,G.colorMat_skew,G.mat_mul,G.mat_inv,mul_neg,
    Matrix.trace_neg,Complex.neg_re,neg_neg,neg_div,mul_assoc]


private theorem force_sum (G : YM.Gauge) (v : G.Color) (a b c d : G.El)
    (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] :
    let P := a * (b * (c⁻¹*d⁻¹))
    let A := G.mat a
    let B := G.mat b
    let C := G.mat c
    let D := G.mat d
    let X := G.colorMat v;
    -((if p then X*A else 0) * (B * (star C * star D)) +
      A * ((if q then X*B else 0) * (star C * star D) +
        B * (star (if r then X*C else 0) * star D + star C * star (if s then X*D else 0)))).trace.re /
      (G.repDim : ℝ) =
      inner ℝ v ((if p then G.curvature P else 0) +
        (if q then G.adjoint a⁻¹ (G.curvature P) else 0) -
        (if r then G.adjoint d⁻¹ (G.curvature P) else 0) -
        (if s then G.curvature P else 0)) := by
  let T (Y : G.Mat) := -Y.trace.re / (G.repDim : ℝ)
  have split (Y Z : G.Mat) : T (Y+Z) = T Y + T Z := by
    simp only [T,Matrix.trace_add,Complex.add_re,neg_add,add_div]
  let P := a * (b * (c⁻¹*d⁻¹))
  have one : T ((if p then G.colorMat v * G.mat a else 0) *
      (G.mat b * (star (G.mat c) * star (G.mat d)))) =
      inner ℝ v (if p then G.curvature P else 0) := by
    by_cases hp : p
    · simp only [hp,if_true,T,mul_assoc]
      simpa only [P,G.mat_mul,G.mat_inv] using curvature_trace G v P
    · simp [hp,T]
  have two : T (G.mat a * ((if q then G.colorMat v * G.mat b else 0) *
      (star (G.mat c) * star (G.mat d)))) =
      inner ℝ v (if q then G.adjoint a⁻¹ (G.curvature P) else 0) := by
    by_cases hq : q
    · simp only [hq,if_true]; exact back_trace G v a b c d
    · simp [hq,T]
  have three : T (G.mat a * (G.mat b *
      (star (if r then G.colorMat v * G.mat c else 0) * star (G.mat d)))) =
      -inner ℝ v (if r then G.adjoint d⁻¹ (G.curvature P) else 0) := by
    by_cases hr : r
    · simp only [hr,if_true]; exact back_trace_neg G v a b c d
    · simp [hr,T]
  have four : T (G.mat a * (G.mat b * (star (G.mat c) *
      star (if s then G.colorMat v * G.mat d else 0)))) =
      -inner ℝ v (if s then G.curvature P else 0) := by
    by_cases hs : s
    · simp only [hs,if_true]; exact last_trace G v a b c d
    · simp [hs,T]
  dsimp only
  simp only [mul_add,inner_sub_right,inner_add_right]
  change T _ = _
  rw [split,split,split,one,two,three,four]
  ring

theorem faceForce_color (e : Site l × Axis) (p : Site l × Directions)
    (v : WilsonColor g) (U : Configuration g l) :
    faceForce e v p U = inner ℝ v (orientedFace e p U) :=
  force_sum (gaugeCore g) v (U (p.1,p.2.val.1)) (U (p.1+Pi.single p.2.val.1 1,p.2.val.2))
    (U (p.1+Pi.single p.2.val.2 1,p.2.val.1)) (U (p.1,p.2.val.2))
    ((p.1,p.2.val.1) = e) ((p.1+Pi.single p.2.val.1 1,p.2.val.2) = e)
    ((p.1+Pi.single p.2.val.2 1,p.2.val.1) = e) ((p.1,p.2.val.2) = e)

def curvatureDivergence (e : Site l × Axis) (U : Configuration g l) : WilsonColor g :=
  ∑ p ∈ incidentFaces e, orientedFace e p U

theorem wilsonForce_color (e : Site l × Axis) (v : WilsonColor g) (U : Configuration g l) :
    wilsonForce e v U = inner ℝ v (curvatureDivergence e U) := by
  simp only [wilsonForce,curvatureDivergence,inner_sum,faceForce_color]


def transportLinks (x : Site l) : List Axis → Finset (Site l × Axis)
  | [] => ∅
  | i :: p => insert (x,i) (transportLinks (x + Pi.single i 1) p)

theorem transport_away (x : Site l) (p : List Axis) (e : Site l × Axis)
    (away : e ∉ transportLinks x p) (u : g.image) (U : Configuration g l) :
    orderedTransport (editLink e u U) x p = orderedTransport U x p := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    simp only [transportLinks,Finset.mem_insert,not_or] at away
    rw [orderedTransport,orderedTransport,ih _ away.2]
    exact congrArg (· * _) (Function.update_of_ne (Ne.symm away.1) _ _)

/-- Curvature of the remote face transported along the actual ordered links
from the varied vertex. -/
def carriedColor (x : Site l) (p : List Axis) (d : Directions) (U : Configuration g l) :
    WilsonColor g :=
  let T := orderedTransport U x p
  let y := x + pathOffset l p
  (gaugeCore g).curvature (T * plaquette U y d.val.1 d.val.2 * T⁻¹)

theorem carriedColor_continuous (x : Site l) (p : List Axis) (d : Directions) :
    Continuous (carriedColor (g := g) x p d) := by
  have ct : Continuous (fun U : Configuration g l => orderedTransport U x p) := by
    induction p generalizing x with
    | nil => exact continuous_const
    | cons i p ih => exact (continuous_apply (x,i)).mul (ih _)
  exact (gaugeCore g).continuous_curvature.comp
    ((ct.mul (plaquette_continuous (x + pathOffset l p) d.val.1 d.val.2)).mul ct.inv)

theorem carriedColor_away (e : Site l × Axis) (p : List Axis) (d : Directions)
    (avoid : e ∉ transportLinks e.1 p)
    (remote : e ∉ tracePlaquetteLinks (e.1 + pathOffset l p,d)) (u : g.image)
    (U : Configuration g l) :
    carriedColor e.1 p d (editLink e u U) = carriedColor e.1 p d U := by
  let y := e.1 + pathOffset l p
  have same (i : Site l × Axis) (hi : i ∈ tracePlaquetteLinks (y,d)) :
      editLink e u U i = U i := Function.update_of_ne (show i ≠ e from fun eq => remote (by rw [eq] at hi; exact hi)) _ _
  have eq : plaquette (editLink e u U) y d.val.1 d.val.2 = plaquette U y d.val.1 d.val.2 := by
    unfold plaquette
    rw [same _ (by simp [tracePlaquetteLinks]),same _ (by simp [tracePlaquetteLinks]),
      same _ (by simp [tracePlaquetteLinks]),same _ (by simp [tracePlaquetteLinks])]
  unfold carriedColor
  dsimp only
  rw [transport_away _ _ _ avoid,eq]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- Divergence equation for the separated two-point tensor. Path contacts
are retained in the support condition, independently of the face contacts. -/
theorem curvature_remote (β : ℝ) (e : Site l × Axis) (p : List Axis) (d : Directions)
    (avoid : e ∉ transportLinks e.1 p)
    (remote : e ∉ tracePlaquetteLinks (e.1 + pathOffset l p,d)) (v w : WilsonColor g) :
    β * (∫ U, inner ℝ v (curvatureDivergence e U) *
      inner ℝ w (carriedColor e.1 p d U) ∂wilsonLaw g l β haar) = 0 := by
  let F (U : Configuration g l) := inner ℝ w (carriedColor e.1 p d U)
  have der : LinkDerivative e v F (fun _ => 0) :=
    linkDerivative_away (continuous_const.inner (carriedColor_continuous _ _ _))
      (fun u U => congrArg (inner ℝ w) (carriedColor_away e p d avoid remote u U))
  have eq := wilson_ward haar β der
  simp only [integral_zero,wilsonForce_color] at eq
  exact eq.symm

theorem curvature_contact (hl : 2 ≤ l.val) (β : ℝ) (x : Site l) (d : Directions)
    (v w : WilsonColor g) :
    let μ := wilsonLaw g l β haar
    β * (∫ U, inner ℝ v (curvatureDivergence (x,d.val.1) U) *
      inner ℝ w (faceColor (x,d) U) ∂μ) = ∫ U, faceContact x d v w U ∂μ := by
  have e (U : Configuration g l) : faceForce (x,d.val.1) w (x,d) U =
      inner ℝ w (faceColor (x,d) U) := by
    rw [faceForce_first hl]
    exact curvature_trace (gaugeCore g) w _
  have eq := wilson_contact_identity haar hl β x d v w
  simp only [wilsonForce_color,e] at eq
  exact eq


private theorem time_path_only (x : Site l) (n : ℕ) (e : Site l × Axis)
    (he : e.2 ≠ timeAxis) : e ∉ transportLinks x (List.replicate n timeAxis) := by
  induction n generalizing x with
  | zero => simp [transportLinks]
  | succ n ih =>
    rw [List.replicate_succ,transportLinks,Finset.mem_insert,not_or]
    exact ⟨fun h => he (congrArg Prod.snd h),ih _⟩

private theorem time_path_end (l : ℕ+) (n : ℕ) :
    pathOffset l (List.replicate n timeAxis) = tsite l n := by
  induction n with
  | zero => simp [tsite,pathOffset]
  | succ n ih =>
    rw [List.replicate_succ]
    change (Pi.single timeAxis 1 : Site l) + pathOffset l (List.replicate n timeAxis) = _
    rw [ih,tsite,tsite,← Pi.single_add,Nat.cast_succ,add_comm]

/-- The axial read used in the coefficient calculation has no path or face
contact with an outgoing spatial link at any interior time separation. -/
theorem axial_curvature_remote (β : ℝ) (i : Axis) (hi : i ≠ timeAxis)
    (d : Directions) (v w : WilsonColor g) {n : ℕ} (hn : 1 ≤ n) (hfit : n+1 < l.val) :
    β * (∫ U, inner ℝ v (curvatureDivergence ((0 : Site l),i) U) *
      colorProbe (tsite l n) d w U ∂wilsonLaw g l β haar) = 0 := by
  let e : Site l × Axis := (0,i)
  let p := List.replicate n timeAxis
  have remote : e ∉ tracePlaquetteLinks (e.1 + pathOffset l p,d) := by
    have htime := siteTime_tsite (l := l) (show n < l.val by omega)
    have h0 : siteTime (0 : Site l) = 0 := by rw [siteTime,Pi.zero_apply,ZMod.val_zero]
    have ne : tsite l n ≠ 0 := by intro h; rw [h,h0] at htime; omega
    have step (j : Axis) : tsite l n + Pi.single j 1 ≠ 0 := by
      intro h
      have ht := congrArg siteTime h
      rw [h0] at ht
      by_cases hj : j = timeAxis
      · subst j
        rw [siteTime_add_time,htime,Nat.mod_eq_of_lt hfit] at ht
        omega
      · rw [siteTime_add_space _ hj,htime] at ht
        omega
    simp only [e,p,time_path_end,zero_add,tracePlaquetteLinks,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    exact fun h => by
      rcases h with h|h|h|h
      · exact ne h.1.symm
      · exact step _ h.1.symm
      · exact step _ h.1.symm
      · exact ne h.1.symm
  have path : rootPath (tsite l n) = p := by
    have ord : (List.finRange 4).reverse = ([3,2,1,0] : List Axis) := by decide
    unfold rootPath
    rw [ord]
    have hn' : ((n : ZMod l.val)).val = n := ZMod.val_natCast_of_lt (by omega)
    simp [p,tsite,timeAxis,hn',Pi.single_apply]
  have eq (U : Configuration g l) : carriedColor e.1 p d U = rootedColor (tsite l n) d U := by
    have cp : framePlaquette (tsite l n) d U =
        rootFrame U (tsite l n) * plaquette U (tsite l n) d.val.1 d.val.2 * (rootFrame U (tsite l n))⁻¹ := by
      simp only [framePlaquette,plaquette,gaugeAct]
      rw [add_right_comm (tsite l n) (Pi.single d.val.1 1) (Pi.single d.val.2 1)]
      group
    unfold carriedColor rootedColor
    rw [cp]
    simp only [rootFrame,path,e,p,time_path_end,zero_add]
  have h := curvature_remote haar β e p d (time_path_only _ n e hi) remote v w
  simp_rw [eq] at h
  exact h

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilsonForce_color

#print axioms Foundations.Substitutions.WilsonTick.curvature_remote
#print axioms Foundations.Substitutions.WilsonTick.curvature_contact

#print axioms Foundations.Substitutions.WilsonTick.axial_curvature_remote
