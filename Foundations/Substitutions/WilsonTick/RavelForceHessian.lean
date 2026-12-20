import Foundations.Substitutions.WilsonTick.RavelTemporalBill

/-! # Exact Hessian of a Wilson link and its six-face loss -/
namespace Foundations.Substitutions.WilsonTick.Force
open MeasureTheory YangMills Filter Module
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

section
attribute [local instance] YM.Gauge.frobInner
theorem rate_exact (v : WilsonColor g) (u : g.image) :
    let G := gaugeCore g
    let A := G.mat (u)
    2 * (G.repDim : ℝ) * (‖v‖^2 - contactRate (gaugeCore g) v u) =
      ‖G.colorMat v * (A - 1)‖^2 := by
  let G := gaugeCore g
  let P : G.El := u
  let A := G.mat P
  let X := G.colorMat v
  have hp : (G.repDim : ℝ) ≠ 0 := by exact_mod_cast G.dimPos.ne'
  have hn : ‖X * A‖ = ‖X‖ := YM.Gauge.frob_mul_eq X A (G.mat_mul_star P)
  have e : inner ℝ (X * A) X = (G.repDim : ℝ) * contactRate (gaugeCore g) v u := by
    change (X * A * star X).trace.re = (G.repDim : ℝ) *
      (-(X * (X * A)).trace.re / (G.repDim : ℝ))
    rw [show star X = -X from G.colorMat_skew v, mul_neg, Matrix.trace_neg, Complex.neg_re,
      Matrix.trace_mul_comm (X * A), mul_div_cancel₀ _ hp]
  change 2 * (G.repDim : ℝ) * (‖v‖^2 - contactRate (gaugeCore g) v u) = ‖X * (A-1)‖^2
  rw [mul_sub X,mul_one,norm_sub_sq_real,hn,e,show ‖X‖ = G.colorScale * ‖v‖ from G.colorMat_norm v,
    mul_pow,G.colorScale_sq]
  ring

theorem rate_bound (v : WilsonColor g) (u : g.image) :
    0 ≤ ‖v‖^2 - contactRate (gaugeCore g) v u ∧
    ‖v‖^2 - contactRate (gaugeCore g) v u ≤ ((g.n+1 : ℕ) : ℝ) * ‖v‖^2 * holonomyEnergy u := by
  let G := gaugeCore g
  let P : G.El := u
  have hp : 0 < (G.repDim : ℝ) := by exact_mod_cast G.dimPos
  have eq := rate_exact v u
  dsimp only at eq
  have p : 0 < 2 * (G.repDim : ℝ) := by positivity
  have norm : ‖G.mat P - 1‖ ^ 2 = 2 * (G.repDim : ℝ) * holonomyEnergy u := by
    have ch := G.chord_price P
    change (‖G.mat P-1‖ / Real.sqrt G.repDim)^2 = 2 * holonomyEnergy u at ch
    rw [div_pow, Real.sq_sqrt hp.le] at ch
    exact ((div_eq_iff hp.ne').mp ch).trans (by ring)
  refine ⟨nonneg_of_mul_nonneg_right (eq.ge.trans' (sq_nonneg _)) p,?_⟩
  apply le_of_mul_le_mul_left _ p
  refine eq.trans_le ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul (G.colorMat v) (G.mat P - 1)) 2).trans
  rw [mul_pow, norm,G.colorMat_norm,mul_pow,G.colorScale_sq]
  change _ ≤ 2 * (G.repDim : ℝ) * ((G.repDim : ℝ) * ‖v‖^2 * holonomyEnergy u)
  exact le_of_eq (by ring)


end

def hessian (x : Site l) (i : Axis) (v : WilsonColor g) (U : Configuration g l) :=
  ∑ j ∈ Finset.univ.erase i,
    (contactRate (gaugeCore g) v (plaquette U x i j) +
      contactRate (gaugeCore g) v (rearFace U x i j))

def incident (x : Site l) (i : Axis) (U : Configuration g l) :=
  ∑ j ∈ Finset.univ.erase i, (rawPrice x i j U + rawPrice (x-Pi.single j 1) i j U)

private theorem derivative_add {e : Site l × Axis} {v : WilsonColor g}
    {f a k b : Configuration g l → ℝ} (h : LinkDerivative e v f a)
    (h' : LinkDerivative e v k b) : LinkDerivative e v (f+k) (a+b) :=
  ⟨h.value.add h'.value,h.rate.add h'.rate,fun U t => (h.along U t).add (h'.along U t)⟩

private theorem derivative_sum {e : Site l × Axis} {v : WilsonColor g}
    {f a : Axis → Configuration g l → ℝ} (S : Finset Axis)
    (h : ∀ j ∈ S, LinkDerivative e v (f j) (a j)) :
    LinkDerivative e v (∑ j ∈ S, f j) (∑ j ∈ S, a j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const,continuous_const,fun _ _ => hasDerivAt_const _ _⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact derivative_add (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


theorem hessian_derivative (hl : 2 ≤ l.val) (x : Site l) (i : Axis) (v : WilsonColor g) :
    LinkDerivative (x,i) v (wilsonForce (x,i) v) (hessian x i v) := by
  let G := gaugeCore g
  let S := Finset.univ.erase i
  let f (j : Axis) (U : Configuration g l) := inner ℝ v (faceField U i j x)
  let b (j : Axis) (U : Configuration g l) := inner ℝ v (G.curvature (rearFace U x i j))
  let a (j : Axis) (U : Configuration g l) := contactRate G v (plaquette U x i j)
  let c (j : Axis) (U : Configuration g l) := contactRate G v (rearFace U x i j)
  have eq : wilsonForce (x,i) v = ∑ j ∈ S, (f j + b j) := by
    funext U
    rw [wilsonForce_color,row_force,inner_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => inner_add_right _ _ _
  have defn : hessian x i v = ∑ j ∈ S, (a j + c j) := by
    funext U
    simp only [Finset.sum_apply,Pi.add_apply]; rfl
  rw [defn]
  rw [eq]
  refine derivative_sum S fun j hj => ?_
  have ne := (Finset.mem_erase.mp hj).1
  have hr : Continuous (fun U : Configuration g l => rearFace U x i j) := by
    unfold rearFace
    exact (continuous_apply _).mul ((continuous_apply _).inv.mul
      ((continuous_apply _).inv.mul (continuous_apply _)))
  exact derivative_add
    (moving_face_derivative (x,i) v _ (plaquette_continuous _ _ _)
      (fun u U => (face_edit_pair hl x ne u U).1))
    (moving_face_derivative (x,i) v _ hr (fun u U => (face_edit_pair hl x ne u U).2))


theorem loss_bound (x : Site l) (i : Axis) (v : WilsonColor g) (U : Configuration g l) :
    0 ≤ 6*‖v‖^2 - hessian x i v U ∧
      6*‖v‖^2 - hessian x i v U ≤ ((g.n+1:ℕ):ℝ) * ‖v‖^2 * incident x i U := by
  let S := Finset.univ.erase i
  have eq : 6*‖v‖^2 = ∑ _ ∈ S, (‖v‖^2 + ‖v‖^2) := by
    have card : S.card = 3 := by
      rw [show S = Finset.univ.erase i from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,show Fintype.card Axis = 4 from Fintype.card_fin _]
    rw [Finset.sum_const,card,nsmul_eq_mul]
    push_cast
    ring
  have rear (j) : holonomyEnergy (rearFace U x i j) = rawPrice (x-Pi.single j 1) i j U := by
    rw [rear_eq]
    let G := gaugeCore g
    change G.price (_ * _ * _⁻¹) = G.price _
    erw [G.price_conj,G.price_inv]
  unfold hessian incident
  unfold S at eq
  rw [eq,← Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro j _
    linarith only [(rate_bound v (plaquette U x i j)).1,(rate_bound v (rearFace U x i j)).1]
  · apply Finset.sum_le_sum
    intro j _
    have a := (rate_bound v (plaquette U x i j)).2
    have b := (rate_bound v (rearFace U x i j)).2
    rw [rear] at b
    change _ ≤ _ * rawPrice x i j U at a
    linarith only [a,b]

end
end Foundations.Substitutions.WilsonTick.Force
