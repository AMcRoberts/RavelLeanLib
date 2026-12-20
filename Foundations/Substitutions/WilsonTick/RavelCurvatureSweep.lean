import Foundations.Substitutions.WilsonTick.RavelGradientTail

/-! # Local recovery of the Wilson curvature by covariant diffusion -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem gradient_upper (U : Configuration g l) (F : ColorL2 g l) :
    ‖colorGradient U F‖ ≤ 4 * ‖F‖ := by
  have per (i : Axis) : ‖colorGradient U F i‖ ≤ 2 * ‖F‖ := by
    let A : ColorL2 g l := WithLp.toLp 2 fun x =>
      (gaugeCore g).adjoint (U (x,i)) (F (x+Pi.single i 1))
    have eq : ‖A‖ = ‖F‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      apply Fintype.sum_equiv (Equiv.addRight (Pi.single i 1 : Site l))
      intro x
      exact congrArg (fun r : ℝ => r^2) ((gaugeCore g).norm_adjoint (U (x,i)) (F (x+Pi.single i 1)))
    change ‖A-F‖ ≤ _
    exact (norm_sub_le A F).trans_eq (by rw [eq,two_mul])
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  apply (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (per i) 2).trans_eq
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 4 from Fintype.card_fin _,nsmul_eq_mul]
  push_cast
  ring

def heatStep (U : Configuration g l) : Module.End ℝ (ColorL2 g l) :=
  LinearMap.id - (1/16 : ℝ) • positiveLaplace U

private theorem laplace_upper (U : Configuration g l) (F : ColorL2 g l) :
    ‖positiveLaplace U F‖ ≤ 4 * ‖colorGradient U F‖ := by
  let A := positiveLaplace U F
  have eq : ‖A‖^2 = inner ℝ (colorGradient U A) (colorGradient U F) := by
    rw [← LinearMap.adjoint_inner_right]
    exact (real_inner_self_eq_norm_sq A).symm
  have est := eq.trans_le ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (gradient_upper U A) (norm_nonneg _)))
  change ‖A‖ ≤ _
  nlinarith [norm_nonneg (colorGradient U F)]

theorem heat_dissipation (U : Configuration g l) (F : ColorL2 g l) :
    ‖heatStep U F‖^2 ≤ ‖F‖^2 - ‖colorGradient U F‖^2 / 16 := by
  have h : inner ℝ F (positiveLaplace U F) = ‖colorGradient U F‖^2 := by
    rw [positiveLaplace,LinearMap.comp_apply,LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have b := pow_le_pow_left₀ (norm_nonneg _) (laplace_upper U F) 2
  change ‖F - (1/16:ℝ) • positiveLaplace U F‖^2 ≤ _
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16),
    real_inner_smul_right,h]
  nlinarith

theorem heat_decay (U : Configuration g l) {R : ℝ} (hr : 0 < R)
    (h : U ∉ weakGradient g l R) (F : ColorL2 g l) (n : ℕ) :
    ‖(heatStep U ^ n) F‖^2 ≤ Real.exp (-(n:ℝ)/(16*R)) * ‖F‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let X := (heatStep U ^ n) F
    have b : ‖X‖^2 ≤ R * ‖colorGradient U X‖^2 :=
      le_of_not_gt fun hi => h ⟨X,hi⟩
    have a : ‖heatStep U X‖^2 ≤ Real.exp (-1/(16*R)) * ‖X‖^2 := by
      apply (heat_dissipation U X).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _))
      field_simp
      linarith
    rw [pow_succ' (heatStep U),Module.End.mul_apply,Nat.cast_succ,
      show -((n:ℝ)+1)/(16*R) = -1/(16*R) + -(n:ℝ)/(16*R) by ring,
      Real.exp_add,mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

def fieldSource (U : Configuration g l) (i j : Axis) : ColorL2 g l :=
  forceSource U i j + colorDivergence U (curlCurrent U i j) + commutatorSource U i j

def actualFace (U : Configuration g l) (i j : Axis) : ColorL2 g l :=
  WithLp.toLp 2 (faceField U i j)

theorem face_source_eq (U : Configuration g l) (i j : Axis) :
    positiveLaplace U (actualFace U i j) = -fieldSource U i j := by
    unfold actualFace fieldSource
    rw [positiveLaplace,LinearMap.comp_apply,colorLaplace_factor]
    congr 1
    apply WithLp.ofLp_injective
    change colorLaplace U (faceField U i j) =
      covForward U j (divergenceField U i) - covForward U i (divergenceField U j) +
      (∑ k, covBack U k (colorCurl U i j k)) +
      ∑ k, (transportCommutator U k j (faceField U i k) - transportCommutator U k i (faceField U j k))
    rw [curvature_hodge,add_assoc,← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    abel

/-- Start from zero. Each step transports one layer and adds all three
parts of the exact source, including the nonlinear commutator. -/
def recoverFace (U : Configuration g l) (i j : Axis) : ℕ → ColorL2 g l
  | 0 => 0
  | n+1 => heatStep U (recoverFace U i j n) - (1/16:ℝ) • fieldSource U i j

theorem recoverFace_residual (U : Configuration g l) (i j : Axis) (n : ℕ) :
    actualFace U i j - recoverFace U i j n = (heatStep U ^ n) (actualFace U i j) := by
  induction n with
  | zero => simp [recoverFace]
  | succ n ih =>
    rw [recoverFace,pow_succ' (heatStep U),Module.End.mul_apply,← ih,map_sub]
    have h : heatStep U (actualFace U i j) = actualFace U i j + (1/16:ℝ) • fieldSource U i j := by
      change actualFace U i j - (1/16:ℝ) • positiveLaplace U (actualFace U i j) = _
      rw [face_source_eq,smul_neg,sub_neg_eq_add]
    rw [h]
    abel

theorem face_norm_bound (U : Configuration g l) (i j : Axis) :
    ‖actualFace U i j‖^2 ≤ (l.val:ℝ)^4 * 4 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have each (x : Site l) : ‖actualFace U i j x‖^2 ≤ 4 := by
    let G := gaugeCore g
    let a := plaquette U x i j
    have h := (G.curvature_norm a).trans (G.chord_le_two a)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
  apply (Finset.sum_le_sum (fun x _ => each x)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,ZMod.card,
    show Fintype.card Axis = 4 from Fintype.card_fin 4,nsmul_eq_mul,Nat.cast_pow]

theorem recoverFace_decay (U : Configuration g l) {R : ℝ} (hr : 0 < R)
    (h : U ∉ weakGradient g l R) (i j : Axis) (n : ℕ) :
    ‖actualFace U i j - recoverFace U i j n‖^2 ≤
      Real.exp (-(n:ℝ)/(16*R)) * ((l.val:ℝ)^4 * 4) := by
  rw [recoverFace_residual]
  exact (heat_decay U hr h _ n).trans (mul_le_mul_of_nonneg_left
    (face_norm_bound U i j) (Real.exp_pos _).le)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.recoverFace_decay
