import Foundations.Substitutions.WilsonTick.RavelRepeatedEdit

/-! # The Wilson realization of the slow-span argument

Remove the fixed part Q of the trace functional. An annihilator of the
remaining iterated differences would have to be fixed by every sufficiently
small edit, hence killed by every infinitesimal color. The contact split
then pairs it trivially with 1-Q. -/
namespace Foundations.Substitutions.WilsonTick
open Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
attribute [local instance] YM.Gauge.frobInner
namespace ContactSplit
variable (G : YM.Gauge)

def jump (v : G.El) : Module.End ℝ G.Mat where
  toFun A := G.mat v * A - A
  map_add' A B := by rw [mul_add]; abel
  map_smul' c A := by rw [mul_smul_comm,smul_sub]; rfl

theorem jump_pair (v : G.El) (A B : G.Mat) :
    inner ℝ (jump G v A) B = inner ℝ A (jump G v⁻¹ B) := by
  change inner ℝ (G.mat v * A - A) B = inner ℝ A (G.mat v⁻¹ * B - B)
  rw [inner_sub_left,inner_sub_right]
  congr 1
  change (G.mat v * A * star B).trace.re = (A * star (G.mat v⁻¹ * B)).trace.re
  rw [G.mat_inv,star_mul,star_star,mul_assoc,Matrix.trace_mul_comm (G.mat v),mul_assoc]

theorem jump_power_pair (v : G.El) (A B : G.Mat) (k : ℕ) :
    inner ℝ ((jump G v ^ k) A) B = inner ℝ A ((jump G v⁻¹ ^ k) B) := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (jump G v),pow_succ (jump G v⁻¹),Module.End.mul_apply,
      jump_pair,Module.End.mul_apply,ih]

theorem jump_no_chain (v : G.El) (A : G.Mat) (k : ℕ) (z : (jump G v ^ k) A = 0) :
    jump G v A = 0 := by
  induction k generalizing A with
  | zero => simp at z; simp [z]
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at z
    let B := jump G v A
    have fixed : G.mat v * B = B := sub_eq_zero.mp (ih B z)
    have inv : jump G v⁻¹ B = 0 := by
      change G.mat v⁻¹ * B - B = 0
      rw [← fixed,← mul_assoc,← G.mat_mul,inv_mul_cancel,G.mat_one,one_mul,fixed,sub_self]
    have eq : inner ℝ B B = 0 := (jump_pair G v A B).trans (by rw [inv,inner_zero_right])
    exact inner_self_eq_zero.mp eq

def slowDirections (s : ℝ) (k : ℕ) : Submodule ℝ G.Mat :=
  Submodule.span ℝ {A | ∃ v : G.El, 48*s*G.price v ≤ 1 ∧
    ∃ B : G.Mat, (jump G v⁻¹ ^ k) B = A}

theorem annihilator_fixed {s : ℝ} {k : ℕ} {A : G.Mat} (ha : A ∈ (slowDirections G s k)ᗮ)
    (v : G.El) (hv : 48*s*G.price v ≤ 1) : G.mat v * A = A := by
  apply sub_eq_zero.mp
  apply jump_no_chain G v A k
  apply ext_inner_left ℝ
  intro B
  have mem : (jump G v⁻¹ ^ k) B ∈ slowDirections G s k :=
    Submodule.subset_span ⟨v,hv,B,rfl⟩
  have h := (Submodule.mem_orthogonal _ _).mp ha _ mem
  rw [jump_power_pair,inv_inv] at h
  rw [inner_zero_right,h]

theorem annihilator_color {s : ℝ} {k : ℕ} {A : G.Mat} (ha : A ∈ (slowDirections G s k)ᗮ)
    (v : G.Color) : G.colorMat v * A = 0 := by
  have hc : Continuous (fun t : ℝ => 48*s*G.price (G.lieExp (t • v))) :=
    (G.continuous_price.comp (G.lieExp_cont.comp (continuous_id.smul continuous_const))).const_mul _
  have z : G.lieExp 0 = 1 := G.mat_injective (by simp)
  have near : (fun t : ℝ => NormedSpace.exp (t • G.colorMat v) * A) =ᶠ[𝓝 0] fun _ => A := by
    have p : 48*s*G.price (G.lieExp ((0:ℝ) • v)) < 1 := by simp [z]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds p)] with t ht
    have e := annihilator_fixed G ha (G.lieExp (t • v)) ht.le
    rw [G.mat_lieExp,map_smul] at e
    exact e
  have d := (hasDerivAt_exp_smul_const' (G.colorMat v) (0:ℝ)).mul_const A
  have h := d.unique ((hasDerivAt_const (0:ℝ) A).congr_of_eventuallyEq near)
  simpa using h

/-- Analogue of subtracting the length mode before spanning by slow
closed chains. Works with all components and all orders of differences. -/
theorem trace_in_slow_span (S : ContactSplit G) (s : ℝ) (k : ℕ) :
    1 - S.Q ∈ slowDirections G s k := by
  rw [← Submodule.orthogonal_orthogonal (slowDirections G s k)]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro A ha
  rw [inner_sub_right,S.infinitesimal]
  simp only [annihilator_color G ha,inner_zero_left,Finset.sum_const_zero,zero_add,sub_self]

end ContactSplit
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ContactSplit.trace_in_slow_span
