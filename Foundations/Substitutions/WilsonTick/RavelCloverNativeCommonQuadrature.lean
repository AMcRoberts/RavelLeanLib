import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonShift

/-! # Common positive spectral coordinates for every mixed entry -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]


def blocks (K : I → I → ℕ → ℝ) (q m : ℕ) (i j : I × Fin m) :=
  K i.1 j.1 (i.2.val+j.2.val+q)

def Resolves (K : I → I → ℕ → ℝ) (m : ℕ) {d : ℕ} (r : Fin d → ℝ)
    (u : I → Fin d → ℝ) : Prop :=
  (∀ p, 0 ≤ r p) ∧
  ∀ i j k, k+1 ≤ 2*m → K i j k = ∑ p, u i p * u j p * r p^k

theorem common_quadrature {K : I → I → ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (a : PositiveGram (blocks K 0 (m+1))) (b : PositiveGram (blocks K 1 m)) :
    ∃ d : ℕ, ∃ r : Fin d → ℝ, ∃ u : I → Fin d → ℝ, Resolves K m r u := by
  classical
  obtain ⟨v,hv⟩ := gram_model a
  let V := fun i : I × Fin m => v (i.1,i.2.castSucc)
  let W := fun i : I × Fin m => v (i.1,i.2.succ)
  have mix (i j) : ⟪W i,V j⟫_ℝ = blocks K 1 m i j := by
    unfold W V
    rw [hv]
    simp only [blocks,Fin.val_succ,Fin.val_castSucc,add_zero]
    rw [show i.2.val+1+j.2.val=i.2.val+j.2.val+1 by omega]
  have gram : PositiveGram (fun i j => ⟪W i,V j⟫_ℝ) := by simp_rw [mix]; exact b
  obtain ⟨T,ht,hpos,w,base,step,move⟩ := common_shift V W gram
  let S := (combine V).range
  let d := Module.finrank ℝ S
  let B := ht.eigenvectorBasis (show Module.finrank ℝ S = d from rfl)
  let r := ht.eigenvalues (show Module.finrank ℝ S = d from rfl)
  have e (p : Fin d) : T (B p) = r p • B p := ht.apply_eigenvectorBasis _ p
  have nn (p : Fin d) : 0 ≤ r p := by
    have z := hpos (B p)
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,B.orthonormal.1 p,one_pow,mul_one] at z
    exact z
  let z : Fin m := ⟨0,hm⟩
  let u (i : I) (p : Fin d) := ⟪w (i,z),B p⟫_ℝ
  have coord (i : I) (p : Fin d) (k : ℕ) (hk : k < m) :
      ⟪w (i,⟨k,hk⟩),B p⟫_ℝ = r p ^ k * u i p := by
    induction k with
    | zero => rw [pow_zero,one_mul]
    | succ k ih =>
      have h : k < m := by omega
      have shift := move (i,⟨k,h⟩) (i,⟨k+1,hk⟩) rfl
      rw [← shift,ht,e,real_inner_smul_right,ih h,pow_succ',mul_assoc]
  refine ⟨d,r,u,nn,fun i j k hk => ?_⟩
  cases k with
  | zero =>
    have h : ⟪w (i,z),w (j,z)⟫_ℝ = K i j 0 := by
      change ⟪(w (i,z)).val,(w (j,z)).val⟫_ℝ = _
      rw [base,base]
      exact hv _ _
    rw [← h,← B.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [real_inner_comm (w (j,z)) (B p),pow_zero,mul_one]
  | succ k =>
    let x : Fin m := ⟨k/2,by omega⟩
    let y : Fin m := ⟨k-k/2,by omega⟩
    have eq : x.val+y.val=k := by simp only [x,y]; omega
    have h := (step (i,x) (j,y)).trans (mix _ _)
    change ⟪T (w (i,x)),w (j,y)⟫_ℝ = K i j (x.val+y.val+1) at h
    rw [eq] at h
    rw [← h,← B.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ht,e,real_inner_smul_right,real_inner_comm (w (j,y)) (B p),
      coord i p x.val x.isLt,coord j p y.val y.isLt,← eq,pow_succ,pow_add]
    ring

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
