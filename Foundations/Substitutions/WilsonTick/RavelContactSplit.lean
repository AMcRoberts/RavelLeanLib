import Foundations.Substitutions.WilsonTick.RavelCurvatureDivergence

/-! # Separation of continuous and finite Wilson contact channels -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
open scoped Matrix.Norms.Frobenius
noncomputable section
attribute [local instance] YM.Gauge.frobInner

section Algebra
variable {G : YM.Gauge} {n : ℕ}

private theorem finite_probes {ι V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (a : ι → V) :
    ∃ n : ℕ, ∃ v : Fin n → ι, ∀ x, a x ∈ Submodule.span ℝ (Set.range (fun i => a (v i))) := by
  obtain ⟨f,hf,he,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range a)
  choose v hv using hf
  refine ⟨_,v,fun x => ?_⟩
  rw [show (fun i => a (v i)) = f from funext hv,he]
  exact Submodule.subset_span (Set.mem_range_self _)

private def probeMap (G : YM.Gauge) (a : Fin n → G.Mat) :
    G.Mat →ₗ[ℝ] PiLp 2 (fun _ : Fin n => G.Mat) where
  toFun B := WithLp.toLp 2 (fun i => a i * B)
  map_add' B C := by
    apply WithLp.ofLp_injective
    funext i
    exact mul_add (a i) B C
  map_smul' c B := by
    apply WithLp.ofLp_injective
    funext i
    exact mul_smul_comm c (a i) B

private theorem dual_probes {ι : Type} (a : ι → G.Mat) (Y : G.Mat) :
    ∃ n : ℕ, ∃ v : Fin n → ι, ∃ B Q : G.Mat, (∀ x, a x * Q = 0) ∧
      ∀ P : G.Mat, inner ℝ P Y =
        (∑ i, inner ℝ (a (v i) * P) (a (v i) * B)) + inner ℝ P Q := by
  obtain ⟨n,v,hv⟩ := finite_probes a
  let D := probeMap G (fun i => a (v i))
  let S := D.ker
  have mem : Sᗮ.starProjection Y ∈ (D.adjoint.comp D).range := by
    have e : (D.adjoint.comp D).range = Sᗮ := by
      rw [LinearMap.range_adjoint_comp_self,LinearMap.orthogonal_ker]
    rw [e]
    exact Sᗮ.starProjection_apply_mem _
  obtain ⟨B,hB⟩ := mem
  let Q := S.starProjection Y
  have zero : D Q = 0 := LinearMap.mem_ker.mp (S.starProjection_apply_mem Y)
  have decomp : Y = D.adjoint (D B) + Q := by
    change Y = (D.adjoint.comp D) B + S.starProjection Y
    rw [hB,Submodule.starProjection_orthogonal_val,sub_add_cancel]
  refine ⟨n,v,B,Q,?_,?_⟩
  · intro x
    have h := hv x
    generalize a x = A at h ⊢
    induction h using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨i,rfl⟩ := hA
      exact congrArg (fun z : PiLp 2 (fun _ : Fin n => G.Mat) => z i) zero
    | zero => exact zero_mul _
    | add A B _ _ hA hB => rw [add_mul,hA,hB,add_zero]
    | smul c A _ hA => rw [smul_mul_assoc,hA,smul_zero]
  · intro P
    rw [decomp,inner_add_right,LinearMap.adjoint_inner_right,PiLp.inner_apply]
    rfl

structure ContactSplit (G : YM.Gauge) where
  n : ℕ
  m : ℕ
  v : Fin n → G.Color
  u : Fin m → G.El
  B : G.Mat
  H : G.Mat
  Q : G.Mat
  fixed : ∀ w, G.colorMat w * Q = 0
  infinitesimal : ∀ A : G.Mat, inner ℝ A (1 : G.Mat) =
    (∑ i, inner ℝ (G.colorMat (v i) * A) (G.colorMat (v i) * B)) + inner ℝ A Q
  finite : ∀ P : G.El, inner ℝ (G.mat P - 1) Q =
    ∑ i, inner ℝ ((G.mat (u i)-1) * (G.mat P-1)) ((G.mat (u i)-1) * H)

theorem contact_split_exists (G : YM.Gauge) : Nonempty (ContactSplit G) := by
  obtain ⟨n,v,B,Q,hq,hin⟩ := dual_probes (G := G) G.colorMat 1
  obtain ⟨m,u,H,Z,hz,hf⟩ := dual_probes (G := G) (fun u => G.mat u - 1) Q
  refine ⟨⟨n,m,v,u,B,H,Q,hq,hin,fun P => ?_⟩⟩
  have orth : inner ℝ (G.mat P - 1) Z = 0 := by
    have e : star Z * G.mat P = star Z := by
      have z := hz P⁻¹
      rw [sub_mul,one_mul,sub_eq_zero,G.mat_inv] at z
      have zz := congrArg star z
      rw [star_mul,star_star] at zz
      exact zz
    change ((G.mat P - 1)*star Z).trace.re = 0
    rw [Matrix.trace_mul_comm,mul_sub,e,mul_one,sub_self,Matrix.trace_zero,Complex.zero_re]
  rw [hf,orth,add_zero]

end Algebra
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.contact_split_exists
