import Foundations.Substitutions.WilsonTick.ReturnTraceField
import Foundations.Substitutions.WilsonTick.TorusPlaquetteOrder
import Foundations.Substitutions.WilsonTick.BlockLocal
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-! The normalized norm of a transported Wilson field is a trace
Gram observation. The identity uses the actual plaquette holonomies
with their based transport, including paths crossing the seam. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.RG YM.Next.Foundations
open SU2 Bridge Orient
open scoped Quaternion Matrix.Norms.Frobenius BigOperators

noncomputable section

private def quatMatrixHom : ℍ[ℝ] →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := φ
  map_one' := φ_one
  map_mul' := φ_mul
  map_zero' := φL.map_zero
  map_add' := φ_add

private theorem pure_quaternion_mem_wilson_lie (q : ℍ[ℝ]) (hq : q.re = 0) :
    (φ q : SUtwo.Mat) ∈ SUtwo.lie := by
  change SUtwo.Generates _
  intro t
  let z := NormedSpace.exp (t • q)
  have zn : ‖z‖ = 1 := by
    unfold z
    simp [Quaternion.norm_exp,Quaternion.re_smul,hq,smul_eq_mul]
  refine ⟨Φ ⟨z,by simpa using zn⟩,?_⟩
  have : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ _
  have : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℝ _
  have hp : Continuous quatMatrixHom := φ_cont
  change quatMatrixHom (NormedSpace.exp (t • q)) = _
  rw [NormedSpace.map_exp quatMatrixHom hp]
  congr 1
  exact φ_smul t q

private theorem mat_curvature_eq_im (u : SUtwo.El) :
    SUtwo.colorMat (SUtwo.curvature u) = φ ((lift u : ℍ[ℝ]).im) := by
  let q : ℍ[ℝ] := lift u
  have skew : ((1/2:ℝ) • (SUtwo.mat u - SUtwo.mat u⁻¹)) =
      φ q.im := by
    have im : ((1/2:ℝ) • (q - star q)) = q.im := by
      ext <;> simp [Quaternion.re_smul,Quaternion.imI_smul,
        Quaternion.imJ_smul,Quaternion.imK_smul] <;> ring
    have mat (v : SUtwo.El) : SUtwo.mat v = φ (lift v : ℍ[ℝ]) :=
      (congrArg SUtwo.mat (Φ_lift v).symm).trans (mat_Φ (lift v))
    have hu : SUtwo.mat u = φ q := mat u
    have hv : SUtwo.mat u⁻¹ = φ (star q) := by rw [mat,lift_inv]
    rw [hu,hv]
    exact (φL.map_smul (1/2:ℝ) _ |>.trans
      (congrArg _ (φL.map_sub q (star q)))).symm.trans (congrArg φ im)
  unfold Gauge.curvature
  rw [skew]
  exact SUtwo.colorMat_project_self (pure_quaternion_mem_wilson_lie q.im (Quaternion.re_im q))

/-- A slot is a closed Wilson path at the readout base, with the
original curvature loop transported back along the original walk. -/
def transportedPlaquetteLoop (s : Slot) : Walk :=
  s.walk ++ (square s.plaq.val.1 s.plaq.val.2 ++ reverse s.walk)

theorem transported_plaquette_loop_closed {n : Side} (s : Slot) (b : Site n) :
    stop b (transportedPlaquetteLoop s) = b := by
  simp only [transportedPlaquetteLoop,stop_append,square_stop,reverse_stop]

/-- The slot uses the exact imaginary return component. -/
theorem transported_slot_matrix (s : Slot) (U : CoverConfig SUtwo) :
    SUtwo.colorMat (s.eval U) =
      φ ((lift (travel U 0 (transportedPlaquetteLoop s)) : ℍ[ℝ]).im) := by
  have he : travel U 0 (transportedPlaquetteLoop s) =
      travel U 0 s.walk * faceValue U (s.offset,s.plaq) * (travel U 0 s.walk)⁻¹ := by
    simp only [transportedPlaquetteLoop,travel_append, square_stop,travel_reverse,
      faceValue,Slot.offset,mul_assoc]
  unfold Slot.eval
  rw [he]
  exact (congrArg SUtwo.colorMat
    (SUtwo.curvature_conjugate (travel U 0 s.walk) (faceValue U (s.offset,s.plaq))).symm).trans
      (mat_curvature_eq_im _)

/-- The half-trace of a Wilson holonomy, read in the defining
SU(2) representation. -/
def wilsonHalfTrace (u : SUtwo.El) : ℝ := (lift u : ℍ[ℝ]).re

/-- The Gram coefficient of two imaginary returns, at the same
normalization as the transported field. -/
def scaledTraceGram (r : ℝ) (u v : SUtwo.El) : ℝ :=
  r^2 * (wilsonHalfTrace u * wilsonHalfTrace v - wilsonHalfTrace (u*v))

theorem scaled_trace_gram_eq (r : ℝ) (u v : SUtwo.El) :
    scaledTraceGram r u v =
      inner ℝ (r • (lift u : ℍ[ℝ]).im) (r • (lift v : ℍ[ℝ]).im) := by
  unfold scaledTraceGram wilsonHalfTrace
  rw [lift_mul,real_inner_smul_left,real_inner_smul_right,Quaternion.inner_def]
  simp only [Quaternion.re_mul,Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,
    Quaternion.imK_im,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  ring

/-- On the actual transported slots, the normalized trace Gram
coefficient is the inner product of their signed curvatures. -/
theorem transported_slot_gram (r : ℝ) (U : CoverConfig SUtwo) (s t : Slot) :
    scaledTraceGram r (travel U 0 (transportedPlaquetteLoop s))
      (travel U 0 (transportedPlaquetteLoop t)) =
    inner ℝ (r • s.eval U) (r • t.eval U) := by
  let x := (lift (travel U 0 (transportedPlaquetteLoop s)) : ℍ[ℝ]).im
  let y := (lift (travel U 0 (transportedPlaquetteLoop t)) : ℍ[ℝ]).im
  have htrace := SUtwo.trace_color (s.eval U) (t.eval U)
  have eq : ((SUtwo.colorMat (s.eval U)) * SUtwo.colorMat (t.eval U)).trace.re =
      (φ (x*y)).trace.re := by
    rw [transported_slot_matrix,transported_slot_matrix]
    change (φ x * φ y).trace.re = (φ (x*y)).trace.re
    rw [φ_mul]
  rw [eq,φ_trace,repDim_two] at htrace
  have h : inner ℝ x y = inner ℝ (s.eval (G := SUtwo) U) (t.eval U) := by
    rw [Quaternion.inner_def,Quaternion.star_eq_neg.mpr (show y.re = 0 from rfl),
      mul_neg,Quaternion.re_neg]
    linarith only [htrace]
  rw [scaled_trace_gram_eq,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right]
  change r*(r*inner ℝ x y) = _
  rw [h]

/-- On the torus the two based words are the genuine plaquette
returns in the chosen slice, with their original parallel transports. -/
theorem transported_slot_gram_at_site {n : Side} (r : ℝ) (U : Config SUtwo n)
    (b : Site n) (s t : Slot) :
    scaledTraceGram r (travel U b (transportedPlaquetteLoop s))
      (travel U b (transportedPlaquetteLoop t)) =
    inner ℝ (r • s.eval (expandAt b U)) (r • t.eval (expandAt b U)) := by
  simpa only [travel_at,map_zero,zero_add] using transported_slot_gram r (expandAt b U) s t

/-- The squared norm of the normalized finite-slot field is
exactly a weighted sum of normalized trace Gram coefficients. -/
theorem wilson_finite_field_trace_gram (a : Slot → ℝ) (S : Finset Slot) (r : ℝ)
    {n : Side} (U : Config SUtwo n) (b : Site n) :
    let loop := fun s : Slot => travel U b (transportedPlaquetteLoop s)
    ‖r • (∑ s ∈ S, a s • s.eval (expandAt b U))‖^2 =
      ∑ s ∈ S, ∑ t ∈ S, a s*a t*scaledTraceGram r (loop s) (loop t) := by
  intro loop
  let F := r • (∑ s ∈ S, a s • s.eval (expandAt b U))
  let x := fun s : Slot => r • (lift (loop s) : ℍ[ℝ]).im
  let Q := ∑ s ∈ S, a s • x s
  have matrix : SUtwo.colorMat F = φ Q := by
    change SUtwo.colorMat (r • (∑ s ∈ S, a s • s.eval (expandAt b U))) =
      φL (∑ s ∈ S, a s • (r • (lift (loop s) : ℍ[ℝ]).im))
    simp only [map_smul,map_sum]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [transported_slot_matrix,travel_at,map_zero,zero_add,smul_comm]
    rfl
  have norm : ‖F‖^2 = ‖Q‖^2 := by
    have h : ‖SUtwo.colorMat F‖^2 = 2*‖Q‖^2 := by
      rw [matrix]
      exact φ_norm_sq _
    rw [SUtwo.colorMat_norm,mul_pow,SUtwo.colorScale_sq,repDim_two] at h
    linarith only [h]
  change ‖F‖^2 = _
  rw [norm,← real_inner_self_eq_norm_sq]
  unfold Q
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro s _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_smul_left,real_inner_smul_right,scaled_trace_gram_eq]
  change a s * (a t * inner ℝ (x s) (x t)) = _
  ring

end
end Foundations.Substitutions.WilsonTick
