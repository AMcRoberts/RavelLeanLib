import Foundations.Substitutions.Model.NeutralSpectrum
import Foundations.Substitutions.Model.FiniteHorizonEnergy

/-! The finite-horizon loss certificate supplies the specified lower
bound for the actual neutral ground energy. -/
namespace Foundations.Substitutions.Model

open Foundations.Substitutions.Dynamics.SurvivalMass
open scoped Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem gram_leastEigenvalue_lower (B : Matrix V V ℝ) (α : ℝ)
    (bound : ∀ f : V → ℝ, α*(∑ i, (f i)^2) ≤ ∑ i, (B.mulVec f i)^2) :
    α ≤ leastEigenvalue (B.transpose*B)
      (Matrix.posSemidef_conjTranspose_mul_self B |>.isHermitian) := by
  classical
  let H : Matrix V V ℝ := B.transpose*B
  have positive : H.PosSemidef := by
    simpa [H,Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self B
  let hermitian := positive.isHermitian
  obtain ⟨i,_,minimum⟩ := Finset.exists_min_image Finset.univ hermitian.eigenvalues Finset.univ_nonempty
  have minEq : leastEigenvalue H hermitian=hermitian.eigenvalues i := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ i)
    · apply Finset.le_inf'
      intro j hj
      exact minimum j hj
  let v : EuclideanSpace ℝ V := hermitian.eigenvectorBasis i
  let f : V → ℝ := v.ofLp
  have norm : (∑ j, (f j)^2)=1 := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [show ‖v‖=1 from hermitian.eigenvectorBasis.orthonormal.norm_eq_one i] at h
    simpa [f] using h.symm
  have energy : (∑ j, (B.mulVec f j)^2)=hermitian.eigenvalues i := by
    have eigen : H.mulVec f=hermitian.eigenvalues i • f := hermitian.mulVec_eigenvectorBasis i
    have gram : dotProduct f (H.mulVec f)=∑ j, (B.mulVec f j)^2 := by
      change dotProduct f ((B.transpose*B).mulVec f)=_
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
      simp [dotProduct,pow_two]
    rw [eigen] at gram
    have scalar : dotProduct f (hermitian.eigenvalues i • f)=
        hermitian.eigenvalues i*(∑ j, (f j)^2) := by
      simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [scalar,norm,mul_one] at gram
    exact gram.symm
  have h := bound f
  rw [norm,energy,mul_one] at h
  simpa only [H,minEq] using h

namespace CompletePacket

variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
    (C : CompletePacket Label Node ℝ) [Nonempty C.NC]

/-- The model's finite-horizon bound, with the loss certificate explicitly
computed from its complete indexed NC kernel. -/
theorem neutral_ground_horizon_bound (h : ℕ) (positiveH : 0<h) (ε : ℝ)
    (positiveEpsilon : 0<ε)
    (escape : ∀ i : C.NC, C.ncKernel.survival () h i≤1-ε) :
    ε^2/((Fintype.card C.NC:ℝ)*(h:ℝ)^2) ≤ C.neutralGroundEnergy := by
  classical
  have qnonnegative : 0≤1-ε := by
    let i := Classical.choice (inferInstance : Nonempty C.NC)
    exact (C.ncKernel.survival_nonneg () h i).trans (escape i)
  have factor : 0<(Fintype.card C.NC:ℝ)*(h:ℝ)^2 := by positivity
  apply gram_leastEigenvalue_lower (1-C.neutralSurvival) _
  intro f
  have inequality := kernel_horizon_quadratic C.ncKernel () h (1-ε) qnonnegative
    (by linarith) escape f
  have boundary : f-kernelLinearTransfer C.ncKernel () f=(1-C.neutralSurvival).mulVec f := by
    have eq := LinearMap.congr_fun C.ncKernel_boundary_eq f
    exact eq
  change (1-(1-ε))^2*(∑ i, (f i)^2) ≤
    ((Fintype.card C.NC:ℝ)*(h:ℝ)^2)*(∑ i, ((f-kernelLinearTransfer C.ncKernel () f) i)^2) at inequality
  rw [boundary] at inequality
  have divided : ε^2*(∑ i, (f i)^2) ≤
      ((Fintype.card C.NC:ℝ)*(h:ℝ)^2)*(∑ i, ((1-C.neutralSurvival).mulVec f i)^2) := by
    simpa using inequality
  calc
    (ε^2/((Fintype.card C.NC:ℝ)*(h:ℝ)^2))*(∑ i, (f i)^2) =
        (ε^2*(∑ i, (f i)^2))/((Fintype.card C.NC:ℝ)*(h:ℝ)^2) := by ring
    _ ≤ ∑ i, ((1-C.neutralSurvival).mulVec f i)^2 := (div_le_iff₀ factor).mpr (by nlinarith [divided])

end CompletePacket
end Foundations.Substitutions.Model
