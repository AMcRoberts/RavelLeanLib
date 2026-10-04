import Foundations.Substitutions.GreedyBoundCertificate
import Foundations.Spectral.VandermondeFiniteness
import Foundations.Spectral.SpectralSteinForm
import Foundations.Spectral.RealQuadraticMargin

namespace Foundations.Spectral.RationalLyapunov

open Matrix Foundations.Substitutions Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators

noncomputable def complexPowerEvaluation {n : ℕ} (z : ℂ) (v : Fin n → ℝ) : ℂ :=
  ∑ i, (v i : ℂ)*z^i.val

theorem complexPowerEvaluation_injective {n : ℕ} (f : Fin n → ℂ)
    (hf : Function.Injective f) :
    Function.Injective (fun v : Fin n → ℝ => fun i => complexPowerEvaluation (f i) v) := by
  intro v w h
  have hi := Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hf)
  have hc : (fun i => (v i : ℂ)) = (fun i => (w i : ℂ)) := hi (by
    funext i
    change (∑ j, f i^j.val*(v j : ℂ)) = ∑ j, f i^j.val*(w j : ℂ)
    simpa [complexPowerEvaluation,mul_comm] using congrFun h i)
  funext i
  exact Complex.ofReal_injective (congrFun hc i)

theorem greedyBoundMatrix_entry (rel : List ℤ) (i j : Fin rel.length) :
    greedyBoundMatrix rel i j = if j.val = rel.length-1 then (rel.getD i.val 0 : ℚ)
      else if i.val = j.val+1 then 1 else 0 := by
  unfold greedyBoundMatrix
  rw [Foundations.Spectral.betaCompanionMatrix_apply]
  have hr : zcoeff (rel.map Neg.neg) i.val = -(rel.getD i.val 0) := by
    simp [zcoeff,List.getD_eq_getElem?_getD,List.getElem?_map]
  simp [hr]

theorem companion_evaluation_column (rel : List ℤ) (hn : 0 < rel.length) (z : ℂ)
    (hz : z^rel.length = ∑ i : Fin rel.length, (rel.getD i.val 0 : ℂ)*z^i.val)
    (j : Fin rel.length) :
    (∑ i : Fin rel.length, (greedyBoundMatrix rel i j : ℂ)*z^i.val) = z*z^j.val := by
  by_cases hj : j.val = rel.length-1
  · simp only [greedyBoundMatrix_entry,hj,if_true]
    push_cast
    rw [← hz]
    rw [← pow_succ']
    congr 1
    omega
  · have hsucc : j.val+1 < rel.length := by omega
    rw [Finset.sum_eq_single (⟨j.val+1,hsucc⟩ : Fin rel.length)]
    · simp [greedyBoundMatrix_entry,hj,pow_succ,mul_comm]
    · intro i hi hij
      have hne : i.val ≠ j.val+1 := fun h => hij (Fin.ext h)
      simp [greedyBoundMatrix_entry,hj,hne]
    · simp

theorem companion_evaluation_eigen (rel : List ℤ) (hn : 0 < rel.length) (z : ℂ)
    (hz : z^rel.length = ∑ i : Fin rel.length, (rel.getD i.val 0 : ℂ)*z^i.val)
    (v : Fin rel.length → ℝ) :
    complexPowerEvaluation z (Matrix.mulVec (fun i j => (greedyBoundMatrix rel i j : ℝ)) v) =
      z*complexPowerEvaluation z v := by
  unfold complexPowerEvaluation
  simp only [Matrix.mulVec,dotProduct]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hc := companion_evaluation_column rel hn z hz j
  have h : (∑ i : Fin rel.length,
      ((greedyBoundMatrix rel i j : ℂ)*(v j : ℂ))*z^i.val) =
      (v j : ℂ)*(∑ i : Fin rel.length, (greedyBoundMatrix rel i j : ℂ)*z^i.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h,hc]
  ring

noncomputable def evaluationGram {n : ℕ} (f : Fin n → ℂ) (s : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, s i • (Matrix.vecMulVec (fun k => (f i^k.val).re) (fun k => (f i^k.val).re) +
    Matrix.vecMulVec (fun k => (f i^k.val).im) (fun k => (f i^k.val).im))

theorem evaluationGram_symmetric {n : ℕ} (f : Fin n → ℂ) (s : Fin n → ℝ) :
    (evaluationGram f s).transpose = evaluationGram f s := by
  ext i j
  simp only [evaluationGram,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem evaluationGram_energy {n : ℕ} (f : Fin n → ℂ) (s : Fin n → ℝ) (v : Fin n → ℝ) :
    realMatrixEnergy (evaluationGram f s) v =
      ∑ i, s i*Complex.normSq (complexPowerEvaluation (f i) v) := by
  have houter (a : Fin n → ℝ) : realMatrixEnergy (Matrix.vecMulVec a a) v = (v ⬝ᵥ a)^2 := by
    simp [realMatrixEnergy,Matrix.vecMulVec_mulVec,dotProduct_smul,smul_eq_mul,
      pow_two,dotProduct_comm]
  have hlinear : realMatrixEnergy (evaluationGram f s) v = ∑ i, s i *
      (realMatrixEnergy (Matrix.vecMulVec (fun k => (f i^k.val).re) (fun k => (f i^k.val).re)) v +
       realMatrixEnergy (Matrix.vecMulVec (fun k => (f i^k.val).im) (fun k => (f i^k.val).im)) v) := by
    simp [realMatrixEnergy,evaluationGram,Matrix.sum_mulVec,Matrix.smul_mulVec,
      Matrix.add_mulVec,dotProduct_sum,dotProduct_smul,dotProduct_add,smul_eq_mul,mul_add]
  rw [hlinear]
  apply Finset.sum_congr rfl
  intro i hi
  rw [houter,houter]
  simp [complexPowerEvaluation,Complex.normSq_apply,dotProduct,pow_two]

end Foundations.Spectral.RationalLyapunov
