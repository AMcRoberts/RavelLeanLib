/- Ravel Project, various models
Specialization of the tests at a determining point. A linear combination
of commuting tests may separate the quotient reading from all the
singleton spectra. Compute the separator without dividing by its value. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.JetKernel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RankLift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Polynomial
variable {R K T V W L Q : Type} [CommRing R] [Field K] [Fintype T]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def combine (a : T → Matrix V V K) (x : T → K) := ∑ i, x i • a i

/-- Coefficient operation for left multiplication by the separating test. -/
def next (table : T → T → K) (x : T → K) (j : T) := ∑ i, x i * table i j

theorem next_eq (a : T → Matrix V V K) (B : Matrix V V K) (table : T → T → K)
    (mul : ∀ i, combine a (table i) = B * a i) (x : T → K) :
    combine a (next table x) = B * combine a x := by
  simp only [combine,next,Finset.sum_smul,mul_smul,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  exact congrArg (x i • ·) (mul i)

def evalWords (one : T → K) (table : T → T → K) (P : K[X]) (j : T) :=
  ∑ n ∈ P.support, P.coeff n * (next table)^[n] one j

theorem powers (a : T → Matrix V V K) (B : Matrix V V K) (one : T → K) (table : T → T → K)
    (id : combine a one = 1) (mul : ∀ i, combine a (table i) = B * a i) (n : ℕ) :
    combine a ((next table)^[n] one) = B ^ n := by
  induction n with
  | zero => simpa using id
  | succ n ih => rw [Function.iterate_succ_apply',next_eq a B table mul,ih,pow_succ']

theorem evalWords_eq (a : T → Matrix V V K) (B : Matrix V V K) (one : T → K) (table : T → T → K)
    (id : combine a one = 1) (mul : ∀ i, combine a (table i) = B * a i) (P : K[X]) :
    combine a (evalWords one table P) = aeval B P := by
  simp only [combine,evalWords,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum,map_mul,aeval_C,map_pow,aeval_X,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul]
  exact congrArg (P.coeff i • ·) (powers a B one table id mul i)

theorem eval_reading (a : Matrix V V K) (r : K) (f : (V → K) →ₗ[K] K)
    (eig : ∀ x, f (a *ᵥ x) = r * f x) (P : K[X]) (x : V → K) :
    f (aeval a P *ᵥ x) = P.eval r * f x := by
  induction P using Polynomial.induction_on with
  | C b => rw [aeval_C,scalar_col,map_smul,eval_C,smul_eq_mul]
  | add p q hp hq => rw [map_add,add_mulVec,map_add,hp,hq,eval_add,add_mul]
  | monomial n b ih =>
    rw [show C b * X^(n+1) = X * (C b * X^n) by ring,map_mul,aeval_X,
      ← mulVec_mulVec,eig,ih,eval_mul (p := X),eval_X,mul_assoc]

omit [DecidableEq V] in
theorem read_product (φ : R →+* K) (a : T → Matrix V V R) (o : Matrix Q V R)
    (b : Q) (x : T → K) (v : V → K) :
    readRow φ (outputRows a o b) (fun p => x p.1 * v p.2) =
      (o.map φ *ᵥ combine (fun i => (a i).map φ) x *ᵥ v) b := by
  rw [mulVec_mulVec]
  simp only [readRow,outputRows,dotProduct,Function.comp_apply,Fintype.sum_prod_type,
    combine,Matrix.mul_sum,Matrix.mul_smul,← Matrix.map_mul,mulVec,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq V] in
theorem horizontal (f : (V → K) →ₗ[K] K) (nz : f ≠ 0) (h : L → Matrix V V K)
    [Fintype L] (comm : ∀ i j, h i * h j = h j * h i)
    (idem : ∀ i, h i * h i = h i) (kills : ∀ i x, f (h i *ᵥ x) = 0) :
    ∃ v, f v ≠ 0 ∧ ∀ i, h i *ᵥ v = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! z
    exact nz (LinearMap.ext z)
  obtain ⟨y,hy,_,horiz⟩ := horizontal_lift (⊥ : Ideal K) 1 f (fun i => (h i).mulVecLin)
    (fun i j x => by simp only [mulVecLin_apply,mulVec_mulVec,comm i j])
    (fun i x _ => by simp only [mulVecLin_apply,mulVec_mulVec,idem])
    kills x (by simp) Finset.univ
  exact ⟨y,hy ▸ hx,fun i => horiz i (Finset.mem_univ _)⟩

end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
