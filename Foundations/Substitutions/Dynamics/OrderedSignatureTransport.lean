import Mathlib
import Foundations.Substitutions.Dynamics.OrderedWordCarrier
import Foundations.Substitutions.Dynamics.SubstitutionMagnusSpectrum

/-!
# All-order source signatures and higher-order resonances

The signature product (1+X_a) retains every ordered subsequence coefficient.
Its substitution and actual prefix laws are proved by induction on literal
words, uniformly in the alphabet and substitution. No NC extraction follows
from this ambient carrier alone.
-/
namespace Foundations.Substitutions.Dynamics.OrderedSignatureTransport

open Foundations.WordSubstitution

variable {R A : Type*} [CommRing R]

noncomputable def signature (w : List A) : FreeAlgebra R A :=
  (w.map fun a => 1+FreeAlgebra.ι R a).prod

theorem signature_nil : signature ([] : List A)=(1 : FreeAlgebra R A) := rfl

theorem signature_cons (a : A) (w : List A) :
    signature (a::w)=(1+FreeAlgebra.ι R a)*signature w := rfl

theorem signature_append (u v : List A) :
    (signature (u++v) : FreeAlgebra R A)=signature u*signature v := by
  simp only [signature,List.map_append,List.prod_append]

noncomputable def substitutionAction (σ : Substitution A) :
    FreeAlgebra R A →ₐ[R] FreeAlgebra R A :=
  FreeAlgebra.lift R (fun a => signature (σ a)-1)

theorem signature_substitute (σ : Substitution A) (w : List A) :
    (signature (substituteWord σ w) : FreeAlgebra R A)=
      substitutionAction σ (signature w) := by
  induction w with
  | nil => simp [substituteWord,signature]
  | cons a w ih =>
    change signature (σ a++substituteWord σ w)=_
    rw [signature_append,ih,signature_cons,map_mul,map_add,map_one]
    simp [substitutionAction,FreeAlgebra.lift_ι_apply]

theorem signature_prefix_update (σ : Substitution A) (digit w : List A) :
    (signature (OrderedWordCarrier.prefixUpdate σ digit w) : FreeAlgebra R A)=
      substitutionAction σ (signature w)*signature digit := by
  rw [OrderedWordCarrier.prefixUpdate,signature_append,signature_substitute]

/-- Identify the integer specialization with the EXISTING native Magnus
construction, whose all-degree coefficient blocks are already proved. -/
theorem signature_int_native (w : List A) :
    (signature w : FreeAlgebra ℤ A)=SubstitutionMagnus.signature w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [signature_cons,SubstitutionMagnus.signature_cons,ih]

theorem substitutionAction_int_native (σ : Substitution A) :
    (substitutionAction σ : FreeAlgebra ℤ A →ₐ[ℤ] FreeAlgebra ℤ A)=
      SubstitutionMagnus.action σ := by
  apply FreeAlgebra.hom_ext
  funext a
  simp [Function.comp_def,substitutionAction,FreeAlgebra.lift_ι_apply,
    signature_int_native,SubstitutionMagnus.action_generator]

section Eigenmodes
variable {B : Type*} [Ring B] [Algebra R B]

def bracket (x y : B) : B := x*y-y*x

theorem bracket_eigen (T : B →ₐ[R] B) (x y : B) (a b : R)
    (hx : T x=a • x) (hy : T y=b • y) :
    T (bracket x y)=(a*b) • bracket x y := by
  simp only [bracket,map_sub,map_mul,hx,hy,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_sub]
  rw [mul_comm b a]

def repeatedBracket (x y : B) : ℕ → B
  | 0 => y
  | n+1 => bracket x (repeatedBracket x y n)

/-- The induction law for an unbounded hierarchy of order-only modes. -/
theorem repeatedBracket_eigen (T : B →ₐ[R] B) (x y : B) (a b : R)
    (hx : T x=a • x) (hy : T y=b • y) (n : ℕ) :
    T (repeatedBracket x y n)=(a^n*b) • repeatedBracket x y n := by
  induction n with
  | zero => simpa [repeatedBracket] using hy
  | succ n ih =>
    change T (bracket x (repeatedBracket x y n))=_
    rw [bracket_eigen T x _ a _ hx ih]
    congr 1
    ring

/-- Degree four has a Perron-rate candidate whenever the three eigenvalues
have product one. This blocks extrapolating the degree-two exclusion. -/
theorem fourth_order_eigen (T : B →ₐ[R] B) (x y z : B) (a b c : R)
    (hx : T x=a • x) (hy : T y=b • y) (hz : T z=c • z) :
    T (bracket (bracket x y) (bracket x z))=
      (a*(a*b*c)) • bracket (bracket x y) (bracket x z) := by
  rw [bracket_eigen T _ _ (a*b) (a*c)
    (bracket_eigen T x y a b hx hy) (bracket_eigen T x z a c hx hz)]
  congr 1
  ring

theorem fourth_order_resonance (T : B →ₐ[R] B) (x y z : B) (a b c : R)
    (hx : T x=a • x) (hy : T y=b • y) (hz : T z=c • z)
    (volume : a*b*c=1) :
    T (bracket (bracket x y) (bracket x z))=
      a • bracket (bracket x y) (bracket x z) := by
  rw [fourth_order_eigen T x y z a b c hx hy hz,volume,mul_one]

end Eigenmodes

section Nonzero
variable [Nontrivial R]

noncomputable def diagonalAction (a b c : R) :
    FreeAlgebra R (Fin 3) →ₐ[R] FreeAlgebra R (Fin 3) :=
  FreeAlgebra.lift R (fun i => (![a,b,c] i) • FreeAlgebra.ι R i)

noncomputable def fourthOrder : FreeAlgebra R (Fin 3) :=
  bracket (bracket (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 1))
    (bracket (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 2))

theorem fourthOrder_action (a b c : R) :
    diagonalAction a b c fourthOrder=(a*(a*b*c)) • fourthOrder := by
  apply fourth_order_eigen
  all_goals simp [diagonalAction,FreeAlgebra.lift_ι_apply]

theorem fourthOrder_unit_resonance (a b c : R) (volume : a*b*c=1) :
    diagonalAction a b c fourthOrder=a • fourthOrder := by
  rw [fourthOrder_action,volume,mul_one]

/-- A concrete matrix evaluation checks that the fourth-order Lie word is
nonzero; no independence of formal noncommutative monomials is assumed. -/
theorem fourthOrder_nonzero : (fourthOrder : FreeAlgebra R (Fin 3))≠0 := by
  let X : Matrix (Fin 5) (Fin 5) R :=
    !![0,1,0,0,0;0,0,0,0,0;0,0,0,1,0;0,0,0,0,0;0,0,0,0,0]
  let Y : Matrix (Fin 5) (Fin 5) R :=
    !![0,0,0,0,0;0,0,1,0,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,0]
  let Z : Matrix (Fin 5) (Fin 5) R :=
    !![0,0,0,0,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,1;0,0,0,0,0]
  let evaluate := FreeAlgebra.lift R (![X,Y,Z])
  have he : evaluate fourthOrder=bracket (bracket X Y) (bracket X Z) := by
    simp [evaluate,fourthOrder,bracket,FreeAlgebra.lift_ι_apply]
  intro zero
  have entry := congrArg (fun Q : Matrix (Fin 5) (Fin 5) R => Q 0 4) he
  rw [zero,map_zero] at entry
  norm_num [bracket,X,Y,Z,Matrix.mul_apply,Fin.sum_univ_succ] at entry
  change (0 : R)=1 at entry
  exact zero_ne_one entry

/-- Every degree in the repeated-bracket hierarchy is nonzero. Evaluation
at a diagonal projector and a matrix unit proves this uniformly by induction. -/
theorem repeatedBracket_nonzero (n : ℕ) :
    repeatedBracket (FreeAlgebra.ι R (0 : Fin 2)) (FreeAlgebra.ι R 1) n≠0 := by
  let X : Matrix (Fin 2) (Fin 2) R := !![1,0;0,0]
  let Y : Matrix (Fin 2) (Fin 2) R := !![0,1;0,0]
  let evaluate := FreeAlgebra.lift R (![X,Y])
  have he (k : ℕ) :
      evaluate (repeatedBracket (FreeAlgebra.ι R (0 : Fin 2)) (FreeAlgebra.ι R 1) k)=Y := by
    induction k with
    | zero => simp [evaluate,repeatedBracket,FreeAlgebra.lift_ι_apply]
    | succ k ih =>
      change evaluate (bracket _ _)=Y
      simp only [bracket,map_sub,map_mul,ih]
      simp only [evaluate,FreeAlgebra.lift_ι_apply,Matrix.cons_val_zero]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [X,Y,Matrix.mul_apply,Fin.sum_univ_two]
  intro zero
  have hy := he n
  rw [zero,map_zero] at hy
  have entry := congrArg (fun Q : Matrix (Fin 2) (Fin 2) R => Q 0 1) hy
  change (0 : R)=1 at entry
  exact zero_ne_one entry

end Nonzero

end Foundations.Substitutions.Dynamics.OrderedSignatureTransport
