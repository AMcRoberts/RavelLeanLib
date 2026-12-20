/- Ravel Project, various models
Modularity of abelian surfaces over Q, cor:native-old-character-comparison.
A commuting unipotent correction preserves the entire characteristic
polynomial. The proof uses no eigenspace splitting or division by ranks. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
open Matrix Polynomial
variable {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

omit [IsDomain R] in
theorem nil_product {A N : Matrix ι ι R} (c : Commute A N) (nil : IsNilpotent N) :
    IsNilpotent (A*N) := by
  obtain ⟨k,hk⟩ := nil
  exact ⟨k,by rw [c.mul_pow,hk,mul_zero]⟩

theorem det_perturb (A N : Matrix ι ι R) (nz : A.det ≠ 0)
    (c : Commute A N) (nil : IsNilpotent N) : (A-N).det = A.det := by
  have cancel {U V : Matrix ι ι R} (h : A * U = A * V) : U = V := by
    have e := congrArg (fun X => A.adjugate * X) h
    simp only [← Matrix.mul_assoc,adjugate_mul,smul_mul_assoc,one_mul] at e
    ext i j
    exact mul_left_cancel₀ nz (congrArg (fun X : Matrix ι ι R => X i j) e)
  have ca : Commute A.adjugate N := by
    apply cancel
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,c.eq,Matrix.mul_assoc N,mul_adjugate,
      smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have hnil := nil_product ca nil
  have ch : (A.adjugate*N).charpoly = X ^ Fintype.card ι :=
    sub_eq_zero.mp (IsReduced.eq_zero _ (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil))
  have e := congrArg (Polynomial.eval A.det) ch
  rw [eval_charpoly,eval_pow,eval_X] at e
  have sc : scalar ι A.det = A.det • (1 : Matrix ι ι R) := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  apply mul_left_cancel₀ (show A.adjugate.det ≠ 0 by rw [det_adjugate]; exact pow_ne_zero _ nz)
  rw [← Matrix.det_mul,← Matrix.det_mul,mul_sub,adjugate_mul,← sc,e,sc,det_smul,det_one,mul_one]

theorem characteristic_perturb (W N : Matrix ι ι R) (c : Commute W N)
    (nil : IsNilpotent N) : (W+N).charpoly = W.charpoly := by
  let f : Matrix ι ι R →+* Matrix ι ι R[X] := (C : R →+* R[X]).mapMatrix
  have eq : (W+N).charmatrix = W.charmatrix - f N := by
    rw [charmatrix,charmatrix,map_add,sub_add_eq_sub_sub]
  have cm : Commute W.charmatrix (f N) := by
    exact (Matrix.scalar_commute X (Commute.all X) (f N)).sub_left (c.map f)
  rw [Matrix.charpoly,eq]
  exact det_perturb _ _ (Matrix.charpoly_monic W).ne_zero cm (nil.map f)

/-- Q is the positive-degree tail of the unipotent polynomial after
factoring out N. This also covers truncated exponentials. -/
theorem inertia_charpoly (W N : Matrix ι ι R) (c : Commute W N)
    (nil : IsNilpotent N) (Q : R[X]) :
    (W * (1 + N * aeval N Q)).charpoly = W.charpoly := by
  have hq : Commute W (aeval N Q) := by
    induction Q using Polynomial.induction_on' with
    | add _ _ ha hb => rw [map_add]; exact ha.add_right hb
    | monomial m a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      exact (show Commute W (algebraMap R _ a) from (Algebra.commutes a W).symm).mul_right (c.pow_right _)
  have hn : Commute N (aeval N Q) := by
    simpa only [aeval_X] using (Commute.all (X : R[X]) Q).map (aeval N)
  have cm := c.mul_right hq
  rw [mul_add,mul_one]
  apply characteristic_perturb _ _ ((Commute.refl W).mul_right cm)
  apply nil_product cm
  rw [hn.eq]
  exact nil_product hn.symm nil

omit [IsDomain R] in
/-- The good coefficient system is recovered over the full integral
image from a jointly separating family of captures. -/
theorem inertia_descent {D : Type} {K : D → Type} [∀ d, CommRing (K d)] [∀ d, IsDomain (K d)]
    (read : ∀ d, R →+* K d) (sep : ∀ x : R, (∀ d, read d x = 0) → x = 0)
    (M : Matrix ι ι R) (P : R[X]) (W N : ∀ d, Matrix ι ι (K d)) (Q : ∀ d, (K d)[X])
    (comm : ∀ d, Commute (W d) (N d)) (nil : ∀ d, IsNilpotent (N d))
    (act : ∀ d, M.map (read d) = W d * (1 + N d * aeval (N d) (Q d)))
    (weil : ∀ d, (W d).charpoly = P.map (read d)) : M.charpoly = P := by
  ext i
  apply sub_eq_zero.mp
  apply sep
  intro d
  rw [map_sub,← coeff_map,← coeff_map,← Matrix.charpoly_map,act,
    inertia_charpoly _ _ (comm d) (nil d),weil,sub_self]

/-- Spin weights in the order (a c, a b c, c, b c) on the dual torus. -/
def spin {D : Type} [CommGroup D] (a b c : D) : Fin 4 → D :=
  ![a*c,a*b*c,c,b*c]

theorem spin_pair {D : Type} [CommGroup D] (x y : D) :
    spin (x*y) (x⁻¹*y) y⁻¹ = ![x,y,y⁻¹,x⁻¹] := by
  funext i
  fin_cases i <;> simp [spin,mul_assoc,mul_left_comm,mul_comm]

/-- Neither a choice of ordering of the four roots nor the choice of
a common basis affects the characteristic polynomial. -/
theorem spin_inertia {K : Type} [Field K] (x y : Kˣ) (w : Equiv.Perm (Fin 4))
    (U : (Matrix (Fin 4) (Fin 4) K)ˣ) (N : Matrix (Fin 4) (Fin 4) K) (Q : K[X])
    (nil : IsNilpotent N)
    (comm : Commute (diagonal (fun i => (↑(spin (x*y) (x⁻¹*y) y⁻¹ (w i)) : K))) N) :
    let W := diagonal (fun i => (↑(spin (x*y) (x⁻¹*y) y⁻¹ (w i)) : K))
    (U.val * (W * (1 + N * aeval N Q)) * U.val⁻¹).charpoly =
      ∏ i : Fin 4, (X - C (↑(![x,y,y⁻¹,x⁻¹] i) : K)) := by
  dsimp only
  rw [charpoly_units_conj,inertia_charpoly _ _ comm nil,charpoly_diagonal,spin_pair]
  exact Equiv.prod_comp w (fun i => X - C (↑(![x,y,y⁻¹,x⁻¹] i) : K))


omit [IsDomain R] in
/-- Integral coefficient equations for a single inertia element.
Every capture can choose its own Weyl ordering, frame, monodromy and
polynomial correction. No characteristic polynomial equality at any
capture is an input. -/
theorem integral_spin {D : Type} {K : D → Type} [∀ d, Field (K d)]
    (read : ∀ d, R →+* K d) (sep : ∀ x : R, (∀ d, read d x = 0) → x = 0)
    (M : Matrix (Fin 4) (Fin 4) R) (x y : Rˣ)
    (w : D → Equiv.Perm (Fin 4)) (U : ∀ d, (Matrix (Fin 4) (Fin 4) (K d))ˣ)
    (N : ∀ d, Matrix (Fin 4) (Fin 4) (K d)) (Q : ∀ d, (K d)[X])
    (nil : ∀ d, IsNilpotent (N d))
    (comm : ∀ d, Commute (diagonal (fun i =>
      read d (↑(![x,y,y⁻¹,x⁻¹] (w d i)) : R))) (N d))
    (act : ∀ d, M.map (read d) = (U d).val *
      (diagonal (fun i => read d (↑(![x,y,y⁻¹,x⁻¹] (w d i)) : R)) *
      (1 + N d * aeval (N d) (Q d))) * (U d).val⁻¹) :
    M.charpoly = ∏ i : Fin 4, (X - C (↑(![x,y,y⁻¹,x⁻¹] i) : R)) := by
  ext j
  apply sub_eq_zero.mp
  apply sep
  intro d
  rw [map_sub,← coeff_map,← coeff_map,← Matrix.charpoly_map,act,
    charpoly_units_conj,inertia_charpoly _ _ (comm d) (nil d),charpoly_diagonal,
    sub_eq_zero,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  apply congrArg (fun P : (K d)[X] => P.coeff j)
  exact Equiv.prod_comp (w d) (fun i => X - C (read d (↑(![x,y,y⁻¹,x⁻¹] i) : R)))

end Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
