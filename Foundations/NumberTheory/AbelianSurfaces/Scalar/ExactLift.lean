/- Ravel Project, various models
See docs/AbelianSurfaces.md. Exactness of a finite free column over
a local ring and after arbitrary base change, from residue exactness. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Resolution
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section
variable {K : Type} [Field K]

/-- Generalized inverse over the residue field. -/
theorem section_on_image {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) :
    ∃ g : Y →ₗ[K] X, ∀ v, f (g (f v)) = f v := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  refine ⟨s.comp p,fun v => ?_⟩
  have proj : p (f v) = f.rangeRestrict v := LinearMap.congr_fun hp (f.rangeRestrict v)
  rw [LinearMap.comp_apply,proj]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))

theorem residue_homotopy {X Y Z : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (a : X →ₗ[K] Y) (b : Y →ₗ[K] Z)
    (exactAt : ∀ y, b y = 0 → ∃ x, a x = y) :
    ∃ (h : Y →ₗ[K] X) (k : Z →ₗ[K] Y), a.comp h + k.comp b = LinearMap.id := by
  obtain ⟨s,hs⟩ := section_on_image a
  obtain ⟨k,hk⟩ := section_on_image b
  refine ⟨s.comp (LinearMap.id - k.comp b),k,?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx⟩ := exactAt (y-k (b y)) (by rw [map_sub,hk,sub_self])
  change a (s (y-k (b y))) + k (b y) = y
  have fix := hs x
  rw [hx] at fix
  rw [fix,sub_add_cancel]

variable {R I J L : Type} [CommRing R]
    [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem matrix_homotopy (a : Matrix J I K) (b : Matrix L J K)
    (exactAt : ∀ y, b *ᵥ y = 0 → ∃ x, a *ᵥ x = y) :
    ∃ (h : Matrix I J K) (k : Matrix J L K), a*h+k*b=1 := by
  obtain ⟨h,k,eq⟩ := residue_homotopy a.toLin' b.toLin' exactAt
  refine ⟨h.toMatrix',k.toMatrix',?_⟩
  simpa only [map_add,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,
    LinearMap.toMatrix'_toLin'] using congrArg LinearMap.toMatrix' eq

open Polynomial

omit [DecidableEq I] [DecidableEq L] in
/-- Positive powers of the lifted homotopy sum still have the form
A H + G B because B A = 0. -/
theorem positive_power (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (H : Matrix I J R) (G : Matrix J L R) (k : ℕ) :
    ∃ (h : Matrix I J R) (g : Matrix J L R),
      (A*H+G*B)^(k+1) = A*h + g*B := by
  induction k with
  | zero => exact ⟨H,G,by rw [pow_one]⟩
  | succ k ih =>
    obtain ⟨h,g,e⟩ := ih
    refine ⟨h*(A*H+G*B),g*B*G,?_⟩
    rw [pow_succ,e,add_mul,Matrix.mul_assoc A,mul_add (g*B),
      ← Matrix.mul_assoc (g*B) A,Matrix.mul_assoc g B A,chain,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,Matrix.mul_assoc (g*B)]

omit [DecidableEq I] [DecidableEq L] in
theorem polynomial_homotopy (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (H : Matrix I J R) (G : Matrix J L R) (P : R[X]) :
    let U := A*H+G*B
    ∃ (h : Matrix I J R) (g : Matrix J L R), aeval U P * U = A*h + g*B := by
  intro U
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨h,g,e⟩ := ih
    obtain ⟨h',g',e'⟩ := jh
    exact ⟨h+h',g+g',by rw [map_add,add_mul,e,e',Matrix.mul_add,Matrix.add_mul]; abel⟩
  | monomial k r =>
    obtain ⟨h,g,e⟩ := positive_power A B chain H G k
    refine ⟨r • h,r • g,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
      Matrix.mul_assoc,← pow_succ,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
    change r • (A*H+G*B)^(k+1) = _
    rw [e,smul_add,Matrix.mul_smul,Matrix.smul_mul]
omit [DecidableEq I] [DecidableEq L] in

/-- A unit determinant turns the lifted homotopy sum into a literal
identity by Cayley–Hamilton, including over rings with nilpotents. -/
theorem normalize_homotopy (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (H : Matrix I J R) (G : Matrix J L R) (unit : IsUnit (A*H+G*B).det) :
    ∃ (h : Matrix I J R) (g : Matrix J L R), A*h + g*B = 1 := by
  let U := A*H+G*B
  have cu : IsUnit (U.charpoly.coeff 0) := by
    change IsUnit U.det at unit
    rw [Matrix.det_eq_sign_charpoly_coeff] at unit
    exact isUnit_of_mul_isUnit_right unit
  obtain ⟨h,g,e⟩ := polynomial_homotopy A B chain H G U.charpoly.divX
  have z := congrArg (aeval U) (divX_mul_X_add U.charpoly)
  rw [map_add,map_mul,aeval_X,aeval_C,Matrix.aeval_self_charpoly,
    Algebra.algebraMap_eq_smul_one] at z
  have f : A*h + g*B = -(U.charpoly.coeff 0 • (1 : Matrix J J R)) :=
    e.symm.trans (eq_neg_of_add_eq_zero_left z)
  obtain ⟨u,hu⟩ := cu
  refine ⟨(-↑u⁻¹ : R) • h,(-↑u⁻¹ : R) • g,?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,f,← hu,neg_smul,smul_neg,
    neg_neg,smul_smul,Units.inv_mul,one_smul]

/-- The residue section gives an integral contraction without any
Artinian restriction. -/
theorem lift_contraction (φ : R →+* K)
    (onto : Function.Surjective φ) (units : ∀ a, φ a ≠ 0 → IsUnit a)
    (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (exactAt : ∀ y, B.map φ *ᵥ y = 0 → ∃ x, A.map φ *ᵥ x = y) :
    ∃ (h : Matrix I J R) (g : Matrix J L R), A*h + g*B = 1 := by
  obtain ⟨h,k,eq⟩ := matrix_homotopy (A.map φ) (B.map φ) exactAt
  choose s hs using onto
  let H := h.map s
  let G := k.map s
  let U := A*H+G*B
  have redH : H.map φ = h := by ext i j; exact hs _
  have redG : G.map φ = k := by ext i j; exact hs _
  have red : φ.mapMatrix U = 1 := by
    unfold U
    rw [map_add]
    change (A*H).map φ + (G*B).map φ = 1
    rw [Matrix.map_mul,Matrix.map_mul,redH,redG]
    exact eq
  apply normalize_homotopy A B chain H G
  apply units
  change φ U.det ≠ 0
  rw [RingHom.map_det,red,det_one]
  exact one_ne_zero

omit [DecidableEq I] [DecidableEq L] in
theorem contraction_exact (A : Matrix J I R) (B : Matrix L J R)
    (h : Matrix I J R) (g : Matrix J L R) (eq : A*h + g*B = 1) :
    ∀ y, B *ᵥ y = 0 → ∃ x, A *ᵥ x = y := by
  intro y hy
  refine ⟨h *ᵥ y,?_⟩
  have e := congrArg (fun T : Matrix J J R => T *ᵥ y) eq
  simp only [add_mulVec,← mulVec_mulVec,hy,mulVec_zero,add_zero,one_mulVec] at e
  exact e

theorem exact_lift (φ : R →+* K)
    (onto : Function.Surjective φ) (units : ∀ a, φ a ≠ 0 → IsUnit a)
    (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (exactAt : ∀ y, B.map φ *ᵥ y = 0 → ∃ x, A.map φ *ᵥ x = y) :
    ∀ y, B *ᵥ y = 0 → ∃ x, A *ᵥ x = y := by
  obtain ⟨h,g,e⟩ := lift_contraction φ onto units A B chain exactAt
  exact contraction_exact A B h g e

theorem exact_after_change (φ : R →+* K)
    (onto : Function.Surjective φ) (units : ∀ a, φ a ≠ 0 → IsUnit a)
    (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (exactAt : ∀ y, B.map φ *ᵥ y = 0 → ∃ x, A.map φ *ᵥ x = y) :
    ∀ {S : Type} [CommRing S] (f : R →+* S) y,
      B.map f *ᵥ y = 0 → ∃ x, A.map f *ᵥ x = y := by
  intro S _ f
  obtain ⟨h,g,e⟩ := lift_contraction φ onto units A B chain exactAt
  apply contraction_exact _ _ (h.map f) (g.map f)
  have r := congrArg f.mapMatrix e
  rw [map_add,map_one] at r
  rw [← Matrix.map_mul,← Matrix.map_mul]
  exact r

/-- Construct the next column correction from its reduced three-term
complex. Only the leading symbols are used. -/
theorem cancel_from_residue (φ : R →+* K)
    (onto : Function.Surjective φ) (units : ∀ a, φ a ≠ 0 → IsUnit a)
    (A : Matrix J I R) (B : Matrix L J R) (chain : B*A=0)
    (exactAt : ∀ y, B.map φ *ᵥ y = 0 → ∃ x, A.map φ *ᵥ x = y)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (d : X →+ Y) (cycles : AddSubgroup Y)
    (F : ℕ → AddSubgroup X) (G : ℕ → AddSubgroup Y) (j : ℕ)
    (source : X →+ (I → R)) (target : Y →+ (J → R))
    (surj : ∀ x, ∃ v ∈ F j, source v = x)
    (symb : ∀ v ∈ F j, target (d v) = A *ᵥ source v)
    (cycle : ∀ y ∈ G j, y ∈ cycles → B *ᵥ target y = 0)
    (zero : ∀ y ∈ G j, target y = 0 → y ∈ G (j+1))
    (preserve : ∀ v ∈ F j, d v ∈ G j) :
    ∀ y ∈ G j, y ∈ cycles → ∃ x ∈ F j, y - d x ∈ G (j+1) := by
  intro y hy cy
  obtain ⟨x,hx⟩ := exact_lift φ onto units A B chain exactAt (target y) (cycle y hy cy)
  obtain ⟨v,hv,sv⟩ := surj x
  exact ⟨v,hv,zero _ ((G j).sub_mem hy (preserve v hv))
    (by rw [map_sub,symb v hv,sv,hx,sub_self])⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
