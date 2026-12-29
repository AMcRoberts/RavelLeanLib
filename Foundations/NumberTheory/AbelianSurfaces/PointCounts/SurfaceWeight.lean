import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceFrames

/-! Check the weight of the marked reading against rational transport. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.Cusp Scalar.Discrete NumberField Matrix
open scoped Classical
noncomputable section

private def turnMatrix (a : ℚ) := a • (1 : Four ℚ) + -Matrix.J (Fin 2) ℚ

private theorem turn_norm (a : ℚ) :
    (turnMatrix a)ᵀ * turnMatrix a = (a^2+1) • (1 : Four ℚ) := by
  rw [turnMatrix,transpose_add,transpose_smul,transpose_one,transpose_neg,J_transpose,neg_neg,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_neg,J_squared,
    neg_neg,smul_neg,smul_smul,add_smul,one_smul,sq]
  abel

private theorem turn_pos (a : ℚ) : a^2+1 ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg a) zero_lt_one).ne'

private def turnPoint (a : ℚ) : Rational ℚ := by
  have inv : (a^2+1)⁻¹ • (turnMatrix a)ᵀ * turnMatrix a = (1 : Four ℚ) := by
    rw [Matrix.smul_mul,turn_norm,inv_smul_smul₀ (turn_pos a)]
  refine ⟨(⟨turnMatrix a,(a^2+1)⁻¹ • (turnMatrix a)ᵀ,mul_eq_one_comm.mp inv,inv⟩,
    Units.mk0 (a^2+1) (turn_pos a)),?_⟩
  have swap : Matrix.J (Fin 2) ℚ * turnMatrix a = turnMatrix a * Matrix.J (Fin 2) ℚ := by
    rw [turnMatrix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul]
  change (turnMatrix a)ᵀ * _ * turnMatrix a = (a^2+1) • _
  rw [Matrix.mul_assoc,swap,← Matrix.mul_assoc,turn_norm,Matrix.smul_mul,Matrix.one_mul]

private def shifted (a : ℚ) := upper (a+a) 0 * turnPoint a * upper (a+a) 0

private def diag2 {R : Type} [CommRing R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a,0;0,b]
private def blocks (a b : ℚ) : Four ℚ := fromBlocks (diag2 a b) 1 (-1) (diag2 a b)

private theorem first_blocks (a : ℚ) : (standard ℚ (turnPoint a)).val = blocks a a := by
  change turnMatrix a = _
  ext i j
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [turnMatrix,Matrix.J,blocks,diag2]

private theorem second_blocks (a : ℚ) : (standard ℚ (shifted a)).val = blocks (-a) a := by
  rw [shifted,map_mul,map_mul,Units.val_mul,Units.val_mul,first_blocks]
  change upperMatrix (a+a) 0 * blocks a a * upperMatrix (a+a) 0 = _
  rw [upperMatrix,blocks,blocks,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [upperPlane,diag2]
  ring

private def basisWeight (a b : ℚ) := diag2 ((a : ℂ) - Complex.I) ((b : ℂ) - Complex.I)

private theorem basis_change (g : Rational ℚ) (a b : ℚ)
    (eq : (standard ℚ g).val = blocks a b) :
    rationalMat g * basisFrame = basisFrame * basisWeight a b := by
  rw [rationalMat,eq,blocks,fromBlocks_map,Matrix.map_neg _ (map_neg _),
    Matrix.map_one _ (map_zero _) (map_one _),basisFrame,fromBlocks_mul_fromRows,
    fromRows_mul]
  apply congrArg₂ Matrix.fromRows
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [basisWeight,diag2,Matrix.mul_apply,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq,add_comm]

private theorem det_separation (a : ℚ) (nz : a ≠ 0) :
    (basisWeight a a).det^2 ≠ (basisWeight (-a) a).det^2 := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast nz
  have n : (a : ℂ) - Complex.I ≠ 0 := by
    intro h
    have r := congrArg Complex.im (sub_eq_zero.mp h)
    simp at r
  have determinant (u v : ℚ) : (basisWeight u v).det = ((u:ℂ)-Complex.I)*((v:ℂ)-Complex.I) := by
    simp [basisWeight,diag2,det_fin_two]
  rw [determinant,determinant,Rat.cast_neg,mul_pow,mul_pow]
  intro e
  have sqeq := mul_right_cancel₀ (pow_ne_zero 2 n) e
  have diff : (a - Complex.I)^2 - (-(a:ℂ) - Complex.I)^2 =
      -4 * (a:ℂ) * Complex.I := by ring
  exact (mul_ne_zero (mul_ne_zero (by norm_num) ha) Complex.I_ne_zero)
    (diff.symm.trans (sub_eq_zero.mpr sqeq))

variable (K : Subgroup FiniteG) (f : sections K) (x y : ℝ)

private theorem value_change (g : Rational ℚ) (a b : ℚ)
    (eq : (standard ℚ g).val = blocks a b)
    (one : f.val (point (origin x y)) 1 = 1) :
    f.val (point (origin x y * archMap ℚ g)) 1 =
      ((multiplier ℚ g).val:ℂ)^3 / (basisWeight a b).det^2 := by
  let u := origin x y
  have changeAt (v : InfinitePlace ℚ) :
      (point (u * archMap ℚ g)).val.1 v = (point u).val.1 v * basisWeight a b := by
    rw [Subsingleton.elim v infinity]
    change movingFrame (u * archMap ℚ g) infinity = movingFrame u infinity * _
    rw [movingFrame,movingFrame,atPlace_mul,rational_read,Matrix.mul_assoc,
      basis_change g a b eq,← Matrix.mul_assoc]
  have mult : (point (u * archMap ℚ g)).val.2 =
      (point u).val.2 * ((multiplier ℚ g).val:ℂ) := by
    have h := mult_left g 1
    change normMultiplier ℚ (archMap ℚ g * 1) =
      ((multiplier ℚ g).val:ℂ) * normMultiplier ℚ 1 at h
    rw [mul_one,map_one,mul_one] at h
    exact (map_mul (normMultiplier ℚ) u _).trans (congrArg _ h)
  have val := f.property.2.2 (point u) (point (u * archMap ℚ g))
    (fun _ => basisWeight a b) _ changeAt mult 1
  change f.val (point u) 1 = 1 at one
  rw [one,mul_one,Fintype.prod_unique] at val
  exact val

/-- A single nontrivial rational shear in the level suffices. -/
theorem weight_requires_shear (a : ℚ) (nz : a ≠ 0)
    (mem : finiteMap ℚ (upper (a+a) 0) ∈ K)
    (one : f.val (point (origin x y)) 1 = 1)
    (left : ∀ b, f.val (point (origin x y)) ((finiteMap ℚ (upper (a+a) 0))⁻¹*b) =
      f.val (point (origin x y)) b) :
    ¬ Continuous (fun g : Arch ℚ => f.val (point g) 1) := by
  intro cont
  have h := frame_equality_of_shear K f x y cont (turnPoint a) (a+a) mem left
  change f.val (point (origin x y * archMap ℚ (shifted a))) 1 = _ at h
  rw [value_change K f x y _ _ _ (second_blocks a) one,
    value_change K f x y _ _ _ (first_blocks a) one] at h
  have same : multiplier ℚ (shifted a) = multiplier ℚ (turnPoint a) := by
    rw [shifted,map_mul,map_mul,show multiplier ℚ (upper (a+a) 0) = 1 from rfl,one_mul,mul_one]
  rw [same,div_eq_mul_inv,div_eq_mul_inv] at h
  have hn : ((multiplier ℚ (turnPoint a)).val : ℂ) ≠ 0 := mu_ne _
  exact det_separation a nz (inv_injective (mul_left_cancel₀ (pow_ne_zero 3 hn) h.symm))

/-- A normalized weight-two frame cannot have the extra left level symmetry
at the distinguished finite profile. Right level invariance is retained. -/
theorem weight_requires_asymmetry (op : IsOpen (K : Set FiniteG))
    (one : f.val (point (origin x y)) 1 = 1)
    (left : ∀ k : K, ∀ b, f.val (point (origin x y)) (k.val*b) = f.val (point (origin x y)) b) :
    ¬ Continuous (fun g : Arch ℚ => f.val (point g) 1) := by
  obtain ⟨a,nz,mem⟩ := integral_shear K op
  exact weight_requires_shear K f x y a nz mem one (left ⟨_,K.inv_mem mem⟩)

theorem joint_left (compact : IsCompact (K : Set FiniteG))
    {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (k : K) (b : FiniteG) :
    jointValue K L (k.val*b) = jointValue K L b := by
  have fixed := stamp_fixed (p := p) (bad := bad) K k 1 b
  rw [Subgroup.coe_one,mul_one] at fixed
  rw [jointValue,map_mul,scale_level K compact _ k.property,one_mul,readStamp,fixed]
  rfl

theorem stamp_not_analytic (op : IsOpen (K : Set FiniteG)) (compact : IsCompact (K : Set FiniteG))
    {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ)
    (mark : f.val (point (origin x y)) = jointValue K L)
    (one : f.val (point (origin x y)) 1 = 1) :
    f ∉ analyticSections K := by
  have left (k : K) (b : FiniteG) :
      f.val (point (origin x y)) (k.val*b) = f.val (point (origin x y)) b := by
    rw [mark,joint_left K compact L]
  intro hol
  exact weight_requires_asymmetry K f x y op one left (analytic_cont K ⟨f,hol⟩ 1)

end
end Foundations.NumberTheory.AbelianSurfaces.ATG

namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.Discrete ATG
open scoped Classical
noncomputable section

variable (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)]

/-- The part lost by reading only a double-coset mean. -/
def variation (f : sections K) (z : FrameOrbit ℚ) (b : FiniteG) :=
  f.val z b - ATG.average K (f.val z) (f.property.2.1 z) b

theorem variation_exact (f : sections K) (z : FrameOrbit ℚ) (w : List FiniteG) :
    ∑ i, variation K f z (endpoint K w i) = 0 := by
  unfold variation
  rw [Finset.sum_sub_distrib,average_preserves K _ _ _ (history_transport K w),sub_self]

/-- A continuous normalized weight-two reading must distinguish sheets
of at least one cell. The witness persists at every later cutoff. -/
theorem variation_required (op : IsOpen (K : Set FiniteG)) (f : analyticSections K)
    (x y : ℝ) (one : f.val.val (point (origin x y)) 1 = 1) :
    ∃ i : Slot K, (∀ n ≥ cellIndex K op i.1, i ∈ window K op n) ∧
      variation K f.val (point (origin x y)) (position K i) ≠ 0 := by
  let z := point (origin x y)
  by_contra empty
  have equal (b : FiniteG) :
      f.val.val z b = ATG.average K (f.val.val z) (f.val.property.2.1 z) b := by
    obtain ⟨i,⟨_,k,eq⟩,_⟩ := covers K op b
    have zero : variation K f.val z (position K i) = 0 :=
      by_contra fun ne => empty ⟨i,fun n hn => (in_window K op n i).mpr hn,ne⟩
    rw [eq,f.val.property.2.1 z _ _ k.property,average_right K _ _ _ _ k.property]
    exact sub_eq_zero.mp zero
  have left (k : K) (b : FiniteG) : f.val.val z (k.val*b) = f.val.val z b :=
    (equal _).trans ((average_left K _ _ b _ k.property).trans (equal b).symm)
  exact weight_requires_asymmetry K f.val x y op one left (analytic_cont K f 1)

theorem stamp_uniform (compact : IsCompact (K : Set FiniteG)) (f : sections K)
    (z : FrameOrbit ℚ) {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (mark : f.val z = jointValue K L) (b : FiniteG) :
    variation K f z b = 0 := by
  apply sub_eq_zero.mpr
  symm
  apply average_bi
  intro a k hk
  rw [mark]
  exact joint_left K compact L ⟨k,hk⟩ a

#print axioms ATG.weight_requires_asymmetry
#print axioms ATG.stamp_not_analytic
#print axioms variation_required
#print axioms variation_exact
#print axioms stamp_uniform
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
