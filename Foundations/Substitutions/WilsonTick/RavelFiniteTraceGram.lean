import Mathlib

/-! # Finite Hankel compression with a possibly singular Gram matrix -/
namespace Foundations.Substitutions.WilsonTick
open scoped MatrixOrder
noncomputable section

def cutForm (a : ℕ → ℝ) (d m : ℕ) : Prop :=
  ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * (a (i.val+j.val+d) * x j)

theorem cut_gram {a : ℕ → ℝ} {m : ℕ} (h : cutForm a 2 (m+1)) :
    ∃ v : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)),
      ∀ i j, inner ℝ (v i) (v j) = a (i.val+j.val+2) := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i j => a (i.val+j.val+2)
  have ha : A.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [A,Matrix.conjTranspose_apply,add_comm j.val i.val]
    · intro x
      simpa only [star_trivial,Matrix.mulVec,dotProduct,A,Matrix.of_apply,Finset.mul_sum] using h x
  let B := CFC.sqrt A
  have eq : B.conjTranspose * B = A := by
    have self : B.conjTranspose = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    rw [self]
    exact CFC.sqrt_mul_sqrt_self A ha.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i),fun i j => ?_⟩
  change _ = A i j
  rw [← eq,Matrix.mul_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  change inner ℝ (B k i) (B k j) = _
  simp [Matrix.conjTranspose_apply,mul_comm]

section Shift
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ℕ} {a : ℕ → ℝ}

def assemble (v : Fin m → E) : (Fin m → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

theorem assemble_inner (v w : Fin m → E) (x y : Fin m → ℝ) :
    inner ℝ (assemble v x) (assemble w y) =
      ∑ i, ∑ j, x i * (inner ℝ (v i) (w j) * y j) := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk, sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem compress_shift (v : Fin (m+1) → E)
    (gram : ∀ i j, inner ℝ (v i) (v j) = a (i.val+j.val+2)) (hs : cutForm a 3 m) :
    let D := assemble (fun i : Fin m => v i.castSucc)
    let S := D.range
    ∃ T : Module.End ℝ S, T.IsSymmetric ∧ (∀ u, 0 ≤ inner ℝ (T u) u) ∧
      ∃ w : Fin m → S, (∀ i, (w i).val = v i.castSucc) ∧
        ∀ i j, inner ℝ (T (w i)) (w j) = a (i.val+j.val+3) ∧
          (i.val+1 = j.val → T (w i) = w j) := by
  let D := assemble (fun i : Fin m => v i.castSucc)
  let R := assemble (fun i : Fin m => v i.succ)
  let S := D.range
  obtain ⟨J,hJ⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have right (x : S) : D (J x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hJ x)
  let T : Module.End ℝ S := S.orthogonalProjectionOnto.toLinearMap.comp (R.comp J)
  have mixed (x y) : inner ℝ (R x) (D y) =
      ∑ i, ∑ j, x i * (a (i.val+j.val+3) * y j) := by
    unfold R D
    rw [assemble_inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gram,Fin.val_succ,Fin.val_castSucc,show i.val+1+j.val+2 = i.val+j.val+3 by omega]
  have sym (x y) : inner ℝ (R x) (D y) = inner ℝ (D x) (R y) := by
    rw [mixed,real_inner_comm (R y),mixed,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm j.val i.val]
    ring
  have form (x y : S) : inner ℝ (T x) y = inner ℝ (R (J x)) (D (J y)) := by
    rw [right]
    exact S.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  have ht : T.IsSymmetric := by
    intro x y
    rw [form,real_inner_comm (T y),form,sym,real_inner_comm]
  have pos (x : S) : 0 ≤ inner ℝ (T x) x := by
    rw [form,mixed]
    exact hs _
  let c (i : Fin m) : Fin m → ℝ := Pi.single i (1:ℝ)
  let w (i) : S := D.rangeRestrict (c i)
  have wd (i) : (w i).val = v i.castSucc := by
    change D (c i) = _
    simp [D,assemble,c,Pi.single_apply,ite_smul]
  refine ⟨T,ht,pos,w,wd,fun i j => ?_⟩
  have move (y : S) : inner ℝ (T (w i)) y = inner ℝ (v i.succ) y.val := by
    have rc : R (c i) = v i.succ := by simp [R,assemble,c,Pi.single_apply,ite_smul]
    rw [form,sym,right,← rc,← right y,sym (c i)]
    rfl
  constructor
  · rw [move,wd,gram,Fin.val_castSucc,Fin.val_succ,show i.val+1+j.val+2 = i.val+j.val+3 by omega]
  · intro hij
    apply ext_inner_right ℝ
    intro y
    rw [move,show i.succ = j.castSucc from Fin.ext hij,← wd]
    rfl

end Shift
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.compress_shift
