import Foundations.Substitutions.WilsonTick.RavelCloverNativeThermalDichotomy

/-! # Compression of one positive shift for a whole family of tail states -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]

def PositiveGram (a : I → I → ℝ) :=
  (∀ i j, a i j = a j i) ∧ ∀ x : I → ℝ, 0 ≤ ∑ i, ∑ j, x i * (a i j * x j)

theorem gram_model {a : I → I → ℝ} (h : PositiveGram a) :
    ∃ v : I → EuclideanSpace ℝ I, ∀ i j, ⟪v i,v j⟫_ℝ = a i j := by
  classical
  let A : Matrix I I ℝ := Matrix.of a
  have ha : A.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp only [A,Matrix.conjTranspose_apply,star_trivial,Matrix.of_apply]
      exact h.1 j i
    · intro x
      simpa only [star_trivial,dotProduct,Matrix.mulVec,A,Matrix.of_apply,Finset.mul_sum]
        using h.2 x
  let B := CFC.sqrt A
  have eq : B.conjTranspose * B = A := by
    have self : B.conjTranspose = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    rw [self]
    exact CFC.sqrt_mul_sqrt_self A ha.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i),fun i j => ?_⟩
  change _ = A i j
  rw [← eq,Matrix.mul_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪B k i,B k j⟫_ℝ = _
  simp [Matrix.conjTranspose_apply,mul_comm]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def combine (v : I → E) : (I → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

theorem combine_inner (v w : I → E) (x y : I → ℝ) :
    ⟪combine v x,combine w y⟫_ℝ = ∑ i, ∑ j, x i * (⟪v i,w j⟫_ℝ * y j) := by
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The mixed Gram law forces all dependencies among the source vectors to
be respected after projection, including zero-norm directions. -/
theorem common_shift [FiniteDimensional ℝ E] (v w : I → E)
    (h : PositiveGram (fun i j => ⟪w i,v j⟫_ℝ)) :
    let S := (combine v).range
    ∃ T : Module.End ℝ S, T.IsSymmetric ∧ (∀ u, 0 ≤ ⟪T u,u⟫_ℝ) ∧
      ∃ u : I → S, (∀ i, (u i).val = v i) ∧
        (∀ i j, ⟪T (u i),u j⟫_ℝ = ⟪w i,v j⟫_ℝ) ∧
        ∀ i j, w i = v j → T (u i) = u j := by
  classical
  let D := combine v
  let S := D.range
  let R := combine w
  obtain ⟨J,hJ⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have right (x : S) : D (J x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hJ x)
  let T : Module.End ℝ S := S.orthogonalProjectionOnto.toLinearMap.comp (R.comp J)
  have sym (x y) : ⟪R x,D y⟫_ℝ = ⟪D x,R y⟫_ℝ := by
    unfold D R
    rw [real_inner_comm (combine w y),combine_inner,combine_inner,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show ⟪w j,v i⟫_ℝ = ⟪w i,v j⟫_ℝ from h.1 j i]
    ring
  have form (x y : S) : ⟪T x,y⟫_ℝ = ⟪R (J x),D (J y)⟫_ℝ := by
    rw [right]
    exact S.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  have ht : T.IsSymmetric := by
    intro x y
    rw [form,real_inner_comm (T y),form,sym,real_inner_comm]
  have pos (x : S) : 0 ≤ ⟪T x,x⟫_ℝ := by
    rw [form]
    exact (h.2 (J x)).trans_eq (combine_inner w v _ _).symm
  let c (i : I) : I → ℝ := Pi.single i 1
  let u (i) := D.rangeRestrict (c i)
  have base (i) : (u i).val = v i := by
    change D (c i) = _
    simp [D,combine,c,Pi.single_apply,ite_smul]
  have move (i) (y : S) : ⟪T (u i),y⟫_ℝ = ⟪w i,y.val⟫_ℝ := by
    have rc : R (c i) = w i := by simp [R,combine,c,Pi.single_apply,ite_smul]
    rw [form,sym,right,← rc,← right y,sym (c i)]
    rfl
  refine ⟨T,ht,pos,u,base,fun i j => by rw [move,base],fun i j hij => ?_⟩
  apply ext_inner_right ℝ
  intro y
  rw [move,hij,← base j]
  rfl

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
