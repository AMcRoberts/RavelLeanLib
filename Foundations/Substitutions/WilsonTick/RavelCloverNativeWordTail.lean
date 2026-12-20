import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordSpread

/-! # Realizing responses to the moving word in its finite spectral space -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

open scoped InnerProductSpace

theorem gram_functional {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (X : J → E) (b : J → ℝ)
    {B : ℝ} (hp : 0 ≤ B)
    (h : ∀ v : J → ℝ, (∑ i, v i * b i)^2 ≤ B * ‖∑ i, v i • X i‖^2) :
    ∃ u : E, ‖u‖^2 ≤ B ∧ ∀ i, ⟪u,X i⟫_ℝ = b i := by
  classical
  let A : (J → ℝ) →ₗ[ℝ] E :=
    { toFun := fun v => ∑ i, v i • X i
      map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum,mul_smul] }
  let D : (J → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i * b i
      map_add' := by intro a b; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.mul_sum,mul_assoc] }
  have hb (v) : ‖D v‖ ≤ Real.sqrt B * ‖A v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hp]
    exact h v
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have re (y : A.range) : A (S y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hS y)
  let f := (D.comp S).mkContinuous (Real.sqrt B) (fun y => by
    change ‖D (S y)‖ ≤ _ * ‖y.val‖
    exact (hb _).trans_eq (by rw [re]))
  obtain ⟨L,hL,e⟩ := exists_extension_norm_eq A.range f
  have le : ‖L‖ ≤ Real.sqrt B := by
    rw [e]
    apply f.opNorm_le_bound (Real.sqrt_nonneg _)
    intro y
    change ‖D (S y)‖ ≤ _ * ‖y.val‖
    exact (hb _).trans_eq (by rw [re])
  have matchD (x) : L (A x) = D x := by
    have q : A (S (A.rangeRestrict x) - x) = 0 := by rw [map_sub,re]; exact sub_self _
    have z := hb (S (A.rangeRestrict x) - x)
    rw [q,norm_zero,mul_zero,norm_le_zero_iff,map_sub,sub_eq_zero] at z
    exact (hL (A.rangeRestrict x)).trans z
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
  refine ⟨u,(Real.le_sqrt (norm_nonneg _) hp).mp (by simpa using le),fun i => ?_⟩
  simpa [A,D,Pi.single_apply,ite_smul,ite_mul,InnerProductSpace.toDual_apply_apply]
    using matchD (Pi.single i 1)

theorem mixed_gram {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hs : 0 ≤ slope)
    (X : J → halfField g slope N p → ℝ) (cx : ∀ i, Continuous (X i))
    (V : J → E) (gram : ∀ i j, pairing g slope N p (X i) (X j) = ⟪V i,V j⟫_ℝ)
    (Y : halfField g slope N p → ℝ) (cy : Continuous Y) :
    ∃ u : E, ‖u‖^2 ≤ pairing g slope N p Y Y ∧
      ∀ i, ⟪u,V i⟫_ℝ = pairing g slope N p (X i) Y := by
  let W := ravelWilsonFamily g slope
  let μ := law g slope N p
  have : IsFiniteMeasure μ := by
    have : IsProbabilityMeasure W.haar := W.probability
    change IsFiniteMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
    infer_instance
  apply gram_functional V _ (pairing_nonneg hs N p cy)
  intro v
  let Z := fun U => ∑ i, v i * X i U
  have cz : Continuous Z := continuous_finsetSum _ fun i _ => (cx i).const_mul _
  have a : pairing g slope N p Z Y = ∑ i, v i * pairing g slope N p (X i) Y := by
    change reflForm μ Z Y = ∑ i, v i * reflForm μ (X i) Y
    unfold reflForm Z
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ => (reflForm_integrable μ (cx i) cy).const_mul (v i))]
    simp_rw [integral_const_mul]
  have e : pairing g slope N p Z Z = ‖∑ i, v i • V i‖^2 := by
    refine (SlicePacket.weighted_form μ X X cx cx v).trans ?_
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change v i * v j * pairing g slope N p (X i) (X j) = _
    rw [gram]
    try rw [real_inner_comm (V j) (V i)]
    ring
  have b := (optimal_cost hs N p cz).1.2 Y cy
  rw [a,e,mul_comm] at b
  exact b

end
end Foundations.Substitutions.WilsonTick.CloverNative
