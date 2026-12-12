import Foundations.Spectral.PowerBasisStableProjection
import Foundations.Substitutions.Geometry.CarrierMTRealization
import Foundations.Spectral.QNativePadicLocalField

namespace Foundations.Substitutions.Geometry

open Foundations.WordSubstitution Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable Matrix
open scoped BigOperators

variable {B : Type} [Fintype B] [DecidableEq B]

noncomputable def vectorReal (R : ExactPowerBasisRing) (v : ZVector) : Fin R.rank → ℝ :=
  fun i => (zcoeff v i.val : ℝ)

noncomputable def weightedRealState (R : ExactPowerBasisRing) (AT : AlphabetTable B)
    (weight : B → ZVector) (x : StrandLattice B) : Fin R.rank → ℝ :=
  vectorReal R (latticePowerBasisVector R.rank AT weight x)

theorem vectorReal_zadd (R : ExactPowerBasisRing) (v w : ZVector) :
    vectorReal R (zadd R.rank v w) = vectorReal R v+vectorReal R w := by
  funext i
  simp [vectorReal,zcoeff_zadd_of_lt _ _ _ _ i.isLt]

theorem vectorReal_betaMul (rel : List ℤ) (v : ZVector) :
    vectorReal ⟨rel.length,rel.map Neg.neg⟩ ((⟨rel.length,rel.map Neg.neg⟩ : ExactPowerBasisRing).betaMul v) =
      (realGreedyCompanion rel).mulVec (vectorReal ⟨rel.length,rel.map Neg.neg⟩ v) := by
  funext i
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (zcoeff_betaMul_eq_companion_mulVec ⟨rel.length,rel.map Neg.neg⟩ v i)
  simpa [vectorReal,realGreedyCompanion,greedyBoundMatrix,Matrix.mulVec,dotProduct] using h

theorem weightedRealState_step (rel : List ℤ) (AT : AlphabetTable B)
    (sigma : Substitution B) (weight : B → ZVector)
    (hw : ExactWeightTransportValid ⟨rel.length,rel.map Neg.neg⟩ sigma weight)
    (e : PrefixSuffixStep B) (x : StrandLattice B) :
    weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (mtExactStep sigma e x) =
      vectorReal ⟨rel.length,rel.map Neg.neg⟩ (e.powerBasisDigit rel.length weight) +
        (realGreedyCompanion rel).mulVec (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight x) := by
  unfold weightedRealState
  rw [latticePowerBasisVector_mtExactStep _ AT sigma weight hw,vectorReal_zadd,vectorReal_betaMul]

noncomputable def powerBasisRealHomeomorph (rel : List ℤ) (hn : 0 < rel.length)
    (h0 : zcoeff (rel.map Neg.neg) 0 ≠ 0) : (Fin rel.length → ℝ) ≃ₜ (Fin rel.length → ℝ) := by
  let A := realGreedyCompanion rel
  have hd : A.det ≠ 0 := by
    have hdet := betaCompanionMatrix_det ⟨rel.length,rel.map Neg.neg⟩ hn
    have hneq : (betaCompanionMatrix ⟨rel.length,rel.map Neg.neg⟩).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
    have he : A = (betaCompanionMatrix ⟨rel.length,rel.map Neg.neg⟩).map (Int.castRingHom ℝ) := by
      ext i j
      simp [A,realGreedyCompanion,greedyBoundMatrix]
    rw [he]
    have hmap : (Int.castRingHom ℝ).mapMatrix (betaCompanionMatrix ⟨rel.length,rel.map Neg.neg⟩) =
        (betaCompanionMatrix ⟨rel.length,rel.map Neg.neg⟩).map (Int.castRingHom ℝ) := rfl
    rw [← hmap,← RingHom.map_det]
    simp only [Int.coe_castRingHom]
    exact_mod_cast hneq
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  let U := hu.unit
  exact
  { toFun := (U : Matrix _ _ ℝ).mulVec
    invFun := (↑U⁻¹ : Matrix _ _ ℝ).mulVec
    left_inv := by intro x;rw [Matrix.mulVec_mulVec];simp
    right_inv := by intro x;rw [Matrix.mulVec_mulVec];simp
    continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
    continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id }

theorem powerBasisRealHomeomorph_apply (rel : List ℤ) (hn : 0 < rel.length)
    (h0 : zcoeff (rel.map Neg.neg) 0 ≠ 0) (x : Fin rel.length → ℝ) :
    powerBasisRealHomeomorph rel hn h0 x = (realGreedyCompanion rel).mulVec x := rfl

noncomputable def weightedPowerBasisStableFactor {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (h0 : zcoeff (rel.map Neg.neg) 0 ≠ 0)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector)
    (hw : ExactWeightTransportValid ⟨rel.length,rel.map Neg.neg⟩ sigma weight) :
    QNativeStableFactor sigma where
  Space := Fin rel.length → ℝ
  exact :=
    { point := fun x => powerBasisStableProjection D (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight x)
      affine := fun e z => powerBasisStableProjection D
        (vectorReal ⟨rel.length,rel.map Neg.neg⟩ (e.powerBasisDigit rel.length weight)) +
          (realGreedyCompanion rel).mulVec z
      step := by
        intro e x
        rw [weightedRealState_step rel AT sigma weight hw,LinearMap.map_add,
          powerBasisStableProjection_commutes D hlaw] }
  affineHomeomorph e := (powerBasisRealHomeomorph rel D.pos h0).trans
    (Homeomorph.addLeft (powerBasisStableProjection D
      (vectorReal ⟨rel.length,rel.map Neg.neg⟩ (e.powerBasisDigit rel.length weight))))
  affineHomeomorph_apply := by intro e z;exact congrArg (_ + ·) (powerBasisRealHomeomorph_apply rel D.pos h0 z)

noncomputable def edgeEmbedding {rel : List ℤ} (D : GreedyMethodDomain rel)
    (weight : B → ZVector) (i : Fin rel.length) (e : PrefixSuffixStep B) : ℂ :=
  complexPowerEvaluation (D.embedding i)
    (vectorReal ⟨rel.length,rel.map Neg.neg⟩ (e.powerBasisDigit rel.length weight))

noncomputable def edgeEmbeddingBound {rel : List ℤ} (D : GreedyMethodDomain rel)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector) (i : Fin rel.length) : ℝ :=
  ∑ e ∈ (AT.steps sigma).toFinset, ‖edgeEmbedding D weight i e‖

theorem edgeEmbeddingBound_nonneg {rel : List ℤ} (D : GreedyMethodDomain rel)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector) (i : Fin rel.length) :
    0 ≤ edgeEmbeddingBound D AT sigma weight i := Finset.sum_nonneg (fun e _ => norm_nonneg _)

theorem edgeEmbedding_le {rel : List ℤ} (D : GreedyMethodDomain rel)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector)
    (i : Fin rel.length) (e : PrefixSuffixStep B) (he : e.Valid sigma) :
    ‖edgeEmbedding D weight i e‖ ≤ edgeEmbeddingBound D AT sigma weight i :=
  Finset.single_le_sum (fun e _ => norm_nonneg _) (List.mem_toFinset.mpr (AT.valid_mem_steps sigma e he))

theorem complexPowerEvaluation_add {n : ℕ} (z : ℂ) (v w : Fin n → ℝ) :
    complexPowerEvaluation z (v+w) = complexPowerEvaluation z v+complexPowerEvaluation z w := by
  simp [complexPowerEvaluation,add_mul,Finset.sum_add_distrib]

theorem weighted_path_embedding_bound {rel : List ℤ} (D : GreedyMethodDomain rel)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector)
    (hw : ExactWeightTransportValid ⟨rel.length,rel.map Neg.neg⟩ sigma weight)
    (i : Fin rel.length) (hi : i ≠ D.principal) (path : List (PrefixSuffixStep B))
    (hp : ∀ e ∈ path, e.Valid sigma) :
    ‖complexPowerEvaluation (D.embedding i)
      (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (pathLatticeAddress sigma path))‖ ≤
      edgeEmbeddingBound D AT sigma weight i/(1-‖D.embedding i‖) := by
  have hq := D.contract i hi
  have hd : 0 < 1-‖D.embedding i‖ := by linarith
  have hD := edgeEmbeddingBound_nonneg D AT sigma weight i
  induction path with
  | nil =>
    simp only [pathLatticeAddress_nil]
    have hz : weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight 0 = 0 := by
      unfold weightedRealState
      rw [latticePowerBasisVector_zero]
      funext i
      simp [vectorReal,zcoeff_zzero_of_lt _ _ i.isLt]
    rw [hz]
    simp [complexPowerEvaluation]
    positivity
  | cons e tail ih =>
    have ht : ∀ e ∈ tail, e.Valid sigma := fun e he => hp e (by simp [he])
    have he := hp e (by simp)
    have hb := ih ht
    change ‖complexPowerEvaluation (D.embedding i)
      (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (mtExactStep sigma e (pathLatticeAddress sigma tail)))‖ ≤ _
    rw [weightedRealState_step rel AT sigma weight hw,complexPowerEvaluation_add]
    have heigen : complexPowerEvaluation (D.embedding i)
        ((realGreedyCompanion rel).mulVec
          (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (pathLatticeAddress sigma tail))) =
        D.embedding i*complexPowerEvaluation (D.embedding i)
          (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (pathLatticeAddress sigma tail)) :=
      companion_evaluation_eigen rel D.pos (D.embedding i) (D.roots i) _
    rw [heigen]
    have hmul := mul_le_mul_of_nonneg_left hb (norm_nonneg (D.embedding i))
    have heB := edgeEmbedding_le D AT sigma weight i e he
    have hprod : ‖D.embedding i*complexPowerEvaluation (D.embedding i)
        (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (pathLatticeAddress sigma tail))‖ ≤
        ‖D.embedding i‖*(edgeEmbeddingBound D AT sigma weight i/(1-‖D.embedding i‖)) := by
      simpa only [norm_mul] using hmul
    have hadd := (norm_add_le (edgeEmbedding D weight i e)
      (D.embedding i*complexPowerEvaluation (D.embedding i)
        (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight (pathLatticeAddress sigma tail)))).trans
      (add_le_add heB hprod)
    have heq : edgeEmbeddingBound D AT sigma weight i+
        ‖D.embedding i‖*(edgeEmbeddingBound D AT sigma weight i/(1-‖D.embedding i‖)) =
        edgeEmbeddingBound D AT sigma weight i/(1-‖D.embedding i‖) := by field_simp;ring
    exact hadd.trans_eq heq

noncomputable def stableEmbeddingBound {rel : List ℤ} (D : GreedyMethodDomain rel)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector) (i : Fin rel.length) : ℝ :=
  if i = D.principal then 0 else edgeEmbeddingBound D AT sigma weight i/(1-‖D.embedding i‖)

theorem stableEmbeddingBound_nonneg {rel : List ℤ} (D : GreedyMethodDomain rel)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector) (i : Fin rel.length) :
    0 ≤ stableEmbeddingBound D AT sigma weight i := by
  unfold stableEmbeddingBound
  split
  · exact le_rfl
  · apply div_nonneg (edgeEmbeddingBound_nonneg D AT sigma weight i)
    have h := D.contract i ‹i ≠ D.principal›
    linarith

theorem stable_point_embedding_bound {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (AT : AlphabetTable B) (sigma : Substitution B)
    (weight : B → ZVector) (hw : ExactWeightTransportValid ⟨rel.length,rel.map Neg.neg⟩ sigma weight)
    (b : B) (x : StrandLattice B) (hx : x ∈ exactQ sigma b) (i : Fin rel.length) :
    ‖complexPowerEvaluation (D.embedding i)
      (powerBasisStableProjection D (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight x))‖ ≤
      stableEmbeddingBound D AT sigma weight i := by
  rw [powerBasisStableProjection_eval D hlaw]
  by_cases hi : i = D.principal
  · simp [hi,stableEmbeddingBound]
  · simp only [if_neg hi,stableEmbeddingBound]
    obtain ⟨path,hp,rfl⟩ := hx
    apply weighted_path_embedding_bound D AT sigma weight hw i hi path.reverse
    intro e he
    exact PrefixSuffixPathValid.mem_valid hp.1 e (by simpa using he)

/-- The inverse Vandermonde recovers the power-basis vector from the
contracting coordinates. This bounds the actual projected point, not a
larger letter-space vector with invisible cyclotomic components. -/
theorem weightedPowerBasisStableFactor_bounded {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (h0 : zcoeff (rel.map Neg.neg) 0 ≠ 0)
    (AT : AlphabetTable B) (sigma : Substitution B) (weight : B → ZVector)
    (hw : ExactWeightTransportValid ⟨rel.length,rel.map Neg.neg⟩ sigma weight) (b : B) :
    Bornology.IsBounded ((weightedPowerBasisStableFactor D hlaw h0 AT sigma weight hw).exact.qImage b) := by
  classical
  change Bornology.IsBounded ((fun x => powerBasisStableProjection D
    (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight x)) '' exactQ sigma b)
  let W := Matrix.vandermonde D.embedding
  let bound := stableEmbeddingBound D AT sigma weight
  let C : ℝ := ∑ i, ∑ j, ‖W⁻¹ i j‖*bound j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (norm_nonneg _) (stableEmbeddingBound_nonneg D AT sigma weight j)))
  have hd : IsUnit W.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr D.injective)
  apply (Metric.isBounded_closedBall (x := (0 : Fin rel.length → ℝ)) (r := C)).subset
  rintro z ⟨x,hx,rfl⟩
  simp only [Metric.mem_closedBall,dist_zero_right]
  change ‖powerBasisStableProjection D (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight x)‖ ≤ C
  let v := powerBasisStableProjection D (weightedRealState ⟨rel.length,rel.map Neg.neg⟩ AT weight x)
  let cv : Fin rel.length → ℂ := fun i => (v i : ℂ)
  have heval : W.mulVec cv = fun i => complexPowerEvaluation (D.embedding i) v := by
    funext i
    simp [W,cv,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,complexPowerEvaluation,mul_comm]
  have hrec : W⁻¹.mulVec (W.mulVec cv) = cv := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul W hd,Matrix.one_mulVec]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  have he := congrFun hrec i
  rw [heval] at he
  have hcoord : ‖cv i‖ ≤ C := by
    rw [← he]
    unfold Matrix.mulVec dotProduct
    calc
      ‖∑ j, W⁻¹ i j * complexPowerEvaluation (D.embedding j) v‖ ≤
          ∑ j, ‖W⁻¹ i j‖*bound j := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (stable_point_embedding_bound D hlaw AT sigma weight hw b x hx j) (norm_nonneg _)
      _ ≤ C := Finset.single_le_sum (fun k _ => Finset.sum_nonneg
        (fun j _ => mul_nonneg (norm_nonneg _) (stableEmbeddingBound_nonneg D AT sigma weight j)))
          (Finset.mem_univ i)
  simpa only [cv,Complex.norm_real,Real.norm_eq_abs] using hcoord

end Foundations.Substitutions.Geometry
