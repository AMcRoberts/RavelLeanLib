/- Ravel Project, various models
Read multiplication through one primitive trace, with its bilinear cost
accounted for before passage to the stable quotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceHistoryGap
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open PisotSpec PisotSpec.AdelicSadic PisotSpec.NonunitReturnSeparation Filter
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

section Matrices
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Each operand is preprocessed separately, before multiplication and trace. -/
theorem trace_product_sandwich (W U V : Matrix I I R) (a i j b : I) :
    (W * ((single a i 1 * U) * (V * single j b 1))).trace = W b a * (U * V) i j := by
  have eq : (single a i 1 * U) * (V * single j b 1) =
      (single a i 1 * (U * V)) * single j b 1 := by simp only [mul_assoc]
  rw [eq, Matrix.single_mul_mul_single, Matrix.trace_mul_single]
  simp [mul_comm]

/-- Even with a formal correction parameter, subtracting the normalized
backward trace acts on the probe coefficient and leaves the entrywise
matrix multiplication tensor intact after normalization. -/
theorem corrected_trace_product_sandwich (W E U V : Matrix I I R) (r : R) (a i j b : I) :
    let Z := (single a i 1 * U) * (V * single j b 1)
    (W * Z).trace - r * (W * (E * Z)).trace =
      (W b a - r * (W * E) b a) * (U * V) i j := by
  dsimp
  rw [← mul_assoc W E, trace_product_sandwich, trace_product_sandwich, sub_mul, mul_assoc]

theorem product_matrixUnit_coefficient (a b c d i j : I) :
    (single a b (1 : R) * single c d (1 : R) : Matrix I I R) i j =
      if b = c ∧ a = i ∧ d = j then 1 else 0 := by
  by_cases h : b = c
  · subst c
    simp [Matrix.single_apply, ite_and]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]
    simp [h]

/-- Entrywise gates, shared by the full output sum. The gate indexed by
`(i,t,j)` is the product of the independent evaluations at `(i,t)` and
`(t,j)`. Its fixed output matrix is the `(i,j)` matrix unit. -/
theorem matrix_product_gate_sum (U V : Matrix I I R) :
    U * V = ∑ g : I × I × I, (U g.1 g.2.1 * V g.2.1 g.2.2) • single g.1 g.2.2 1 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single_apply, Matrix.sum_apply,
    ite_and, eq_comm]

/-- Deleting gates from the entrywise factorization cannot preserve the
coefficient tensor. A pair of matrix units isolates each gate. -/
theorem matrix_product_gate_subset [Nontrivial R] (S : Finset (I × I × I))
    (eq : ∀ U V : Matrix I I R,
      U * V = ∑ g ∈ S, (U g.1 g.2.1 * V g.2.1 g.2.2) • single g.1 g.2.2 1) :
    S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨i, t, j⟩
  by_contra miss
  have h := congrArg (fun M : Matrix I I R => M i j)
    (eq (single i t 1) (single t j 1))
  have zero : (∑ g ∈ S, (single i t (1 : R) g.1 g.2.1 *
      single t j 1 g.2.1 g.2.2) • single g.1 g.2.2 1 : Matrix I I R) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a, b, c⟩ mem
    by_cases same : (i, t, j) = (a, b, c)
    · exact (miss (same ▸ mem)).elim
    · by_cases left : i = a ∧ t = b
      · have right : ¬ (t = b ∧ j = c) := fun h =>
          same (Prod.ext left.1 (Prod.ext left.2 h.2))
        change ((if i = a ∧ t = b then (1 : R) else 0) *
          (if t = b ∧ j = c then 1 else 0)) • single a c 1 = 0
        rw [if_neg right, mul_zero, zero_smul]
      · change ((if i = a ∧ t = b then (1 : R) else 0) *
          (if t = b ∧ j = c then 1 else 0)) • single a c 1 = 0
        rw [if_neg left, zero_mul, zero_smul]
  rw [zero, Matrix.zero_apply, product_matrixUnit_coefficient] at h
  simp at h

private def splitIndices (k : ℕ) :
    (Fin k → I × I) ≃ (Fin k → I) × (Fin k → I) where
  toFun x := (fun t => (x t).1, fun t => (x t).2)
  invFun x t := (x.1 t, x.2 t)
  left_inv x := by funext t; exact Prod.eta (x t)
  right_inv x := Prod.eta x

/-- Coordinates on the full tensor product, indexed by the two tuples of
row and column coordinates, with no pure-input restriction. -/
def matrixTensorCoordinates (k : ℕ) :
    (⨂[R] _ : Fin k, Matrix I I R) ≃ₗ[R] Matrix (Fin k → I) (Fin k → I) R :=
  (Basis.piTensorProduct (fun _ : Fin k => Matrix.stdBasis R I I)).equiv
    (Matrix.stdBasis R (Fin k → I) (Fin k → I)) (splitIndices k)

theorem matrixTensorCoordinates_unit (k : ℕ) (i j : Fin k → I) :
    matrixTensorCoordinates (R := R) (I := I) k
        (PiTensorProduct.tprod R (fun t => single (i t) (j t) 1)) = single i j 1 := by
  have H := Module.Basis.equiv_apply
    (Basis.piTensorProduct (fun _ : Fin k => Matrix.stdBasis R I I))
    (fun t => (i t, j t))
    (Matrix.stdBasis R (Fin k → I) (Fin k → I))
    (splitIndices k)
  simpa [matrixTensorCoordinates, Matrix.stdBasis_eq_single, splitIndices] using H

theorem matrixTensorCoordinates_entry (k : ℕ) (U : Fin k → Matrix I I R)
    (i j : Fin k → I) :
    matrixTensorCoordinates k (PiTensorProduct.tprod R U) i j = ∏ t, U t (i t) (j t) := by
  let eval : Matrix (Fin k → I) (Fin k → I) R →ₗ[R] R :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coord : ∀ t : Fin k, Matrix I I R →ₗ[R] R := fun t =>
    { toFun := fun M => M (i t) (j t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (MultilinearMap.mkPiAlgebra R (Fin k) R).compLinearMap coord
  have H : eval.comp (matrixTensorCoordinates k).toLinearMap = PiTensorProduct.lift P := by
    apply (Basis.piTensorProduct (fun _ : Fin k => Matrix.stdBasis R I I)).ext
    intro x
    let a : Fin k → I := fun t => (x t).1
    let b : Fin k → I := fun t => (x t).2
    simp only [Basis.piTensorProduct_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, PiTensorProduct.lift.tprod]
    change eval (matrixTensorCoordinates k (PiTensorProduct.tprod R
      (fun t => Matrix.stdBasis R I I (a t, b t)))) =
      P (fun t => Matrix.stdBasis R I I (a t, b t))
    simp only [Matrix.stdBasis_eq_single, matrixTensorCoordinates_unit]
    change single a b 1 i j = ∏ t, single (a t) (b t) (1 : R) (i t) (j t)
    simp [Matrix.single_apply, Fintype.prod_ite_zero, funext_iff, forall_and]
  have eq := congrArg (fun f : (⨂[R] _ : Fin k, Matrix I I R) →ₗ[R] R =>
    f (PiTensorProduct.tprod R U)) H
  rw [LinearMap.comp_apply, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply] at eq
  exact eq

/-- The coordinate multiplication agrees with multiplying the factors on
pure tensors, which span the domain by the matrix-unit basis above. -/
theorem matrixTensorCoordinates_mul_tprod (k : ℕ) (U V : Fin k → Matrix I I R) :
    matrixTensorCoordinates k (PiTensorProduct.tprod R (fun t => U t * V t)) =
      matrixTensorCoordinates k (PiTensorProduct.tprod R U) *
        matrixTensorCoordinates k (PiTensorProduct.tprod R V) := by
  ext i j
  simp only [Matrix.mul_apply, matrixTensorCoordinates_entry, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

/-- A common seven-product factorization for all four output blocks. -/
theorem matrix_product_seven_blocks (a b c d e f g h : Matrix I I R) :
    let p₁ := (a + d) * (e + h)
    let p₂ := (c + d) * e
    let p₃ := a * (f - h)
    let p₄ := d * (g - e)
    let p₅ := (a + b) * h
    let p₆ := (c - a) * (e + f)
    let p₇ := (b - d) * (g + h)
    fromBlocks a b c d * fromBlocks e f g h =
      fromBlocks (p₁ + p₄ - p₅ + p₇) (p₃ + p₅) (p₂ + p₄) (p₁ - p₂ + p₃ + p₆) := by
  dsimp
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> noncomm_ring

end Matrices

/-- Tensoring preserves the chosen nonzero coefficient. The resulting
probes recover every entry even on inputs that are not pure tensors. -/
theorem tensor_trace_product_reconstruction {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (W : Matrix I I K) (a b : I) (nonzero : W b a ≠ 0) (k : ℕ)
    (U V : Matrix (Fin k → I) (Fin k → I) K) (i j : Fin k → I) :
    ((W b a)^k)⁻¹ *
        (matrixTensorCoordinates k (PiTensorProduct.tprod K (fun _ => W)) *
          ((single (fun _ => a) i 1 * U) * (V * single j (fun _ => b) 1))).trace =
      (U * V) i j := by
  rw [trace_product_sandwich, matrixTensorCoordinates_entry, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ nonzero),
    one_mul]

section History
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "D" => deepAlgebra (integralDual d.basis (action A)) (principalFrame A d.basis)

/-- Primitivity supplies a nonzero residue entry without a change of
coordinates in the arithmetic history. -/
theorem primitive_trace_residue_entry (W X : Four O) (hit : (W * X).trace = 1) :
    ∃ a b : Index, residueMap p (W b a) ≠ 0 := by
  by_contra! h
  have hz : (residueMap p).mapMatrix W = 0 := by
    ext b a
    exact h a b
  have hr := congrArg (residueMap p) hit
  rw [AddMonoidHom.map_trace (residueMap p), map_one] at hr
  change ((residueMap p).mapMatrix (W * X)).trace = 1 at hr
  rw [map_mul, hz, zero_mul, Matrix.trace_zero] at hr
  exact zero_ne_one hr

/-- The primitive trace on a normalized coherent history recovers an
entry after the two separate residue operands have been lifted. -/
theorem stableHistoryTrace_product_sandwich {n : ℕ} {F : AdelicSadic.Family n}
    (W : Four O) (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W * Z).trace = 0)
    (row : (Fin n → ℤ) →+ O) (l : ℕ) (z : ExitSpace F l) (unit : row z.val.1 = 1)
    (U V : Four (ZMod p)) (a i j b : Index) :
    residueMap p (stableHistoryTrace A d W ann
      (matrixHistory F A d row l
        ((single a i 1 * liftDigit U) * (liftDigit V * single j b 1)) z)) =
      residueMap p (W b a) * (U * V) i j := by
  rw [stableHistoryTrace_matrix, unit, one_mul, trace_product_sandwich, map_mul]
  have h := congrArg (fun M : Four (ZMod p) => M i j)
    (show (residueMap p).mapMatrix (liftDigit U * liftDigit V) = U * V by
      rw [map_mul, reduce_lift, reduce_lift])
  exact congrArg (fun z => residueMap p (W b a) * z) h

/-- The scalar-specific backward correction is zero in the fixed residue
field, coefficient by coefficient, for every positive gap. -/
theorem trace_backward_correction_residue (W Z : Four O) (E : Four ℤ)
    {j : ℕ} (gap : 0 < j) :
    residueMap p ((W * Z).trace - (p : O)^j * (W * (E.map (Int.castRingHom O) * Z)).trace) =
      residueMap p (W * Z).trace := by
  simp [map_sub, map_mul, map_pow, zero_pow (Nat.ne_of_gt gap)]

theorem matchedTraceDifference_residue {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (sc : scalarEndomorphisms A) (m j : ℕ) (le : M ≤ m) (gap : 0 < j)
    (W Z : Four O) (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : principalOrbit A d (m+1+j) ⟶ principalOrbit A d (m+1)) [IsMonHom f] :
    ZMod.ringEquivCongr (pow_one p)
        (matchedTraceDifference A d hm m j 1 le W ann f
          (torsionIntoCut A d (m+1+j) 1 (traceTuple A d 1 Z))) =
      residueMap p (W * Z).trace := by
  obtain ⟨E, law⟩ := matchedTraceDifference_matrix A d hm sc m j 1 le W ann f
  rw [law]
  exact trace_backward_correction_residue W Z E gap

/-- The entire tuple at the normalized exit is the same tuple used in
the matched cut. One transport index works for all matrix operands. -/
theorem coherentHistory_product_sandwich {n : ℕ} (F : AdelicSadic.Family n) (a : F.ι)
    (i₀ : Fin n) (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det)
    (rank : carrierRank A d ≠ 0) {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M) :
    ∃ (W X : Four O) (a₀ b₀ : Index)
      (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W * Z).trace = 0)
      (row : (Fin n → ℤ) →+ O) (v : Fin n → ℤ) (l s : ℕ) (c : O) (b : Fin n)
      (times : ℕ → ℕ) (weights : ℕ → ℤ) (seq : ℕ → ℕ),
      (W * X).trace = 1 ∧ residueMap p (W b₀ a₀) ≠ 0 ∧ row v = 1 ∧
      (∀ (m h : ℕ) (_ : 0 < h) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A h),
        1 / 256 ≤ cyclicTraceEnergy (N := p^h)
          (traceComplexValue embed ∘ traceTorsionCharacter A d W ann m h)
          (traceDirection A d d.basis h) x) ∧
      ∀ᶠ τ in atTop, 1 ≤ seq τ ∧ ∀ m : ℕ, ∀ le : M ≤ m,
        ∀ (U V : Four (ZMod p)) (i j : Index),
        let Z := (single a₀ i 1 * liftDigit U) * (liftDigit V * single j b₀ 1)
        ∃ y : fullCut A d (m+1) 1,
          y.val = p^(seq τ-1) • exitReading F a A d s c (m+1) (times (seq τ)) b
            (weights (seq τ)) l (fun r => Tate.synth d.basis (Z r)) (exitEquiv F l v) ∧
          ZMod.ringEquivCongr (pow_one p) (matchedCutTrace A d hm m 1 le W ann y) =
            residueMap p (W b₀ a₀) * (U * V) i j := by
  obtain ⟨g,W,ann,hit,energy⟩ := rank_pos_trace_fast_witness A d d.basis rank
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O g)
  obtain ⟨a₀,b₀,nonzero⟩ := primitive_trace_residue_entry W X hit
  obtain ⟨P,v,row,s,c,b,times,weights,seq,_,unit,_,chosen⟩ :=
    coherent_exit_LCP F a i₀ A d hn bad
  obtain ⟨seed,_,⟨l,u,first⟩,law⟩ := chosen a
  obtain ⟨_,_,_,recover,transport⟩ := law l u first
  refine ⟨W,X,a₀,b₀,ann,row,v,l,s,c,b,times,weights,seq,hit,nonzero,unit,energy,?_⟩
  filter_upwards [transport (exitEquiv F l v) 1] with τ h
  refine ⟨h.1, fun m le U V i j => ?_⟩
  let Z := (single a₀ i 1 * liftDigit U) * (liftDigit V * single j b₀ 1)
  let z := torsionIntoCut A d (m+1) 1 (traceTuple A d 1 Z)
  refine ⟨z,?_,?_⟩
  · rw [h.2, recover]
    rfl
  · change ZMod.ringEquivCongr (pow_one p)
      (matchedCutTrace A d hm m 1 le W ann
        (torsionIntoCut A d (m+1) 1 (traceTuple A d 1 Z))) = _
    rw [matchedCutTrace_torsion, ← traceOnTorsion_eq_loss A d W ann m 1]
    change ZMod.ringEquivCongr (pow_one p) (traceOnLoss A d W ann m 1 (lossMatrix A d m 1 Z)) = _
    rw [traceOnLoss_apply_matrix]
    change residueMap p (W * Z).trace = _
    have read := stableHistoryTrace_product_sandwich A d W ann row l (exitEquiv F l v) unit U V
      a₀ i j b₀
    rwa [stableHistoryTrace_matrix, show row (exitEquiv F l v).val.1 = 1 from unit, one_mul] at read

/-- **Non-`p` place lifted form of `coherentHistory_product_sandwich`**:
under positive rank (`carrierRank A d ≠ 0`), the same primitive trace witness `W` simultaneously
forces `1 / (card J)^2 ≤ cyclicTraceEnergy` on EVERY spanning `O`-family `B : J → Four O` AND
zero cyclic energy along EVERY finite non-`p` good-place Frobenius family in `principalFrame` —
and consequently obstructs any pair of non-`p` places from generating `Four ℚ_[p]`. -/
theorem coherentHistory_product_sandwich_nonP {n : ℕ} (F : AdelicSadic.Family n) (a : F.ι)
    (i₀ : Fin n) (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det)
    (rank : carrierRank A d ≠ 0) {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M) :
    ∃ (W X : Four O) (a₀ b₀ : Index)
      (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W * Z).trace = 0)
      (row : (Fin n → ℤ) →+ O) (v : Fin n → ℤ) (l s : ℕ) (c : O) (b : Fin n)
      (times : ℕ → ℕ) (weights : ℕ → ℤ) (seq : ℕ → ℕ),
      (W * X).trace = 1 ∧ residueMap p (W b₀ a₀) ≠ 0 ∧ row v = 1 ∧
      (∀ {J : Type*} [Fintype J] [Nonempty J] (B : J → Four O),
        X ∈ Submodule.span O (Set.range B) →
        ∀ (m h : ℕ) (_ : 0 < h) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A h),
          1 / ((Fintype.card J : ℝ) ^ 2) ≤ cyclicTraceEnergy (N := p^h)
            (traceComplexValue embed ∘ traceTorsionCharacter A d W ann m h)
            (fun j => traceMatrixDirection A d h (B j)) x) ∧
      (∀ {J : Type*} [Fintype J] [Nonempty J] {K : Type} [Field K] [NumberField K]
        (badK : Finset (Place K)) (u : J → Away K p badK) (m : J → ℕ),
        (∀ j, placesFrob K p badK (u j) ^ m j ∈ principalFrame A d.basis) →
        ∀ (r h : ℕ) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A h),
          cyclicTraceEnergy (N := p^h)
            (traceComplexValue embed ∘ traceTorsionCharacter A d W ann r h)
            (fun j => traceNonPDirection A d badK (u j) (m j) h) x = 0) ∧
      ∀ᶠ τ in atTop, 1 ≤ seq τ ∧ ∀ m : ℕ, ∀ le : M ≤ m,
        ∀ (U V : Four (ZMod p)) (i j : Index),
        let Z := (single a₀ i 1 * liftDigit U) * (liftDigit V * single j b₀ 1)
        ∃ y : fullCut A d (m+1) 1,
          y.val = p^(seq τ-1) • exitReading F a A d s c (m+1) (times (seq τ)) b
            (weights (seq τ)) l (fun r => Tate.synth d.basis (Z r)) (exitEquiv F l v) ∧
          ZMod.ringEquivCongr (pow_one p) (matchedCutTrace A d hm m 1 le W ann y) =
            residueMap p (W b₀ a₀) * (U * V) i j := by
  obtain ⟨g, W, ann, hit, hgen, hnonP⟩ := rank_pos_trace_fast_witness_general A d d.basis rank
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O g)
  obtain ⟨a₀, b₀, nonzero⟩ := primitive_trace_residue_entry W X hit
  obtain ⟨P, v, row, s, c, b, times, weights, seq, _, unit, _, chosen⟩ :=
    coherent_exit_LCP F a i₀ A d hn bad
  obtain ⟨seed, _, ⟨l, u, first⟩, law⟩ := chosen a
  obtain ⟨_, _, _, recover, transport⟩ := law l u first
  refine ⟨W, X, a₀, b₀, ann, row, v, l, s, c, b, times, weights, seq, hit, nonzero, unit,
    hgen, hnonP, ?_⟩
  filter_upwards [transport (exitEquiv F l v) 1] with τ h
  refine ⟨h.1, fun m le U V i j => ?_⟩
  let Z := (single a₀ i 1 * liftDigit U) * (liftDigit V * single j b₀ 1)
  let z := torsionIntoCut A d (m+1) 1 (traceTuple A d 1 Z)
  refine ⟨z, ?_, ?_⟩
  · rw [h.2, recover]; rfl
  · change ZMod.ringEquivCongr (pow_one p)
      (matchedCutTrace A d hm m 1 le W ann
        (torsionIntoCut A d (m+1) 1 (traceTuple A d 1 Z))) = _
    rw [matchedCutTrace_torsion, ← traceOnTorsion_eq_loss A d W ann m 1]
    change ZMod.ringEquivCongr (pow_one p) (traceOnLoss A d W ann m 1 (lossMatrix A d m 1 Z)) = _
    rw [traceOnLoss_apply_matrix]
    change residueMap p (W * Z).trace = _
    have read := stableHistoryTrace_product_sandwich A d W ann row l (exitEquiv F l v) unit U V
      a₀ i j b₀
    rwa [stableHistoryTrace_matrix, show row (exitEquiv F l v).val.1 = 1 from unit, one_mul] at read

/-- A stable-digit quotient of a whole operand cannot replace the
separate linear preprocessors in an exact multiplication algorithm. -/
theorem no_matrix_product_from_stableDigit
    (combine : stableLayer A d 1 → Four (ZMod p) → Four (ZMod p)) :
    ¬ ∀ U V : Four (ZMod p), combine (stableDigit A d U) V = U * V := by
  have zero : stableDigit A d (1 : Four (ZMod p)) = 0 := by
    apply AddMonoidHom.mem_ker.mp
    rw [stable_kernel]
    exact (readable (integralDual d.basis (action A)) (principalFrame A d.basis)).one_mem
  intro h
  have eq := (h 1 1).symm.trans ((congrArg (fun x => combine x 1)
    (zero.trans (map_zero (stableDigit A d)).symm)).trans (h 0 1))
  exact one_ne_zero (by simpa only [mul_one] using eq)

end History
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
