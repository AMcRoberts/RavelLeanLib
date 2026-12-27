/- Ravel Project, various models
Primitive integral trace witnesses and their geometric return obstruction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FirstEntryContraction
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CommonReturn
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FibreImage

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti Spin
open scoped CategoryTheory.MonObj

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "Y" => principalOrbit A d

private theorem trace_represents (f : Four O →ₗ[O] O) :
    ∃ W : Four O, ∀ X : Four O, (W * X).trace = f X := by
  let W : Four O := Matrix.of fun i j => f (Matrix.single j i 1)
  let g : Four O →ₗ[O] O := (Matrix.traceLinearMap Index O O).comp (LinearMap.mulLeft O W)
  refine ⟨W, fun X => ?_⟩
  change g X = f X
  rw [Matrix.matrix_eq_sum_single X, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (W * Matrix.single i j (X i j)).trace = f (Matrix.single i j (X i j))
  rw [Matrix.trace_mul_single, show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : O) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  change f (Matrix.single i j 1) * X i j = X i j * f (Matrix.single i j 1)
  exact mul_comm _ _

private theorem stable_digit_level_one (X : Four O) :
    (stableDigit A d ((residueMap p).mapMatrix X)).val = (carrierMatrix A d X).val 1 :=
  congrArg (stableRead A d) (point_digit A d (reduce_lift ((residueMap p).mapMatrix X)))

/-- A surviving digit admits a single integral trace probe with value one
on the original tensor and zero on the entire saturated action lattice. -/
theorem primitive_trace_of_stableDigit (X : Four O)
    (survives : stableDigit A d ((residueMap p).mapMatrix X) ≠ 0) :
    ∃ W : Four O, (W * X).trace = 1 ∧
      ∀ Z : Four O, Z ∈ (inside (D)).toSubmodule → (W * Z).trace = 0 := by
  obtain ⟨_,r,_,_,_,_,_,⟨b⟩,_⟩ := carrier_rank A d
  let x := carrierMatrix A d X
  have notDiv : ¬ ∃ y : StableTate A d, (p : O) • y = x := by
    intro h
    have z := (Tate.kernel x 1).mpr (by simpa only [pow_one] using h)
    exact survives (Subtype.ext ((stable_digit_level_one A d X).trans z))
  obtain ⟨i, ui⟩ : ∃ i, IsUnit (b.coord i x) := by
    by_contra! nonunit
    have divides (i : Fin r) : (p : O) ∣ b.coord i x := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
      by_contra h
      exact nonunit i (IsLocalRing.notMem_maximalIdeal.mp h)
    choose y hy using divides
    apply notDiv
    refine ⟨∑ i, y i • b i, ?_⟩
    calc
      _ = ∑ i, ((p : O) * y i) • b i := by
        simpa only [smul_smul] using (Finset.smul_sum (r := (p : O))
          (s := Finset.univ) (f := fun i => y i • b i))
      _ = x := by
        simp_rw [← hy]
        exact b.sum_repr x
  let f : Four O →ₗ[O] O := (↑ui.unit⁻¹ : O) • ((b.coord i).comp (carrierMatrix A d))
  have hit : f X = 1 := by
    change (↑ui.unit⁻¹ : O) * b.coord i x = 1
    exact (congrArg ((↑ui.unit⁻¹ : O) * ·) ui.unit_spec.symm).trans (Units.inv_mul ui.unit)
  obtain ⟨W,hW⟩ := trace_represents f
  refine ⟨W,(hW X).trans hit,fun Z hZ => ?_⟩
  have zero : carrierMatrix A d Z = 0 := LinearMap.mem_ker.mp (by rw [carrier_kernel]; exact hZ)
  rw [hW]
  change (↑ui.unit⁻¹ : O) * b.coord i (carrierMatrix A d Z) = 0
  rw [zero, map_zero, mul_zero]

/-- A trace probe of the saturated lattice reads the same residue from
every representative of a point tuple at that precision. -/
theorem trace_residue_of_equal_tuple (W X Z : Four O) (k : ℕ)
    (same : matrixPoints A d.basis k X = matrixPoints A d.basis k Z) :
    PadicInt.toZModPow k (W * X).trace = PadicInt.toZModPow k (W * Z).trace := by
  obtain ⟨B,h⟩ := matrix_congruence A d.basis same
  rw [h, mul_add, Matrix.trace_add, map_add, Matrix.mul_smul, Matrix.trace_smul]
  have zero : PadicInt.toZModPow k ((p : O)^k) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.subset_span rfl
  rw [smul_eq_mul, map_mul, zero, zero_mul, add_zero]

/-- The fixed trace separates the tuple from the actual orbit kernel at every
positive depth, with the same value one at every precision. -/
theorem primitive_trace_tuple (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ Z : Four O, Z ∈ (inside (D)).toSubmodule → (W * Z).trace = 0)
    (k : ℕ) :
    PadicInt.toZModPow k (W * X).trace = 1 ∧
      ∀ Z : Four O, matrixPoints A d.basis k Z ∈ orbitKernel A d.basis (H) k →
        PadicInt.toZModPow k (W * Z).trace = 0 := by
  refine ⟨by rw [hit, map_one], fun Z mem => ?_⟩
  obtain ⟨B,hB,e⟩ := orbit_matrix A d.basis (H) k _ mem
  have h : B ∈ (inside (D)).toSubmodule := by
    change integralCast p B ∈ (D).toSubmodule
    rw [← action_span] at hB
    exact hB
  rw [trace_residue_of_equal_tuple A d W Z B k e.symm, annihilates B h, map_zero]

/-- The trace also reads the stable quotient at every precision, including
when two tuples agree only after passage to the eventual kernel. -/
theorem primitive_trace_stable_residue (W X Z : Four O) (k : ℕ)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (same : (carrierMatrix A d X).val k = (carrierMatrix A d Z).val k) :
    PadicInt.toZModPow k (W * X).trace = PadicInt.toZModPow k (W * Z).trace := by
  have zero : (carrierMatrix A d (X-Z)).val k = 0 := by
    have e := congrArg (fun t : StableTate A d => t.val k) (map_sub (carrierMatrix A d) X Z)
    exact e.trans (sub_eq_zero.mpr same)
  obtain ⟨t, ht⟩ := (Tate.kernel _ _).mp zero
  obtain ⟨B, rfl⟩ := carrier_onto A d t
  have ker : X-Z-(p : O)^k • B ∈ (inside (D)).toSubmodule := by
    rw [← carrier_kernel, LinearMap.mem_ker, map_sub, map_smul, ht, sub_self]
  have e := annihilates _ ker
  rw [mul_sub, Matrix.trace_sub, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul] at e
  have r := congrArg (PadicInt.toZModPow k) e
  have zeroP : PadicInt.toZModPow k ((p : O)^k) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.subset_span rfl
  simp only [map_sub, map_zero, smul_eq_mul, map_mul, zeroP, zero_mul, sub_zero] at r
  exact sub_eq_zero.mp r


private theorem matrixPoints_drop (X : Four O) (m k : ℕ) :
    p^k • matrixPoints A d.basis (m+k) X = matrixPoints A d.basis m X :=
  funext fun i => Tate.drop (Tate.synth d.basis (X i)) k m

private theorem matrixPoints_killed' (X : Four O) (k : ℕ) :
    p^k • matrixPoints A d.basis k X = 0 :=
  funext fun i => Tate.torsion (Tate.synth d.basis (X i)) k

/-- The actual cut map from integral matrix representatives to the finite
loss of the principal tower. -/
def lossMatrix (m k : ℕ) : Four O →+ lost A d m k :=
  (((Q) (m+k)).comp (pointsHom A d.basis k)).codRestrict _ fun X =>
    ⟨matrixPoints A d.basis k X, matrixPoints_killed' A d X k, rfl⟩

theorem lossMatrix_onto (m k : ℕ) : Function.Surjective (lossMatrix A d m k) := by
  rintro ⟨y, x, hx, rfl⟩
  obtain ⟨t,e⟩ := lift_quad A d k x hx
  let X : Four O := Matrix.of fun i => (d.basis.repr (t i) : Index → O)
  have h : matrixPoints A d.basis k X = x := by
    rw [← e]
    funext i
    exact congrArg (fun u : Integral A p => u.val k) (d.basis.sum_repr (t i))
  exact ⟨X, Subtype.ext (congrArg ((Q) (m+k)) h)⟩

private def traceResidue (W : Four O) (k : ℕ) : Four O →+ ZMod (p^k) :=
  (PadicInt.toZModPow k).toAddMonoidHom.comp
    ((Matrix.traceLinearMap Index O O).comp (LinearMap.mulLeft O W)).toAddMonoidHom

private theorem traceResidue_loss_ker (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) : (lossMatrix A d m k).ker ≤ (traceResidue W k).ker := by
  intro X hx
  have e : (Q) (m+k) (matrixPoints A d.basis k X) = 0 :=
    congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
  have hk := (project_zero A d.basis (H) _ _).mp e
  have zero : (carrierMatrix A d X).val k = 0 :=
    (stable_zero A d _).mpr ⟨m+k, hk⟩
  have same : (carrierMatrix A d X).val k = (carrierMatrix A d 0).val k := by
    rw [map_zero]
    exact zero
  have hs := primitive_trace_stable_residue A d W X 0 k annihilates same
  rw [mul_zero, Matrix.trace_zero, map_zero] at hs
  exact AddMonoidHom.mem_ker.mpr hs

/-- The fixed trace probe is a character with values modulo p to the cut
depth on the actual finite loss, independently of its matrix representative. -/
def traceOnLoss (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) : lost A d m k →+ ZMod (p^k) :=
  (lossMatrix A d m k).liftOfSurjective (lossMatrix_onto A d m k)
    ⟨traceResidue W k, traceResidue_loss_ker A d W annihilates m k⟩

theorem traceOnLoss_apply_matrix (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) (X : Four O) :
    traceOnLoss A d W annihilates m k (lossMatrix A d m k X) =
      PadicInt.toZModPow k (W * X).trace := by
  unfold traceOnLoss
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem traceOnLoss_onto (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) : Function.Surjective (traceOnLoss A d W annihilates m k) := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro z
  refine ⟨z.val • lossMatrix A d m k X, ?_⟩
  rw [map_nsmul, traceOnLoss_apply_matrix, hit, map_one, nsmul_one, ZMod.natCast_zmod_val]

/-- The arithmetic backward map drops the precision of the same matrix
tuple. This identity is evaluated before applying the trace. -/
theorem backRead_matrixPoints_drop (m n k : ℕ) (X : Four O) :
    backRead A d m k ((Q) (m+k) (matrixPoints A d.basis (n+k) X)) =
      (Q) m (matrixPoints A d.basis n X) := by
  rw [back_read, matrixPoints_drop A d X n k]

/-- The fixed trace has compatible values on the consecutive cuts of a
representative. Every point of each loss cut has such a representative. -/
theorem traceOnLoss_compatible (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m j k : ℕ) (le : j ≤ k) (X : Four O) :
    traceOnLoss A d W annihilates m j (lossMatrix A d m j X) =
      ZMod.cast (traceOnLoss A d W annihilates m k (lossMatrix A d m k X)) := by
  rw [traceOnLoss_apply_matrix, traceOnLoss_apply_matrix]
  exact (PadicInt.cast_toZModPow j k le _).symm

/-- The fixed tuple has exactly the expected order even at a finite principal
quotient, at every tower stage. -/
theorem primitive_trace_point_order (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) :
    addOrderOf ((Q) m (matrixPoints A d.basis k X)) = p^k := by
  let x := (Q) m (matrixPoints A d.basis k X)
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    change p^k • (Q) m (matrixPoints A d.basis k X) = 0
    rw [← map_nsmul, matrixPoints_killed', map_zero]
  · let a := addOrderOf x
    have ha : a • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl a)
    have h : (Q) m (matrixPoints A d.basis k (a • X)) = 0 := by
      change (Q) m (pointsHom A d.basis k (a • X)) = 0
      rw [map_nsmul, map_nsmul]
      exact ha
    have hk := (project_zero A d.basis (H) m _).mp h
    have hs := (stable_zero A d _).mpr ⟨m,hk⟩
    have same : (carrierMatrix A d (a • X)).val k = (carrierMatrix A d 0).val k := by
      rw [map_zero]
      exact hs
    have r := primitive_trace_stable_residue A d W (a • X) 0 k annihilates same
    rw [Matrix.mul_zero, Matrix.trace_zero, map_zero, ← Nat.cast_smul_eq_nsmul O,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hit, mul_one, map_natCast] at r
    exact (ZMod.natCast_eq_zero_iff a (p^k)).mp r

/-- A backward geometric map kills the fixed point tuple at the gap depth.
In particular its geometric kernel contains a cyclic group of full order
at that depth. -/
theorem primitive_trace_in_common_loss (sc : scalarEndomorphisms A) (W X : Four O)
    (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f] :
    let x := (Q) (m+k) (matrixPoints A d.basis k X)
    quotientReading A d f x = 0 ∧ addOrderOf x = p^k :=
  ⟨return_annihilates A d sc m k f _ (matrixPoints_killed' A d X k),
    primitive_trace_point_order A d W X hit annihilates (m+k) k⟩

/-- Therefore a backward map with at most B geometric kernel points cannot
span a gap for which p to the gap exceeds B while a trace witness survives. -/
theorem primitive_trace_return_kernel_bound (sc : scalarEndomorphisms A) (W X : Four O)
    (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f]
    [Finite (quotientReading A d f).ker] :
    p^k ≤ Nat.card (quotientReading A d f).ker := by
  let x := (Q) (m+k) (matrixPoints A d.basis k X)
  have h := primitive_trace_in_common_loss A d sc W X hit annihilates m k f
  let x₀ : (quotientReading A d f).ker := ⟨x, h.1⟩
  have hord : addOrderOf x₀ = p^k := by
    exact (addOrderOf_injective ((quotientReading A d f).ker.subtype)
      Subtype.val_injective x₀).symm.trans h.2
  rw [← hord]
  exact addOrderOf_le_card


/-- A single matched point on a backward geometric return already forces
the entire p-power corresponding to the gap to divide its multiplier. -/
theorem primitive_trace_return_multiplier (sc : scalarEndomorphisms A) (W X : Four O)
    (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k a : ℕ) (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f]
    (agree : quotientReading A d f ((Q) (m+k) (matrixPoints A d.basis k X)) =
      a • (Q) m (matrixPoints A d.basis k X)) : p^k ∣ a := by
  have h := (primitive_trace_in_common_loss A d sc W X hit annihilates m k f).1
  rw [agree] at h
  exact (primitive_trace_point_order A d W X hit annihilates m k) ▸
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr h

/-- The integer matrix of a geometric map between the fourfold products
acts by its rows on geometric point tuples. -/
def integerTupleMap (E : Four ℤ) : Quad A →+ Quad A where
  toFun x i := ∑ j, E i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

theorem integerTupleMap_matrixPoints (E : Four ℤ) (X : Four O) (n : ℕ) :
    integerTupleMap A E (matrixPoints A d.basis n X) =
      matrixPoints A d.basis n (E.map (Int.castRingHom O) * X) := by
  funext i
  let b := d.basis
  let a (j : Index) := (E i j : O)
  have row : (E.map (Int.castRingHom O) * X) i = ∑ j, a j • X j := by
    funext l
    simp [Matrix.mul_apply, a, Finset.sum_apply]
  let eval : Integral A p →+ Points A :=
    (Pi.evalAddMonoidHom (fun _ : ℕ => Points A) n).comp (Tate.threads p (Points A)).subtype
  change (∑ j, E i j • eval (Tate.synth b (X j))) =
    eval (Tate.synth b ((E.map (Int.castRingHom O) * X) i))
  rw [row, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact (eval_integer A (E i j) (Tate.synth b (X j)) n).symm

/-- The actual backward map is represented on point tuples by multiplication
by the p-power of the gap, followed by an integral matrix. Scalarity is used
entry by entry on one copy of the surface. -/
theorem backward_return_normalized_matrix (sc : scalarEndomorphisms A)
    (m k : ℕ) (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f] :
    ∃ E : Four ℤ, ∀ x : Quad A,
      quotientReading A d f ((Q) (m+k) x) =
        (Q) m (p^k • integerTupleMap A E x) := by
  let W := quotientReading A d f
  let B := (reverseOrbit A d.basis (H) m).comp (W.comp ((Q) (m+k)))
  obtain ⟨Z,hZ⟩ := integer_rows A (scalar_on_points A sc) B (return_corners A d f)
  have killed : B (fun i => (d.basis i).val (m+k)) = 0 := by
    unfold B
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      (project_zero A d.basis (H) _ _).mpr (orbit_base A d.basis (H) _), map_zero, map_zero]
  have div (i j : Index) : (p : ℤ) ^ (m+k) ∣ Z i j := by
    have h := row_zero A d.basis (m+k) (Z i)
      (by rw [← hZ _ i, killed]; rfl) j
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at h
    exact h
  choose E hE using div
  let E' : Four ℤ := Matrix.of E
  have factor (x : Quad A) : B x = p^(m+k) • integerTupleMap A E' x := by
    funext i
    rw [hZ]
    change (∑ j, Z i j • x j) = p^(m+k) • (∑ j, E i j • x j)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hE, mul_smul, ← Int.natCast_pow, natCast_zsmul]
  have divide (r : ℕ) (x : Quad A) : ∃ y : Quad A, p^r • y = x := by
    induction r with
    | zero => exact ⟨x, by simp⟩
    | succ r ih =>
      obtain ⟨y,hy⟩ := ih
      let z : Quad A := fun i => d.divide (y i)
      exact ⟨z, by rw [pow_succ, mul_smul, show p • z = y from funext fun i => d.right (y i), hy]⟩
  refine ⟨E', fun x => ?_⟩
  obtain ⟨y, hy⟩ := divide m x
  have e := congrArg ((Q) m) (factor y)
  change (Q) m (reverseOrbit A d.basis (H) m (W ((Q) (m+k) y))) =
      (Q) m (p^(m+k) • integerTupleMap A E' y) at e
  rw [forward_back, ← map_nsmul, ← map_nsmul, hy] at e
  have rhs : p^(m+k) • integerTupleMap A E' y = p^k • integerTupleMap A E' x := by
    rw [show p^(m+k) = p^k * p^m by rw [← pow_add, add_comm], mul_smul, ← map_nsmul, hy]
  exact e.trans (congrArg ((Q) m) rhs)

/-- The normalized integer return matrix reads zero against the fixed trace
at the target depth. This uses the actual principal frame in the source
kernel and the finite output tuple of the geometric map. -/
theorem normalized_return_trace (sc : scalarEndomorphisms A) (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f] :
    ∃ E : Four ℤ,
      (∀ X : Four O, quotientReading A d f ((Q) (m+k) (matrixPoints A d.basis (m+k) X)) =
        (Q) m (matrixPoints A d.basis m (E.map (Int.castRingHom O) * X))) ∧
      PadicInt.toZModPow m (W * E.map (Int.castRingHom O)).trace = 0 := by
  obtain ⟨E, hE⟩ := backward_return_normalized_matrix A d sc m k f
  have replay (X : Four O) :
      quotientReading A d f ((Q) (m+k) (matrixPoints A d.basis (m+k) X)) =
        (Q) m (matrixPoints A d.basis m (E.map (Int.castRingHom O) * X)) := by
    rw [hE, ← map_nsmul, matrixPoints_drop, integerTupleMap_matrixPoints]
  refine ⟨E,replay,?_⟩
  have base : matrixPoints A d.basis (m+k) (1 : Four O) = fun i => (d.basis i).val (m+k) := by
    funext i
    have e : Tate.synth d.basis ((1 : Four O) i) = d.basis i := by
      apply d.basis.repr.injective
      ext j
      rw [synth_row, Module.Basis.repr_self]
      simp [Matrix.one_apply, Finsupp.single_apply]
    exact congrArg (fun z : Integral A p => z.val (m+k)) e
  have h := replay 1
  rw [base, (project_zero A d.basis (H) _ _).mpr (orbit_base A d.basis (H) _), map_zero, mul_one] at h
  have mem := (project_zero A d.basis (H) _ _).mp h.symm
  obtain ⟨Z,hZ,eq⟩ := orbit_matrix A d.basis (H) m _ mem
  have insideZ : Z ∈ (inside (D)).toSubmodule := by
    rw [← action_span] at hZ
    exact hZ
  rw [← trace_residue_of_equal_tuple A d W Z _ m eq, annihilates Z insideZ, map_zero]


/-- Reduction of the integral probe belongs to the trace orthogonal
of the actual first stable kernel. -/
theorem primitive_trace_first_orthogonal (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (Z : Four (ZMod p)) (hz : stableDigit A d Z = 0) :
    (W.map (residueMap p) * Z).trace = 0 := by
  have hk : Z ∈ (stableDigit A d).ker := AddMonoidHom.mem_ker.mpr hz
  rw [stable_kernel] at hk
  obtain ⟨B,hB,rfl⟩ := hk
  have bi : B ∈ (inside (D)).toSubmodule := hB
  change (W.map (residueMap p) * B.map (residueMap p)).trace = 0
  have e : (W * B).map (residueMap p) = W.map (residueMap p) * B.map (residueMap p) :=
    (residueMap p).mapMatrix.map_mul W B
  rw [← e, ← AddMonoidHom.map_trace, annihilates B bi, map_zero]

/-- One fixed generator and one fixed primitive trace probe suffice at every
precision when the carrier rank survives. -/
theorem rank_pos_primitive_paired_trace (b : Module.Basis Index O (Integral A p))
    (rank : carrierRank A d ≠ 0) :
    ∃ (i : Fin 4) (W : Four O),
      let X := contractionConjugation (contractionBasisChange A d b) (contractionGenerator O i)
      (W * X).trace = 1 ∧ (∀ Z : Four O, Z ∈ (inside (D)).toSubmodule → (W * Z).trace = 0) ∧
      (W.map (residueMap p) * X.map (residueMap p)).trace = 1 := by
  have e : ∃ i, stableContraction A d
      (contractionConjugation (contractionBasisChange A d b)).toRingHom i ≠ 0 := by
    by_contra! h
    exact rank (carrierRank_zero_of_paired_contractionDigits A d b h)
  obtain ⟨i,hi⟩ := e
  let X := contractionConjugation (contractionBasisChange A d b) (contractionGenerator O i)
  exact (fun ⟨W,hit,ann⟩ =>
    ⟨i,W,hit,ann,by
      change ((residueMap p).mapMatrix W * (residueMap p).mapMatrix X).trace = 1
      rw [← (residueMap p).mapMatrix.map_mul W X]
      exact (AddMonoidHom.map_trace (residueMap p) (W * X)).symm.trans
        (by rw [hit, map_one])⟩)
    (primitive_trace_of_stableDigit A d X hi)

/-- The normalized return matrix cannot agree with the witnessed primitive
tensor modulo the positive target depth. -/
theorem normalized_return_avoids_trace_class (sc : scalarEndomorphisms A) (W X : Four O)
    (hit : (W * X).trace = 1)
    (annihilates : ∀ Z : Four O, Z ∈ (inside (D)).toSubmodule → (W * Z).trace = 0)
    (m k : ℕ) (positive : 0 < m) (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f] :
    ∃ E : Four ℤ,
      (∀ T : Four O, quotientReading A d f ((Q) (m+k) (matrixPoints A d.basis (m+k) T)) =
        (Q) m (matrixPoints A d.basis m (E.map (Int.castRingHom O) * T))) ∧
      (E.map (Int.castRingHom O)).map (PadicInt.toZModPow m) ≠ X.map (PadicInt.toZModPow m) := by
  obtain ⟨E, replay, zero⟩ := normalized_return_trace A d sc W annihilates m k f
  refine ⟨E,replay,fun eq => ?_⟩
  let red := PadicInt.toZModPow (p := p) m
  have e : red (W * E.map (Int.castRingHom O)).trace = red (W * X).trace := by
    rw [AddMonoidHom.map_trace red, AddMonoidHom.map_trace red]
    change (red.mapMatrix (W * E.map (Int.castRingHom O))).trace = (red.mapMatrix (W * X)).trace
    rw [red.mapMatrix.map_mul, red.mapMatrix.map_mul]
    exact congrArg Matrix.trace (congrArg (red.mapMatrix W * ·) eq)
  rw [zero, hit, map_one] at e
  have divides : p ^ m ∣ 1 :=
    (ZMod.natCast_eq_zero_iff 1 (p ^ m)).mp (by simpa only [Nat.cast_one] using e.symm)
  have hlt : 1 < p ^ m := Nat.one_lt_pow positive.ne' (Fact.out : p.Prime).one_lt
  exact (not_le_of_gt hlt) (Nat.le_of_dvd Nat.one_pos divides)


/-- A trace taking value one has a unit entry in the integral coordinates. -/
theorem primitive_trace_unit_entry (W X : Four O) (hit : (W * X).trace = 1) :
    ∃ i j, IsUnit (W j i) := by
  by_contra! nonunit
  let M := IsLocalRing.maximalIdeal O
  have h : (W * X).trace ∈ M := by
    change (∑ j, (W * X) j j) ∈ M
    apply M.sum_mem
    intro j _
    rw [Matrix.mul_apply]
    refine M.sum_mem (fun i _ => M.mul_mem_right _ ?_)
    by_contra notMem
    exact nonunit i j (IsLocalRing.notMem_maximalIdeal.mp notMem)
  exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_one : IsUnit (1 : O)) (hit ▸ h)

/-- The (p^k)-torsion subgroup of one geometric surface. -/
abbrev traceSurfaceTorsion (k : ℕ) : AddSubgroup (Points A) :=
  ((p^k) • AddMonoidHom.id (Points A)).ker

private def traceTorsionMatrix (k : ℕ) : Four O →+ torsionQuad (p := p) A k :=
  (pointsHom A d.basis k).codRestrict _ (fun X => matrixPoints_killed' A d X k)

private theorem traceTorsionMatrix_onto (k : ℕ) : Function.Surjective (traceTorsionMatrix A d k) := by
  intro x
  obtain ⟨t,e⟩ := lift_quad A d k x.val x.property
  let X : Four O := Matrix.of fun i => (d.basis.repr (t i) : Index → O)
  refine ⟨X,Subtype.ext (funext fun i => ?_)⟩
  change matrixPoints A d.basis k X i = x.val i
  rw [← e]
  exact congrArg (fun u : Integral A p => u.val k) (d.basis.sum_repr (t i))

/-- The integral trace read as a character on the entire geometric torsion
of the fourth power. Equal geometric tuples have the same trace residue. -/
def traceOnTorsion (W : Four O) (k : ℕ) :
    torsionQuad (p := p) A k →+ ZMod (p^k) :=
  (traceTorsionMatrix A d k).liftOfSurjective (traceTorsionMatrix_onto A d k)
    ⟨traceResidue W k, by
      intro X hx
      apply AddMonoidHom.mem_ker.mpr
      have e : matrixPoints A d.basis k X = matrixPoints A d.basis k 0 := by
        have h := AddMonoidHom.mem_ker.mp hx
        exact (congrArg Subtype.val h).trans
          (congrArg Subtype.val ((traceTorsionMatrix A d k).map_zero)).symm
      change PadicInt.toZModPow k (W * X).trace = 0
      rw [trace_residue_of_equal_tuple A d W X 0 k e, mul_zero, Matrix.trace_zero, map_zero]⟩

private theorem traceOnTorsion_matrix (W : Four O) (k : ℕ) (X : Four O) :
    traceOnTorsion A d W k (traceTorsionMatrix A d k X) =
      PadicInt.toZModPow k (W * X).trace := by
  unfold traceOnTorsion
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

/-- The closed coordinate axis on geometric points, with the other entries zero. -/
def traceAxisPoint (i : Index) (a : Points A) : Quad A :=
  fun j => if j = i then a else 0

/-- Include the surface torsion in the fixed coordinate axis of the fourth power. -/
def traceAxisInclusion (i : Index) (k : ℕ) :
    traceSurfaceTorsion (p := p) A k →+ torsionQuad (p := p) A k where
  toFun a := ⟨traceAxisPoint A i a.val, by
    change p^k • traceAxisPoint A i a.val = 0
    funext j
    by_cases e : j = i
    · subst j
      change p^k • traceAxisPoint A i a.val i = 0
      rw [traceAxisPoint, if_pos rfl]
      exact a.property
    · change p^k • traceAxisPoint A i a.val j = 0
      simp [traceAxisPoint, e]⟩
  map_zero' := Subtype.ext (by funext j; simp [traceAxisPoint])
  map_add' a b := Subtype.ext (by
    funext j
    by_cases e : j = i <;> simp [traceAxisPoint, e])

/-- Restrict the fourth-power character to the actual i-th copy of
surface torsion. -/
def traceOnAxis (W : Four O) (i : Index) (k : ℕ) :
    traceSurfaceTorsion (p := p) A k →+ ZMod (p^k) :=
  (traceOnTorsion A d W k).comp (traceAxisInclusion A i k)

/-- A single unit coefficient works at every precision. Evaluation on a
single-row tensor gives a point on that axis whose character value is one. -/
theorem traceOnAxis_onto_of_unit (W : Four O) (i j : Index) (unit : IsUnit (W j i)) (k : ℕ) :
    Function.Surjective (traceOnAxis A d W i k) := by
  classical
  let E : Four O := Matrix.single i j (↑unit.unit⁻¹ : O)
  let a : traceSurfaceTorsion (p := p) A k :=
    ⟨matrixPoints A d.basis k E i, congrFun (matrixPoints_killed' A d E k) i⟩
  have axis : traceAxisInclusion A i k a = traceTorsionMatrix A d k E := by
    apply Subtype.ext
    funext l
    change traceAxisPoint A i a.val l = matrixPoints A d.basis k E l
    by_cases h : l = i
    · subst l
      exact if_pos rfl
    · rw [traceAxisPoint, if_neg h]
      change (0 : Points A) = (Tate.synth d.basis (E l)).val k
      have row : E l = 0 := by
        funext q
        simp [E, Ne.symm h]
      rw [row, map_zero]
      rfl
  have one : traceOnAxis A d W i k a = 1 := by
    change traceOnTorsion A d W k (traceAxisInclusion A i k a) = 1
    rw [axis, traceOnTorsion_matrix, Matrix.trace_mul_single]
    change PadicInt.toZModPow k (W j i * (↑unit.unit⁻¹ : O)) = 1
    have eq : W j i * (↑unit.unit⁻¹ : O) = 1 :=
      (congrArg (fun x : O => x * (↑unit.unit⁻¹ : O)) unit.unit_spec).symm.trans
        (Units.mul_inv unit.unit)
    rw [eq, map_one]
  have : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro z
  exact ⟨z.val • a, by rw [map_nsmul, one, nsmul_one, ZMod.natCast_zmod_val]⟩

/-- The primitive trace character has a surjective restriction to one
fixed surface axis at all finite depths. -/
theorem primitive_trace_fixed_axis (W X : Four O) (hit : (W * X).trace = 1) :
    ∃ i : Index, ∀ k, Function.Surjective (traceOnAxis A d W i k) := by
  obtain ⟨i,j,h⟩ := primitive_trace_unit_entry W X hit
  exact ⟨i,traceOnAxis_onto_of_unit A d W i j h⟩

/-- The kernel on that surface has exact index (p^k) at every depth. -/
theorem primitive_trace_axis_index (W X : Four O) (hit : (W * X).trace = 1) :
    ∃ i : Index, ∀ k, (traceOnAxis A d W i k).ker.index = p^k := by
  obtain ⟨i,hi⟩ := primitive_trace_fixed_axis A d W X hit
  refine ⟨i,fun k => ?_⟩
  change Nat.card (_ ⧸ (traceOnAxis A d W i k).ker) = p^k
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (hi k)).toEquiv).trans
    (Nat.card_zmod _)

/-- The usual quotient sends a torsion tuple to the corresponding actual loss. -/
def traceTorsionToLoss (m k : ℕ) : torsionQuad (p := p) A k →+ lost A d m k :=
  (((Q) (m+k)).comp (torsionQuad (p := p) A k).subtype).codRestrict _
    (fun x => ⟨x.val,x.property,rfl⟩)

/-- The torsion character is the pullback of the same trace on the loss,
whenever the trace annihilates the saturated action lattice. -/
theorem traceOnTorsion_eq_loss (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) (x : torsionQuad (p := p) A k) :
    traceOnLoss A d W annihilates m k (traceTorsionToLoss A d m k x) =
      traceOnTorsion A d W k x := by
  obtain ⟨X,rfl⟩ := traceTorsionMatrix_onto A d k x
  change traceOnLoss A d W annihilates m k (lossMatrix A d m k X) = _
  rw [traceOnLoss_apply_matrix, traceOnTorsion_matrix]

/-- The character on every actual loss is already surjective on the
projection of a single fixed surface axis. -/
theorem primitive_trace_loss_fixed_axis (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside (D)).toSubmodule → (W * B).trace = 0) :
    ∃ i : Index, ∀ m k, Function.Surjective fun x : traceSurfaceTorsion (p := p) A k =>
      traceOnLoss A d W annihilates m k (traceTorsionToLoss A d m k (traceAxisInclusion A i k x)) := by
  obtain ⟨i,hi⟩ := primitive_trace_fixed_axis A d W X hit
  refine ⟨i,fun m k z => ?_⟩
  obtain ⟨a,ha⟩ := hi k z
  exact ⟨a,(traceOnTorsion_eq_loss A d W annihilates m k _).trans ha⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
