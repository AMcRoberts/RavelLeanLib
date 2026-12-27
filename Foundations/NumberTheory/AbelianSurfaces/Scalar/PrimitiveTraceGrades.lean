/- Ravel Project, various models
The first divided correction of the actual geometric backward read and
its compatibility over the remaining finite precisions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceMultiplication
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceTowerLaw

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open PisotSpec PisotSpec.AdelicSadic Foundations.Substitutions.Model
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]
local notation "O" => ℤ_[p]

/-- Multiplication by the gap power embeds the remaining precision into
the larger residue ring. In particular division after subtraction is
unique at the remaining precision. -/
theorem traceGrade_shift_eq_iff (j h : ℕ) (x y : O) :
    PadicInt.toZModPow (j+h) ((p : O)^j * x) = PadicInt.toZModPow (j+h) ((p : O)^j * y) ↔
      PadicInt.toZModPow h x = PadicInt.toZModPow h y := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  simp only [Ideal.mem_span_singleton, pow_add]
  constructor
  · rintro ⟨z, hz⟩
    have ne : (p : O)^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact ⟨z, mul_left_cancel₀ ne (by simpa only [mul_assoc] using hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, mul_assoc]⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Y" => principalOrbit A d
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H

/-- Choose the saturated representative once at the geometric target.
The congruence only asserts agreement up to the precision of that target. -/
theorem traceGrade_normalized_representative (sc : scalarEndomorphisms A)
    (t j : ℕ) (f : (Y) (t+j) ⟶ (Y) t) [IsMonHom f] :
    ∃ (E : Four ℤ) (B L : Four O), B ∈ inside D ∧
      E.map (Int.castRingHom O) = B + (p : O)^t • L ∧
      ∀ x : Quad A, quotientReading A d f ((Q) (t+j) x) =
        (Q) t (p^j • integerTupleMap A E x) := by
  obtain ⟨E, law⟩ := backward_return_normalized_matrix A d sc t j f
  let x := matrixPoints A d.basis t (1 : Four O)
  have base : x = fun i => (d.basis i).val t := by
    funext i
    have e : Tate.synth d.basis ((1 : Four O) i) = d.basis i := by
      apply d.basis.repr.injective
      ext l
      rw [synth_row, Module.Basis.repr_self]
      simp [Matrix.one_apply, Finsupp.single_apply]
    exact congrArg (fun z : Integral A p => z.val t) e
  have mem : x ∈ (K) t := by rw [base]; exact orbit_base A d.basis H t
  obtain ⟨y,hy,hxy⟩ := (depth_drop A d t j x).mp mem
  have read := law y
  rw [(project_zero A d.basis H _ _).mpr hy, map_zero, ← map_nsmul] at read
  have img : integerTupleMap A E x ∈ (K) t := by
    exact (project_zero A d.basis H _ _).mp (hxy ▸ read.symm)
  rw [show x = matrixPoints A d.basis t (1 : Four O) from rfl,
    integerTupleMap_matrixPoints, mul_one] at img
  obtain ⟨B,hB,eq⟩ := orbit_matrix A d.basis H t _ img
  obtain ⟨L,congr⟩ := matrix_congruence A d.basis eq.symm
  refine ⟨E,B,L,?_,congr,law⟩
  change integralCast p B ∈ (D).toSubmodule
  rwa [action_span]

variable {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)

theorem matchedTrace_leading_sub_difference (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (x : fullCut A d (m+k+j) k) :
    matchedCutTrace A d hm m k le W ann
        (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) x) -
      matchedTraceDifference A d hm m j k le W ann f x =
    matchedCutTrace A d hm m k le W ann (backwardOnFullCut A d (m+k) j k f x) := by
  change _ - matchedCutTrace A d hm m k le W ann
    (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) x -
      backwardOnFullCut A d (m+k) j k f x) = _
  rw [map_sub, sub_sub_cancel]

set_option maxHeartbeats 500000 in
/-- The same integral probe reads all divided corrections at one target.
The leading matched term is removed before division, so there is no
carry from choosing a lift of that leading term. -/
theorem matchedTrace_divided_grades (sc : scalarEndomorphisms A)
    (t j : ℕ) (W : Four O)
    (ann : ∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0)
    (f : (Y) (t+j) ⟶ (Y) t) [IsMonHom f] :
    ∃ B : Four O, B ∈ inside D ∧
      (∀ X : Four O, X ∈ (inside D).toSubmodule → ((W * B) * X).trace = 0) ∧
      ∀ h m : ℕ, ∀ le : M ≤ m, m+(j+h) = t →
        ∀ (g : (Y) (m+(j+h)+j) ⟶ (Y) (m+(j+h))) [IsMonHom g],
        HEq f g → ∀ X : Four O,
          matchedCutTrace A d hm m (j+h) le W ann
              (backwardOnFullCut A d (m+(j+h)) j (j+h) g
                (torsionIntoCut A d (m+(j+h)+j) (j+h) (traceTuple A d (j+h) X))) =
            PadicInt.toZModPow (j+h) ((p : O)^j * ((W * B) * X).trace) := by
  obtain ⟨E,B,L,hB,hE,law⟩ := traceGrade_normalized_representative A d sc t j f
  refine ⟨B,hB,fun X hX => ?_,?_⟩
  · rw [mul_assoc]
    exact ann _ ((inside D).mul_mem hB hX)
  · intro h m le eq g _ same X
    subst t
    have same' := eq_of_heq same
    subst g
    let k := j+h
    let x := traceTuple A d k X
    let z := traceTuple A d k (E.map (Int.castRingHom O) * X)
    have back : backwardOnFullCut A d (m+k) j k f
        (torsionIntoCut A d (m+k+j) k x) = p^j • torsionIntoCut A d (m+k) k z := by
      apply Subtype.ext
      change quotientReading A d f ((Q) (m+k+j) x.val) = p^j • (Q) (m+k) z.val
      rw [law, show integerTupleMap A E x.val = z.val from
        integerTupleMap_matrixPoints A d E X k, map_nsmul]
    rw [back, map_nsmul, matchedCutTrace_torsion, ← traceOnTorsion_eq_loss A d W ann m k]
    change p^j • traceOnLoss A d W ann m k (lossMatrix A d m k (E.map (Int.castRingHom O) * X)) =
      PadicInt.toZModPow k ((p : O)^j * ((W * B) * X).trace)
    rw [traceOnLoss_apply_matrix, nsmul_eq_mul, ← map_natCast (PadicInt.toZModPow k),
      Nat.cast_pow, ← map_mul, traceGrade_shift_eq_iff, hE, add_mul, smul_mul_assoc,
      mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, map_add,
      map_mul, ← mul_assoc W B]
    have vanishes : PadicInt.toZModPow h ((p : O)^(m+k)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact pow_dvd_pow _ (by dsimp [k]; omega)
    rw [vanishes, zero_mul, add_zero]

/-- At any remaining precision equality of the actual cut inputs suffices
for equality of the divided readings. This includes changes of matrix
lifts and applies to any two normalized representatives giving the
actual backward read. -/
theorem matchedTrace_divided_grade_unique {m j h : ℕ} (le : M ≤ m) (W : Four O)
    (ann : ∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0)
    (f : (Y) (m+(j+h)+j) ⟶ (Y) (m+(j+h))) [IsMonHom f]
    (x y : fullCut A d (m+(j+h)+j) (j+h)) (same : x = y) (b c : O)
    (readX : matchedCutTrace A d hm m (j+h) le W ann
      (backwardOnFullCut A d (m+(j+h)) j (j+h) f x) =
        PadicInt.toZModPow (j+h) ((p : O)^j * b))
    (readY : matchedCutTrace A d hm m (j+h) le W ann
      (backwardOnFullCut A d (m+(j+h)) j (j+h) f y) =
        PadicInt.toZModPow (j+h) ((p : O)^j * c)) :
    PadicInt.toZModPow h b = PadicInt.toZModPow h c := by
  apply (traceGrade_shift_eq_iff j h b c).mp
  exact readX.symm.trans (same ▸ readY)

theorem traceGrade_coefficient_reduces (b : O) {h h' : ℕ} (le : h ≤ h') :
    ZMod.cast (PadicInt.toZModPow h' b) = PadicInt.toZModPow h b :=
  PadicInt.cast_toZModPow h h' le b

/-- All three variable positions remain separate when testing the divided
trace on tensor coefficients. Only the probe changes. -/
theorem traceGrade_matrixUnit_coefficient {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (P : Matrix I I R) (a b c d e f : I) :
    (P * ((single a b 1 * single c d 1) * single e f 1)).trace =
      if b = c ∧ d = e then P f a else 0 := by
  by_cases bc : b = c
  · subst c
    by_cases de : d = e
    · subst e
      simp [Matrix.trace_mul_single]
    · rw [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ de]
      simp [de]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ bc]
    simp [bc]

/-- A known rank-one expansion of the product on two independent slots
can be read in all correction grades by changing the linear form on
the third slot. -/
theorem traceGrades_read_shared_terms {R I G : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype G] (left right : Matrix I I R →ₗ[R] (G → R)) (out : G → Matrix I I R)
    (product : ∀ U V, U * V = ∑ g, (left U g * right V g) • out g)
    (P U V Z : Matrix I I R) :
    (P * ((U * V) * Z)).trace =
      ∑ g, left U g * right V g * (P * (out g * Z)).trace := by
  rw [product U V, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  simp only [smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Even with independent third inputs for the different grades, their
sum factors through one matrix in that slot. -/
theorem traceGrades_merge_third_slot {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype J] (P Z : J → Matrix I I R) (U V : Matrix I I R) :
    (∑ s, (P s * ((U * V) * Z s)).trace) = ((U * V) * ∑ s, Z s * P s).trace := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.trace_mul_comm (P s), mul_assoc]

/-- With the same three independent coefficient maps at the common
terminal depth, the actual indexed exit times give scalar multiples of
one coefficient tensor. -/
theorem indexedFirstEntry_trace_slots {n : ℕ} {F : AdelicSadic.Family n}
    (P : LatticePool F) (a : F.ι) {k t : ℕ} (lt : t < k)
    (i : (P.packet a).NC) (z : Fin n → ℤ)
    (L₁ L₂ L₃ : (Fin n → ℤ) → (Four ℝ →ₗ[ℝ] Four ℝ))
    (U V Z : Four ℝ) :
    let terminal := F.mat^k *ᵥ (P.offset i.val + z)
    P.indexedFirstEntry a (fun w => (L₁ w U * (L₂ w V * L₃ w Z)).trace) k t i z =
      ((P.packet a).ncKernel.survival () t i - (P.packet a).ncKernel.survival () (t+1) i) *
        (L₁ terminal U * (L₂ terminal V * L₃ terminal Z)).trace := by
  exact P.indexedFirstEntry_exact a _ lt i z

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
