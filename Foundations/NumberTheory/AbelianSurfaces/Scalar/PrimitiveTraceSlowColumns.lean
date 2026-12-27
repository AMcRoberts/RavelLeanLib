/- Ravel Project, various models
A rank-one expansion for the signed primitive trace tags of paired
indexed histories. The three variable slots are processed separately. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceShifts

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open PisotSpec PisotSpec.AdelicSadic Foundations.Substitutions.Model
open scoped CategoryTheory.MonObj

noncomputable section

section Slices
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J]
local notation "Mat" => Matrix I I K
local notation "Lin" => Mat →ₗ[K] K

private def multiplyReads (a b : Lin) : Mat →ₗ[K] Lin where
  toFun U := a U • b
  map_add' U V := by simp [map_add,add_smul]
  map_smul' c U := by simp [map_smul,smul_smul]

private theorem expandReadColumns (f : Mat →ₗ[K] Lin) (U V : Mat) :
    f U V = ∑ i, ∑ j, U i j * f (single i j 1) V := by
  have e : U = ∑ i, ∑ j, U i j • single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single U]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  calc
    f U V = f (∑ i, ∑ j, U i j • single i j (1 : K)) V :=
      congrArg (fun X => f X V) e
    _ = _ := by simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

private theorem shiftedReads_expand
    (base₁ base₂ base₃ : J → Lin) (L₁ L₂ L₃ : Lin)
    (at₀ at₁ : Fin 3 → J → K) (weight : J → K) :
    let A₁ q := base₁ q + at₁ 0 q • L₁
    let A₂ q := base₂ q + at₁ 1 q • L₂
    let A₃ q := base₃ q + at₁ 2 q • L₃
    let B₁ q := base₁ q + at₀ 0 q • L₁
    let B₂ q := base₂ q + at₀ 1 q • L₂
    let B₃ q := base₃ q + at₀ 2 q • L₃
    ∃ G₁ G₂ G₃ : I → I → Lin, ∀ U V Z : Mat,
      (∑ q, weight q * (A₁ q U * A₂ q V * A₃ q Z - B₁ q U * B₂ q V * B₃ q Z)) =
        (∑ i, ∑ j, (L₁ U * V i j) * G₁ i j Z) +
        (∑ i, ∑ j, (U i j * L₂ V) * G₂ i j Z) +
        ∑ i, ∑ j, (U i j * G₃ i j V) * L₃ Z := by
  intro A₁ A₂ A₃ B₁ B₂ B₃
  let d (r : Fin 3) (q : J) := weight q * (at₁ r q - at₀ r q)
  let T₁ : Mat →ₗ[K] Lin := ∑ q, d 0 q • multiplyReads (A₂ q) (A₃ q)
  let T₂ : Mat →ₗ[K] Lin := ∑ q, d 1 q • multiplyReads (B₁ q) (A₃ q)
  let T₃ : Mat →ₗ[K] Lin := ∑ q, d 2 q • multiplyReads (B₁ q) (B₂ q)
  refine ⟨fun i j => T₁ (single i j 1),fun i j => T₂ (single i j 1),
    fun i j => T₃ (single i j 1),fun U V Z => ?_⟩
  have term :
      (∑ q, weight q * (A₁ q U * A₂ q V * A₃ q Z - B₁ q U * B₂ q V * B₃ q Z)) =
        L₁ U * T₁ V Z + L₂ V * T₂ U Z + L₃ Z * T₃ U V := by
    simp only [T₁,T₂,T₃,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    simp only [multiplyReads,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul]
    dsimp [A₁,A₂,A₃,B₁,B₂,B₃,d]
    ring
  rw [term,expandReadColumns T₁,expandReadColumns T₂,expandReadColumns T₃]
  simp only [Finset.mul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
end Slices

section Geometric
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "K" => ZMod p
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Y" => principalOrbit A d

variable {n : ℕ} {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "Pos" => Fin n → ℤ

/-- On the same child histories, paired primitive tags admit a signed
expansion with three families of rank-one terms. Every operand is
read independently. The three families have one term per matrix entry
and no multiplicity from the number of histories. -/
theorem geometric_paired_history_slices (sc : scalarEndomorphisms A)
    (positive : carrierRank A d ≠ 0)
    {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (m j : ℕ) (le : M ≤ m) (gap : 0 < j)
    (f : (Y) (m+1+j) ⟶ (Y) (m+1)) [IsMonHom f]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (h : ℕ) (start : Fin 3 → J → (C).NC) (child : J → (C).NC)
    (c z u : Fin 3 → J → Pos)
    (path : ∀ s q, P.indexedLivePath a h (start s q) (c s q) (child q) (z s q))
    (θ : Fin 3 → Pos →+ K)
    (ℓ₁ ℓ₂ ℓ₃ : (C).NC → (Matrix I I K →ₗ[K] K))
    (L₁ L₂ L₃ : Matrix I I K →ₗ[K] K) (weight : J → K) :
    ∃ (W X : Four O)
      (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W * Z).trace = 0),
      (W*X).trace = 1 ∧
      (∀ s q, P.indexedLivePath a h (start s q) (c s q + u s q) (child q)
        (z s q + F.mat^h *ᵥ u s q)) ∧
      let tag (s : Fin 3) (w : Pos) (v : K) :=
        ZMod.ringEquivCongr (pow_one p)
          (matchedTraceDifference A d hm m j 1 le W ann f
            (torsionIntoCut A d (m+1+j) 1
              (traceTuple A d 1 (((θ s w * v).val : O) • X))))
      let A₁ q U := ℓ₁ (child q) U + tag 0 (c 0 q + u 0 q) (L₁ U)
      let A₂ q V := ℓ₂ (child q) V + tag 1 (c 1 q + u 1 q) (L₂ V)
      let A₃ q Z := ℓ₃ (child q) Z + tag 2 (c 2 q + u 2 q) (L₃ Z)
      let B₁ q U := ℓ₁ (child q) U + tag 0 (c 0 q) (L₁ U)
      let B₂ q V := ℓ₂ (child q) V + tag 1 (c 1 q) (L₂ V)
      let B₃ q Z := ℓ₃ (child q) Z + tag 2 (c 2 q) (L₃ Z)
      ∃ G₁ G₂ G₃ : I → I → (Matrix I I K →ₗ[K] K), ∀ U V Z : Matrix I I K,
        (∑ q, weight q * (A₁ q U * A₂ q V * A₃ q Z - B₁ q U * B₂ q V * B₃ q Z)) =
          (∑ i, ∑ l, (L₁ U * V i l) * G₁ i l Z) +
          (∑ i, ∑ l, (U i l * L₂ V) * G₂ i l Z) +
          ∑ i, ∑ l, (U i l * G₃ i l V) * L₃ Z := by
  obtain ⟨i,W,hit,ann,_⟩ := rank_pos_primitive_paired_trace A d d.basis positive
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O i)
  refine ⟨W,X,ann,hit,fun s q => P.indexedLivePath_shift_correction a (path s q) (u s q),?_⟩
  have tag_eq (s : Fin 3) (w : Pos) (v : K) :
      ZMod.ringEquivCongr (pow_one p)
        (matchedTraceDifference A d hm m j 1 le W ann f
          (torsionIntoCut A d (m+1+j) 1
            (traceTuple A d 1 (((θ s w * v).val : O) • X)))) = θ s w * v := by
    rw [matchedTraceDifference_residue A d hm sc m j le gap W _ ann f,
      Matrix.mul_smul,Matrix.trace_smul,show (W * X).trace = 1 from hit,
      smul_eq_mul,mul_one,map_natCast,ZMod.natCast_zmod_val]
  dsimp only
  simp_rw [tag_eq]
  simpa only [Function.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using
    (shiftedReads_expand (ℓ₁ ∘ child) (ℓ₂ ∘ child) (ℓ₃ ∘ child) L₁ L₂ L₃
      (fun s q => θ s (c s q)) (fun s q => θ s (c s q + u s q)) weight)

end Geometric
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
