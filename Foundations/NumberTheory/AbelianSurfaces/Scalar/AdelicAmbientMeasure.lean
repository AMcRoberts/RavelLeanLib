/- Ravel Project
Canonical Borel measurable space and `Global ℚ`-invariant open-positive Borel measure
`canonicalAmbientMeasure` on `Ambient ℚ = Global ℚ ⧸ Discrete.rationalCenter ℚ`,
discharging all 5 ambient measure/topology hypotheses unconditionally:
1. `ambientMeasurableSpace` / `ambientBorelSpace` / `ambientMeasurableConstSMul`;
2. Center of `GSp R` over any `ℚ`-algebra consists strictly of scalar matrices `a • 1`;
3. `PGSp₄(ℚ)` is countable and discrete inside `PGSp₄(𝔸_ℚ) = Global ℚ ⧸ center (Global ℚ)`;
4. Every group homomorphism `PGSp₄(𝔸_ℚ) →* ℝ≥0` (in particular `modularCharacter`) is trivial on
   `PGSp₄(ℚ)` via explicit 4-step symplectic Gaussian elimination over `ℚ`;
5. Exact Borel cross-section `D ⊆ PGSp₄(𝔸_ℚ)` of `PGSp₄(𝔸_ℚ) → Ambient ℚ` pushing left Haar
   measure `μ_Q.restrict D` down to a `Global ℚ`-invariant open-positive Borel measure! -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicOrbits

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp

open Matrix Betti Places Discrete NumberField IsDedekindDomain Function
open MeasureTheory MeasureTheory.Measure Topology Filter Set
open scoped NumberField.AdeleRing NNReal ENNReal Classical

noncomputable section

/-- `2×2` matrices over an arbitrary commutative ring `R`. -/
abbrev Mat2 (R : Type) : Type := Matrix (Fin 2) (Fin 2) R

/-! ### 1. Center of `GSp R` over any `ℚ`-algebra & Adjoint Discreteness of `PGSp₄(ℚ)` -/

section CenterAndGenerators

/-- Symplectic similitude diagonal element `diag(t, t, 1, 1)` with multiplier `t`. -/
def simDiag {R : Type} [CommRing R] (t : Rˣ) : GSp R :=
  ⟨(⟨fromBlocks (t.val • (1 : Mat2 R)) 0 0 1,
     fromBlocks ((↑t⁻¹ : R) • (1 : Mat2 R)) 0 0 1,
     by simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← fromBlocks_one],
     by simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← fromBlocks_one]⟩, t),
    by
      change (fromBlocks (t.val • (1 : Mat2 R)) 0 0 1)ᵀ * Matrix.J (Fin 2) R *
          fromBlocks (t.val • (1 : Mat2 R)) 0 0 1 = t.val • Matrix.J (Fin 2) R
      simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
        fromBlocks_smul]⟩

/-- Symplectic diagonal element `diag(a, b, a⁻¹, b⁻¹)` with multiplier `1`. -/
def sympDiag {R : Type} [CommRing R] (a b : Rˣ) : GSp R :=
  ⟨(⟨fromBlocks (Matrix.diagonal ![a.val, b.val]) 0 0 (Matrix.diagonal ![(↑a⁻¹ : R), (↑b⁻¹ : R)]),
     fromBlocks (Matrix.diagonal ![(↑a⁻¹ : R), (↑b⁻¹ : R)]) 0 0 (Matrix.diagonal ![a.val, b.val]),
     by
       simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
         Matrix.diagonal_mul_diagonal, ← fromBlocks_one]
       congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
     ,
     by
       simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
         Matrix.diagonal_mul_diagonal, ← fromBlocks_one]
       congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)⟩, 1),
    by
      change (fromBlocks (Matrix.diagonal ![a.val, b.val]) 0 0
          (Matrix.diagonal ![(↑a⁻¹ : R), (↑b⁻¹ : R)]))ᵀ * Matrix.J (Fin 2) R *
          fromBlocks (Matrix.diagonal ![a.val, b.val]) 0 0
            (Matrix.diagonal ![(↑a⁻¹ : R), (↑b⁻¹ : R)]) = (1 : R) • Matrix.J (Fin 2) R
      simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, Matrix.zero_mul,
        transpose_zero, Matrix.mul_zero, add_zero, zero_add, Matrix.diagonal_transpose,
        Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal, one_smul]
      congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- Scalar element `c • 1` in `GSp R` (with multiplier `c²`). -/
def scalarGSp {R : Type} [CommRing R] (c : Rˣ) : GSp R :=
  ⟨(⟨c.val • (1 : Four R), (↑c⁻¹ : R) • (1 : Four R),
      by simp [smul_smul],
      by simp [smul_smul]⟩, c * c),
    by
      change (c.val • (1 : Four R))ᵀ * Matrix.J (Fin 2) R * (c.val • (1 : Four R)) =
        (c * c).val • Matrix.J (Fin 2) R
      simp [Matrix.transpose_smul, mul_smul]⟩

theorem scalarGSp_mem_center {R : Type} [CommRing R] (c : Rˣ) :
    scalarGSp c ∈ Subgroup.center (GSp R) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (mul_comm _ _)
  change g.val.1.val * (c.val • (1 : Four R)) = (c.val • (1 : Four R)) * g.val.1.val
  simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Every element in the center of `GSp R` over a `ℚ`-algebra `R` is a scalar matrix `c • 1`! -/
theorem center_gsp_eq_scalar {R : Type} [CommRing R] [Algebra ℚ R] {z : GSp R}
    (hz : z ∈ Subgroup.center (GSp R)) :
    ∃ c : Rˣ, z.val.1.val = c.val • (1 : Four R) := by
  rw [Subgroup.mem_center_iff] at hz
  -- Commute with `sympDiag 2 3` (which has 4 pairwise distinct diagonal entries `2, 3, 1/2, 1/3`).
  let u2 : Rˣ := Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))
  let u3 : Rˣ := Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (3 : ℚ) (by norm_num))
  let D := sympDiag u2 u3
  have hD : D * z = z * D := hz D
  have hD_mat : D.val.1.val * z.val.1.val = z.val.1.val * D.val.1.val :=
    congrArg (fun g : GSp R => g.val.1.val) hD
  -- Compute diagonal entries of `D` as `d : Index → ℚ` pushed to `R`.
  let d : Index → ℚ := fun i => match i with
    | Sum.inl 0 => 2
    | Sum.inl 1 => 3
    | Sum.inr 0 => 2⁻¹
    | Sum.inr 1 => 3⁻¹
  have hD_eq : D.val.1.val = Matrix.diagonal (fun i => algebraMap ℚ R (d i)) := by
    ext i j
    cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [D, sympDiag, d, u2, u3, Matrix.diagonal]
  have hdiag : ∀ i j : Index, i ≠ j → z.val.1.val i j = 0 := by
    intro i j hij
    have he := congrFun (congrFun hD_mat i) j
    rw [hD_eq, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hsub : algebraMap ℚ R (d i - d j) * z.val.1.val i j = 0 := by
      rw [map_sub, sub_mul, he, mul_comm (z.val.1.val i j), sub_self]
    have hne : d i - d j ≠ 0 := by
      cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
        simp [d] at hij ⊢ <;> norm_num
    have hinv := congrArg (fun x => algebraMap ℚ R (d i - d j)⁻¹ * x) hsub
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul, mul_zero] at hinv
    exact hinv
  -- Now commute with `siegelGroup 1 1 1` to equate all 4 diagonal entries!
  let S := siegelGroup (1 : R) 1 1
  have hS_mat : S.val.1.val * z.val.1.val = z.val.1.val * S.val.1.val :=
    congrArg (fun g : GSp R => g.val.1.val) (hz S)
  have he02 : z.val.1.val (Sum.inl 0) (Sum.inl 0) = z.val.1.val (Sum.inr 0) (Sum.inr 0) := by
    have h := congrFun (congrFun hS_mat (Sum.inl 0)) (Sum.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, S, siegelGroup,
      siegelMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inl 1),
      hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inr 0),
      hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inr 1),
      hdiag _ _ (by decide : (Sum.inl 1 : Index) ≠ Sum.inr 0),
      hdiag _ _ (by decide : (Sum.inr 1 : Index) ≠ Sum.inr 0)] at h
    linear_combination -h
  have he03 : z.val.1.val (Sum.inl 0) (Sum.inl 0) = z.val.1.val (Sum.inr 1) (Sum.inr 1) := by
    have h := congrFun (congrFun hS_mat (Sum.inl 0)) (Sum.inr 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, S, siegelGroup,
      siegelMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inl 1),
      hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inr 0),
      hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inr 1),
      hdiag _ _ (by decide : (Sum.inl 1 : Index) ≠ Sum.inr 1),
      hdiag _ _ (by decide : (Sum.inr 0 : Index) ≠ Sum.inr 1)] at h
    linear_combination -h
  have he13 : z.val.1.val (Sum.inl 1) (Sum.inl 1) = z.val.1.val (Sum.inr 1) (Sum.inr 1) := by
    have h := congrFun (congrFun hS_mat (Sum.inl 1)) (Sum.inr 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, S, siegelGroup,
      siegelMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, hdiag _ _ (by decide : (Sum.inl 1 : Index) ≠ Sum.inl 0),
      hdiag _ _ (by decide : (Sum.inl 0 : Index) ≠ Sum.inr 1),
      hdiag _ _ (by decide : (Sum.inl 1 : Index) ≠ Sum.inr 0),
      hdiag _ _ (by decide : (Sum.inl 1 : Index) ≠ Sum.inr 1),
      hdiag _ _ (by decide : (Sum.inr 0 : Index) ≠ Sum.inr 1)] at h
    linear_combination -h
  let c_val : R := z.val.1.val (Sum.inl 0) (Sum.inl 0)
  have hmat : z.val.1.val = c_val • (1 : Four R) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      cases i with
      | inl a => fin_cases a <;> simp [c_val, he13, he03]
      | inr a => fin_cases a <;> simp [c_val, ← he02, ← he03]
    · simp [hdiag i j hij, Matrix.one_apply_ne hij]
  have hinv_mat : z.val.1.inv * z.val.1.val = 1 := z.val.1.inv_val
  rw [hmat, Matrix.mul_smul, Matrix.mul_one] at hinv_mat
  let cinv_val : R := z.val.1.inv (Sum.inl 0) (Sum.inl 0)
  have hmul1 : cinv_val * c_val = 1 := by
    have h := congrFun (congrFun hinv_mat (Sum.inl 0)) (Sum.inl 0)
    simpa [cinv_val, mul_comm] using h
  exact ⟨⟨c_val, cinv_val, by rw [mul_comm]; exact hmul1, hmul1⟩, hmat⟩

/-! ### 2. Explicit Generation of `GSp ℚ` & Triviality of Any `PGSp₄(𝔸_ℚ) →* ℝ≥0` on `PGSp₄(ℚ)` -/

/-- Levi embedding `GL₂(R) → GSp R`, `A ↦ fromBlocks A 0 0 A⁻ᵀ`. -/
def leviGSp {R : Type} [CommRing R] (A : (Mat2 R)ˣ) : GSp R :=
  ⟨(⟨fromBlocks A.val 0 0 A.invᵀ, fromBlocks A.inv 0 0 A.valᵀ,
      by
        simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          ← Matrix.transpose_mul, A.val_inv, A.inv_val, transpose_one, fromBlocks_one]
      ,
      by
        simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          ← Matrix.transpose_mul, A.val_inv, A.inv_val, transpose_one, fromBlocks_one]⟩, 1),
    by
      change (fromBlocks A.val 0 0 A.invᵀ)ᵀ * Matrix.J (Fin 2) R *
          fromBlocks A.val 0 0 A.invᵀ = (1 : R) • Matrix.J (Fin 2) R
      simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, Matrix.zero_mul,
        transpose_zero, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_transpose,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, one_smul, neg_zero,
        ← Matrix.transpose_mul, A.inv_val, A.val_inv, transpose_one]⟩

/-- Standard Weyl inversion `J = fromBlocks 0 (-1) 1 0` in `GSp R`. -/
def weylJ (R : Type) [CommRing R] : GSp R :=
  ⟨(⟨fromBlocks (0 : Mat2 R) (-1) 1 0, fromBlocks (0 : Mat2 R) 1 (-1) 0,
      by simp [fromBlocks_multiply, fromBlocks_one],
      by simp [fromBlocks_multiply, fromBlocks_one]⟩, 1),
    by
      change (fromBlocks (0 : Mat2 R) (-1) 1 0)ᵀ * Matrix.J (Fin 2) R *
          fromBlocks 0 (-1) 1 0 = (1 : R) • Matrix.J (Fin 2) R
      simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply]⟩

/-- Lower symmetric unipotent shear `fromBlocks 1 0 B 1` in `GSp R`. -/
def lowerSiegel {R : Type} [CommRing R] (x y z : R) : GSp R :=
  weylJ R * siegelGroup (-x) (-y) (-z) * (weylJ R)⁻¹

theorem lowerSiegel_mat {R : Type} [CommRing R] (x y z : R) :
    (lowerSiegel x y z).val.1.val = fromBlocks 1 0 !![x, y; y, z] 1 := by
  change (fromBlocks (0 : Mat2 R) (-1) 1 0) * siegelMatrix (-x) (-y) (-z) *
      fromBlocks 0 1 (-1) 0 = fromBlocks 1 0 !![x, y; y, z] 1
  simp only [siegelMatrix, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `A ∈ GL₂(ℚ)` is a product of elementary shears, diagonal matrices, and the swap `!![0,1;1,0]`,
so any homomorphism `χ : GSp ℚ →* M` killing `simDiag`, `siegelGroup`, `weylJ`, and `leviGSp`
kills all of `GSp ℚ`! -/
theorem hom_eq_one_on_gsp_rat {M : Type} [CommMonoid M]
    (χ : GSp ℚ →* M)
    (hsim : ∀ t : ℚˣ, χ (simDiag t) = 1)
    (hsieg : ∀ x y z : ℚ, χ (siegelGroup x y z) = 1)
    (hJ : χ (weylJ ℚ) = 1)
    (hgl : ∀ A : (Mat2 ℚ)ˣ, χ (leviGSp A) = 1)
    (g : GSp ℚ) : χ g = 1 := by
  have hlow (x y z : ℚ) : χ (lowerSiegel x y z) = 1 := by
    rw [lowerSiegel, map_mul, map_mul, hJ, hsieg, one_mul, one_mul]
    have hJi : χ (weylJ ℚ) * χ (weylJ ℚ)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rwa [hJ, one_mul] at hJi
  have hmul_J : multiplier ℚ (weylJ ℚ) = 1 := rfl
  have hmul_levi : ∀ A : (Mat2 ℚ)ˣ, multiplier ℚ (leviGSp A) = 1 := fun _ => rfl
  have hmul_sieg : ∀ x y z : ℚ, multiplier ℚ (siegelGroup x y z) = 1 := fun _ _ _ => rfl
  have hmul_low : ∀ x y z : ℚ, multiplier ℚ (lowerSiegel x y z) = 1 := fun x y z => by
    rw [lowerSiegel, map_mul, map_mul, map_inv, hmul_J, hmul_sieg, one_mul, inv_one, mul_one]
  let μ := multiplier ℚ g
  let g₁ := simDiag μ⁻¹ * g
  have hg_eq : g = simDiag μ * g₁ := by
    dsimp only [g₁]
    rw [← mul_assoc]
    have h1 : simDiag μ * simDiag μ⁻¹ = 1 := by
      apply Subtype.ext
      refine Prod.ext (Units.ext ?_) (mul_inv_cancel μ)
      change fromBlocks (μ.val • (1 : Mat2 ℚ)) 0 0 1 *
          fromBlocks ((↑μ⁻¹ : ℚ) • (1 : Mat2 ℚ)) 0 0 1 = 1
      simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one]
    rw [h1, one_mul]
  rw [hg_eq, map_mul, hsim μ, one_mul]
  suffices hsp : ∀ h : GSp ℚ, multiplier ℚ h = 1 → χ h = 1 by
    apply hsp g₁
    change multiplier ℚ (simDiag μ⁻¹ * g) = 1
    rw [map_mul]
    exact inv_mul_cancel μ
  -- Now prove `χ h = 1` for every `h ∈ Sp₄(ℚ)` (`multiplier ℚ h = 1`) via 4-step elimination!
  intro h hμ
  -- Helper: left multiplication by elements in `ker χ` preserves `χ h = 1`.
  have hmul_ker : ∀ k h' : GSp ℚ, χ k = 1 → χ (k * h') = 1 → χ h' = 1 := by
    intro k h' hk hkh
    rw [map_mul, hk, one_mul] at hkh
    exact hkh
  -- Step 1: get a `h1` in the same `ker χ`-coset with `(h1 0 0, h1 1 0) ≠ (0, 0)`.
  have hstep1 : ∃ h1 : GSp ℚ, multiplier ℚ h1 = 1 ∧ χ h1 = χ h ∧
      (h1.val.1.val (Sum.inl 0) (Sum.inl 0) ≠ 0 ∨ h1.val.1.val (Sum.inl 1) (Sum.inl 0) ≠ 0) := by
    by_cases htop : h.val.1.val (Sum.inl 0) (Sum.inl 0) ≠ 0 ∨ h.val.1.val (Sum.inl 1) (Sum.inl 0) ≠ 0
    · exact ⟨h, hμ, rfl, htop⟩
    · push Not at htop
      refine ⟨weylJ ℚ * h, by rw [map_mul, hmul_J, hμ, one_mul], by rw [map_mul, hJ, one_mul], ?_⟩
      by_contra hbot
      push Not at hbot
      -- Then column `Sum.inl 0` of `h` is identically 0, contradicting invertibility!
      have hcol0 : ∀ i : Index, h.val.1.val i (Sum.inl 0) = 0 := by
        intro i
        cases i with
        | inl a => fin_cases a; exact htop.1; exact htop.2
        | inr a =>
          fin_cases a
          · have h1 := hbot.1
            change (((fromBlocks (0 : Mat2 ℚ) (-1) 1 0 : Four ℚ) * h.val.1.val)) (Sum.inl 0) (Sum.inl 0) = 0 at h1
            simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h1
            exact h1
          · have h2 := hbot.2
            change (((fromBlocks (0 : Mat2 ℚ) (-1) 1 0 : Four ℚ) * h.val.1.val)) (Sum.inl 1) (Sum.inl 0) = 0 at h2
            simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h2
            exact h2
      have h10 := congrFun (congrFun h.val.1.inv_val (Sum.inl 0)) (Sum.inl 0)
      simp only [Matrix.mul_apply, hcol0, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq] at h10
      exact zero_ne_one h10
  obtain ⟨h1, hμ1, hχ1, hnz1⟩ := hstep1
  rw [← hχ1]
  -- Step 2: use `leviGSp A` (`A ∈ GL₂(ℚ)`) to send top half of column 1 to `(1, 0)`.
  have hstep2 : ∃ h2 : GSp ℚ, multiplier ℚ h2 = 1 ∧ χ h2 = χ h1 ∧
      h2.val.1.val (Sum.inl 0) (Sum.inl 0) = 1 ∧ h2.val.1.val (Sum.inl 1) (Sum.inl 0) = 0 := by
    let u := h1.val.1.val (Sum.inl 0) (Sum.inl 0)
    let v := h1.val.1.val (Sum.inl 1) (Sum.inl 0)
    by_cases hu : u ≠ 0
    · let A : (Mat2 ℚ)ˣ :=
        ⟨!![u⁻¹, 0; -v, u], !![u, 0; v, u⁻¹],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu] <;> field_simp [hu] <;> ring,
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu] <;> field_simp [hu] <;> ring⟩
      refine ⟨leviGSp A * h1, by rw [map_mul, hmul_levi, hμ1, one_mul], by rw [map_mul, hgl A, one_mul], ?_, ?_⟩
      · change (fromBlocks A.val 0 0 A.invᵀ * h1.val.1.val) (Sum.inl 0) (Sum.inl 0) = 1
        simp [A, u, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, inv_mul_cancel₀ hu]
      · change (fromBlocks A.val 0 0 A.invᵀ * h1.val.1.val) (Sum.inl 1) (Sum.inl 0) = 0
        simp [A, u, v, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    · have hv : v ≠ 0 := hnz1.resolve_left hu
      push Not at hu
      let A : (Mat2 ℚ)ˣ :=
        ⟨!![0, v⁻¹; 1, 0], !![0, 1; v, 0],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv]⟩
      refine ⟨leviGSp A * h1, by rw [map_mul, hmul_levi, hμ1, one_mul], by rw [map_mul, hgl A, one_mul], ?_, ?_⟩
      · change (fromBlocks A.val 0 0 A.invᵀ * h1.val.1.val) (Sum.inl 0) (Sum.inl 0) = 1
        simp [A, v, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, inv_mul_cancel₀ hv]
      · change (fromBlocks A.val 0 0 A.invᵀ * h1.val.1.val) (Sum.inl 1) (Sum.inl 0) = 0
        simp [A, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        exact hu
  obtain ⟨h2, hμ2, hχ2, he2_00, he2_10⟩ := hstep2
  rw [← hχ2]
  -- Step 3: use `lowerSiegel` to clear the bottom half of column 1, making column 1 = `e₁`.
  let c0 := h2.val.1.val (Sum.inr 0) (Sum.inl 0)
  let c1 := h2.val.1.val (Sum.inr 1) (Sum.inl 0)
  let h3 := lowerSiegel (-c0) (-c1) 0 * h2
  have hχ3 : χ h3 = χ h2 := by rw [map_mul, hlow, one_mul]
  have hμ3 : multiplier ℚ h3 = 1 := by
    change multiplier ℚ (lowerSiegel (-c0) (-c1) 0 * h2) = 1
    rw [map_mul, hmul_low, hμ2, one_mul]
  have h3_col0 : ∀ i : Index, h3.val.1.val i (Sum.inl 0) = (1 : Four ℚ) i (Sum.inl 0) := by
    intro i
    change ((lowerSiegel (-c0) (-c1) 0).val.1.val * h2.val.1.val) i (Sum.inl 0) = _
    rw [lowerSiegel_mat]
    cases i with
    | inl a => fin_cases a <;> simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, he2_00, he2_10]
    | inr a => fin_cases a <;> simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, he2_00, he2_10, c0, c1]
  rw [← hχ3]
  -- Symplectic identity on `h3` forces row `Sum.inr 0` of `h3` to be `(0, 0, 1, 0)`.
  have h3_row2 : ∀ j : Index, h3.val.1.val (Sum.inr 0) j = (1 : Four ℚ) (Sum.inr 0) j := by
    intro j
    have hsym := h3.property
    change (h3.val.1.val)ᵀ * Matrix.J (Fin 2) ℚ * h3.val.1.val = (multiplier ℚ h3).val • Matrix.J (Fin 2) ℚ at hsym
    rw [hμ3, Units.val_one, one_smul] at hsym
    have h := congrFun (congrFun hsym (Sum.inl 0)) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      h3_col0, Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
      reduceCtorEq, Sum.inl.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte] at h
    cases j with
    | inl b => fin_cases b <;> simp [Matrix.one_apply] at h ⊢ <;> linarith
    | inr b => fin_cases b <;> simp [Matrix.one_apply] at h ⊢ <;> linarith
  -- Step 4: make column 2 equal to `e₂` while preserving column 1 = `e₁`!
  -- First ensure `h4 (Sum.inl 1) (Sum.inl 1) ≠ 0` using `siegelGroup 0 0 1` if needed.
  have hstep4a : ∃ h4 : GSp ℚ, multiplier ℚ h4 = 1 ∧ χ h4 = χ h3 ∧
      (∀ i, h4.val.1.val i (Sum.inl 0) = (1 : Four ℚ) i (Sum.inl 0)) ∧
      h4.val.1.val (Sum.inr 0) (Sum.inl 1) = 0 ∧
      h4.val.1.val (Sum.inl 1) (Sum.inl 1) ≠ 0 := by
    by_cases hu1 : h3.val.1.val (Sum.inl 1) (Sum.inl 1) ≠ 0
    · exact ⟨h3, hμ3, rfl, h3_col0, by simpa using h3_row2 (Sum.inl 1), hu1⟩
    · push Not at hu1
      -- Since column 2 is linearly independent from column 1 = `e₁`, and `h3 (inr 0) (inl 1) = 0`,
      -- we must have `h3 (inr 1) (inl 1) ≠ 0`!
      have hu3 : h3.val.1.val (Sum.inr 1) (Sum.inl 1) ≠ 0 := by
        intro hu3z
        -- Then column 2 is a scalar multiple of column 1, contradicting `h3.inv * h3 = 1`!
        let α := h3.val.1.val (Sum.inl 0) (Sum.inl 1)
        have hcol2 : ∀ i, h3.val.1.val i (Sum.inl 1) = α * h3.val.1.val i (Sum.inl 0) := by
          intro i
          cases i with
          | inl a =>
            fin_cases a
            · simp [α, h3_col0]
            · simp [hu1, h3_col0]
          | inr a =>
            fin_cases a
            · simp [h3_row2]
            · simp [hu3z, h3_col0]
        have h11 := congrFun (congrFun h3.val.1.inv_val (Sum.inl 1)) (Sum.inl 1)
        have h10 := congrFun (congrFun h3.val.1.inv_val (Sum.inl 1)) (Sum.inl 0)
        simp only [Matrix.mul_apply, hcol2] at h11
        have hpull : ∑ x, h3.val.1.inv (Sum.inl 1) x * (α * h3.val.1.val x (Sum.inl 0)) =
            α * ∑ x, h3.val.1.inv (Sum.inl 1) x * h3.val.1.val x (Sum.inl 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull] at h11
        simp only [Matrix.mul_apply] at h10
        rw [h10] at h11
        simp at h11
      refine ⟨siegelGroup 0 0 1 * h3, by rw [map_mul, hmul_sieg, hμ3, one_mul],
        by rw [map_mul, hsieg, one_mul], ?_, ?_, ?_⟩
      · intro i
        change ((siegelMatrix (0 : ℚ) 0 1 : Four ℚ) * h3.val.1.val) i (Sum.inl 0) = _
        cases i with
        | inl a => fin_cases a <;> simp [siegelMatrix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h3_col0]
        | inr a => fin_cases a <;> simp [siegelMatrix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h3_col0]
      · change ((siegelMatrix (0 : ℚ) 0 1 : Four ℚ) * h3.val.1.val) (Sum.inr 0) (Sum.inl 1) = 0
        simp [siegelMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h3_row2]
      · change ((siegelMatrix (0 : ℚ) 0 1 : Four ℚ) * h3.val.1.val) (Sum.inl 1) (Sum.inl 1) ≠ 0
        simpa [siegelMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hu1] using hu3
  obtain ⟨h4, hμ4, hχ4, h4_col0, h4_21, h4_11⟩ := hstep4a
  rw [← hχ4]
  -- Clear `(inr 1, inl 1)` with `lowerSiegel 0 0 (-u3 / u1)`, then send column 2 to `e₂` with `leviGSp`!
  let u1 := h4.val.1.val (Sum.inl 1) (Sum.inl 1)
  have hu1_ne : u1 ≠ 0 := h4_11
  let u3 := h4.val.1.val (Sum.inr 1) (Sum.inl 1)
  let h5 := lowerSiegel 0 0 (-u3 / u1) * h4
  have hχ5 : χ h5 = χ h4 := by rw [map_mul, hlow, one_mul]
  have hμ5 : multiplier ℚ h5 = 1 := by
    change multiplier ℚ (lowerSiegel 0 0 (-u3 / u1) * h4) = 1
    rw [map_mul, hmul_low, hμ4, one_mul]
  let v0 := h5.val.1.val (Sum.inl 0) (Sum.inl 1)
  let A5 : (Mat2 ℚ)ˣ :=
    ⟨!![1, -v0 / u1; 0, u1⁻¹], !![1, v0; 0, u1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu1_ne] <;> field_simp [hu1_ne] <;> ring,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu1_ne] <;> field_simp [hu1_ne] <;> ring⟩
  let h6 := leviGSp A5 * h5
  have hχ6 : χ h6 = χ h4 := by rw [map_mul, hgl A5, one_mul, hχ5]
  have hμ6 : multiplier ℚ h6 = 1 := by
    change multiplier ℚ (leviGSp A5 * h5) = 1
    rw [map_mul, hmul_levi, hμ5, one_mul]
  rw [← hχ6]
  -- Check that `h6` has `blockA = 1` and `blockC = 0`!
  have h5_col0 : ∀ i, h5.val.1.val i (Sum.inl 0) = (1 : Four ℚ) i (Sum.inl 0) := by
    intro i
    change ((lowerSiegel 0 0 (-u3 / u1)).val.1.val * h4.val.1.val) i (Sum.inl 0) = _
    rw [lowerSiegel_mat]
    cases i with
    | inl a => fin_cases a <;> simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h4_col0]
    | inr a => fin_cases a <;> simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h4_col0]
  have h5_11 : h5.val.1.val (Sum.inl 1) (Sum.inl 1) = u1 := by
    change ((lowerSiegel 0 0 (-u3 / u1)).val.1.val * h4.val.1.val) (Sum.inl 1) (Sum.inl 1) = u1
    rw [lowerSiegel_mat]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, u1]
  have h5_21 : h5.val.1.val (Sum.inr 0) (Sum.inl 1) = 0 := by
    change ((lowerSiegel 0 0 (-u3 / u1)).val.1.val * h4.val.1.val) (Sum.inr 0) (Sum.inl 1) = 0
    rw [lowerSiegel_mat]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h4_21]
  have h5_31 : h5.val.1.val (Sum.inr 1) (Sum.inl 1) = 0 := by
    change ((lowerSiegel 0 0 (-u3 / u1)).val.1.val * h4.val.1.val) (Sum.inr 1) (Sum.inl 1) = 0
    rw [lowerSiegel_mat]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte, zero_mul, zero_add, one_mul, u1, u3]
    field_simp [h4_11]; ring
  -- Now `h6` has columns `inl 0` and `inl 1` equal to `e₁` and `e₂`!
  have h6_inl : ∀ i (a : Fin 2), h6.val.1.val i (Sum.inl a) = (1 : Four ℚ) i (Sum.inl a) := by
    intro i a
    change (fromBlocks A5.val 0 0 A5.invᵀ * h5.val.1.val) i (Sum.inl a) = _
    cases i with
    | inl b =>
      fin_cases a <;> fin_cases b <;>
        simp [A5, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h5_col0, h5_11, v0]
      · field_simp [hu1_ne]; ring
      · exact inv_mul_cancel₀ hu1_ne
    | inr b =>
      fin_cases a <;> fin_cases b <;>
        simp [A5, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h5_col0, h5_21, h5_31]
  -- Symplectic condition on `h6` forces `h6 ∈ unipotent .siegel ℚ`, hence `h6 = siegelGroup ...`!
  have h6_mem : h6 ∈ unipotent .siegel ℚ := by
    have h6_inr : ∀ (a b : Fin 2), h6.val.1.val (Sum.inr a) (Sum.inr b) = (1 : Mat2 ℚ) a b := by
      intro a b
      have hsym := h6.property
      change (h6.val.1.val)ᵀ * Matrix.J (Fin 2) ℚ * h6.val.1.val = (multiplier ℚ h6).val • Matrix.J (Fin 2) ℚ at hsym
      rw [hμ6, Units.val_one, one_smul] at hsym
      have h := congrFun (congrFun hsym (Sum.inl a)) (Sum.inr b)
      fin_cases a <;> fin_cases b <;>
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          h6_inl, Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
          reduceCtorEq, Sum.inl.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
          ↓reduceIte] at h ⊢; simp at h ⊢; linarith)
    have hlow6 : lowers .siegel ((standard ℚ h6).val - 1) := by
      intro i j hij
      cases i <;> cases j <;> simp [grade] at hij
      · rename_i a b
        change h6.val.1.val (Sum.inl a) (Sum.inl b) - (1 : Four ℚ) (Sum.inl a) (Sum.inl b) = 0
        rw [h6_inl, sub_self]
      · rename_i a b
        change h6.val.1.val (Sum.inr a) (Sum.inl b) - (1 : Four ℚ) (Sum.inr a) (Sum.inl b) = 0
        rw [h6_inl, sub_self]
      · rename_i a b
        change h6.val.1.val (Sum.inr a) (Sum.inr b) - (1 : Four ℚ) (Sum.inr a) (Sum.inr b) = 0
        rw [h6_inr]; simp [Matrix.one_apply]
    let B6 : Mat2 ℚ := h6.val.1.val.submatrix Sum.inl Sum.inr
    have h6_blk : h6.val.1.val = fromBlocks 1 B6 0 1 := by
      ext i j
      cases i <;> cases j <;> rename_i a b
      · rw [h6_inl]; simp [Matrix.one_apply]
      · rfl
      · rw [h6_inl]; simp
      · rw [h6_inr]; simp [Matrix.one_apply]
    have hinv_eq : h6.val.1.inv = fromBlocks 1 (-B6) 0 1 := by
      have hmul : h6.val.1.val * fromBlocks 1 (-B6) 0 1 = 1 := by
        rw [h6_blk, fromBlocks_multiply]
        simp [fromBlocks_one]
      have h := congrArg (fun M => h6.val.1.inv * M) hmul
      rw [← Matrix.mul_assoc, h6.val.1.inv_val, Matrix.one_mul, Matrix.mul_one] at h
      exact h.symm
    refine ⟨hμ6, hlow6, ?_⟩
    intro i j hij
    change h6.val.1.inv i j - (1 : Four ℚ) i j = 0
    rw [hinv_eq]
    cases i <;> cases j <;> simp [grade] at hij <;> simp [Matrix.one_apply]
  rw [eq_siegelGroup_of_mem_unipotent h6_mem]
  exact hsieg _ _ _

/-- Every homomorphism `χ : GSp ℚ →* M` (into a commutative monoid without 2-torsion)
that kills `scalarGSp` is identically `1` on ALL of `GSp ℚ`! -/
theorem hom_eq_one_of_kills_center {M : Type} [CommMonoid M]
    (hsq : ∀ x : M, x * x = 1 → x = 1)
    (χ : GSp ℚ →* M)
    (hcen : ∀ c : ℚˣ, χ (scalarGSp c) = 1)
    (g : GSp ℚ) : χ g = 1 := by
  have hcancel_self : ∀ a : GSp ℚ, χ a * χ a = χ a → χ a = 1 := fun a h => by
    have h1 := congrArg (fun y => y * χ a⁻¹) h
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h1
    exact h1
  have hinv_conj : ∀ a b : GSp ℚ, χ (a * b * a⁻¹) = χ b := fun a b => by
    rw [map_mul, map_mul, mul_comm (χ a), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  -- (1) `weylJ ℚ`: `(weylJ ℚ)² = scalarGSp (-1)`!
  have hJ : χ (weylJ ℚ) = 1 := by
    apply hsq
    rw [← map_mul]
    have hJ2 : weylJ ℚ * weylJ ℚ = scalarGSp (-1) := by
      apply Subtype.ext
      refine Prod.ext (Units.ext ?_) (by simp [weylJ, scalarGSp])
      change fromBlocks (0 : Mat2 ℚ) (-1) 1 0 * fromBlocks 0 (-1) 1 0 = (-1 : ℚ) • (1 : Four ℚ)
      simp [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    rw [hJ2]
    exact hcen (-1)
  -- (2) `simDiag t`: `weylJ * simDiag t * weylJ⁻¹ = scalarGSp t * (simDiag t)⁻¹`!
  have hsim : ∀ t : ℚˣ, χ (simDiag t) = 1 := by
    intro t
    have hconj : weylJ ℚ * simDiag t * (weylJ ℚ)⁻¹ = scalarGSp t * (simDiag t)⁻¹ := by
      apply Subtype.ext
      refine Prod.ext (Units.ext ?_) (by
        change (1 : ℚˣ) * t * 1⁻¹ = (t * t) * t⁻¹
        simp)
      change fromBlocks (0 : Mat2 ℚ) (-1) 1 0 * fromBlocks (t.val • (1 : Mat2 ℚ)) 0 0 1 *
          fromBlocks 0 1 (-1) 0 =
        (t.val • (1 : Four ℚ)) * fromBlocks ((↑t⁻¹ : ℚ) • (1 : Mat2 ℚ)) 0 0 1
      simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_smul]
    have h1 := hinv_conj (weylJ ℚ) (simDiag t)
    rw [hconj, map_mul, hcen t, one_mul] at h1
    apply hsq
    conv_lhs => rhs; rw [← h1]
    rw [← map_mul, mul_inv_cancel, map_one]
  -- (3) `sympDiag a b`: `weylJ * sympDiag a b * weylJ⁻¹ = (sympDiag a b)⁻¹`!
  have hsym : ∀ a b : ℚˣ, χ (sympDiag a b) = 1 := by
    intro a b
    have hconj : weylJ ℚ * sympDiag a b * (weylJ ℚ)⁻¹ = (sympDiag a b)⁻¹ := by
      apply Subtype.ext
      refine Prod.ext (Units.ext ?_) (by simp [weylJ, sympDiag])
      change fromBlocks (0 : Mat2 ℚ) (-1) 1 0 *
          fromBlocks (Matrix.diagonal ![a.val, b.val]) 0 0 (Matrix.diagonal ![(↑a⁻¹ : ℚ), (↑b⁻¹ : ℚ)]) *
          fromBlocks 0 1 (-1) 0 =
        fromBlocks (Matrix.diagonal ![(↑a⁻¹ : ℚ), (↑b⁻¹ : ℚ)]) 0 0 (Matrix.diagonal ![a.val, b.val])
      simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
        Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add]
    have h1 := hinv_conj (weylJ ℚ) (sympDiag a b)
    rw [hconj] at h1
    apply hsq
    conv_lhs => rhs; rw [← h1]
    rw [← map_mul, mul_inv_cancel, map_one]
  -- (4) `siegelGroup x y z`: `simDiag 2 * siegelGroup x y z * (simDiag 2)⁻¹ = (siegelGroup x y z)²`!
  have hsieg : ∀ x y z : ℚ, χ (siegelGroup x y z) = 1 := by
    intro x y z
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    have hconj : simDiag u2 * siegelGroup x y z * (simDiag u2)⁻¹ =
        siegelGroup x y z * siegelGroup x y z := by
      apply Subtype.ext
      refine Prod.ext (Units.ext ?_) (by simp [simDiag, siegelGroup])
      change fromBlocks ((2 : ℚ) • (1 : Mat2 ℚ)) 0 0 1 * siegelMatrix x y z *
          fromBlocks ((2⁻¹ : ℚ) • (1 : Mat2 ℚ)) 0 0 1 =
        siegelMatrix x y z * siegelMatrix x y z
      rw [siegel_product]
      simp only [siegelMatrix, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, add_zero, zero_add,
        smul_zero]
      congr 1
      · ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals norm_num
      · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have h1 := hinv_conj (simDiag u2) (siegelGroup x y z)
    rw [hconj, map_mul] at h1
    exact hcancel_self _ h1
  -- (5) `leviGSp A` for every `A ∈ GL₂(ℚ)`!
  have hgl : ∀ A : (Mat2 ℚ)ˣ, χ (leviGSp A) = 1 := by
    let Eup (t : ℚ) : (Mat2 ℚ)ˣ :=
      ⟨!![1, t; 0, 1], !![1, -t; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let W : (Mat2 ℚ)ˣ :=
      ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let D2 (a b : ℚˣ) : (Mat2 ℚ)ˣ :=
      ⟨Matrix.diagonal ![a.val, b.val], Matrix.diagonal ![(↑a⁻¹ : ℚ), (↑b⁻¹ : ℚ)],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hlevi_mul : ∀ A B : (Mat2 ℚ)ˣ, leviGSp (A * B) = leviGSp A * leviGSp B := fun A B => by
      apply Subtype.ext
      refine Prod.ext (Units.ext ?_) (by simp [leviGSp])
      change fromBlocks (A.val * B.val) 0 0 (B.inv * A.inv)ᵀ =
        fromBlocks A.val 0 0 A.invᵀ * fromBlocks B.val 0 0 B.invᵀ
      simp [fromBlocks_multiply, Matrix.transpose_mul]
    have hW : χ (leviGSp W) = 1 := by
      apply hsq
      rw [← map_mul, ← hlevi_mul]
      have hW2 : W * W = 1 := Units.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two])
      have h1 : leviGSp (1 : (Mat2 ℚ)ˣ) = 1 := by
        apply Subtype.ext; refine Prod.ext (Units.ext ?_) rfl
        change fromBlocks 1 0 0 (1 : Mat2 ℚ)ᵀ = 1
        simp [fromBlocks_one]
      rw [hW2, h1, map_one]
    have hD2 : ∀ a b : ℚˣ, χ (leviGSp (D2 a b)) = 1 := fun a b => by
      have heq : leviGSp (D2 a b) = sympDiag a b := by
        apply Subtype.ext
        refine Prod.ext (Units.ext ?_) rfl
        change fromBlocks (Matrix.diagonal ![a.val, b.val]) 0 0
            (Matrix.diagonal ![(↑a⁻¹ : ℚ), (↑b⁻¹ : ℚ)])ᵀ =
          fromBlocks (Matrix.diagonal ![a.val, b.val]) 0 0
            (Matrix.diagonal ![(↑a⁻¹ : ℚ), (↑b⁻¹ : ℚ)])
        rw [Matrix.diagonal_transpose]
      rw [heq]
      exact hsym a b
    have hEup : ∀ t : ℚ, χ (leviGSp (Eup t)) = 1 := fun t => by
      let u2 : ℚˣ := Units.mk0 2 (by norm_num)
      have hconj : D2 u2 1 * Eup t * (D2 u2 1)⁻¹ = Eup t * Eup t := Units.ext (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D2, Eup, u2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
      have h1 := hinv_conj (leviGSp (D2 u2 1)) (leviGSp (Eup t))
      have hinvL : (leviGSp (D2 u2 1))⁻¹ = leviGSp (D2 u2 1)⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [← hlevi_mul, mul_inv_cancel]
        apply Subtype.ext; refine Prod.ext (Units.ext ?_) rfl
        change fromBlocks 1 0 0 (1 : Mat2 ℚ)ᵀ = 1; simp [fromBlocks_one]
      rw [hinvL, ← hlevi_mul, ← hlevi_mul, hconj, hlevi_mul, map_mul] at h1
      exact hcancel_self _ h1
    let Elo (t : ℚ) : (Mat2 ℚ)ˣ := W * Eup t * W
    have hElo : ∀ t : ℚ, χ (leviGSp (Elo t)) = 1 := fun t => by
      dsimp only [Elo]
      rw [hlevi_mul, hlevi_mul, map_mul, map_mul, hW, hEup t, one_mul, mul_one]
    intro A
    have hA1 : ∃ A1 : (Mat2 ℚ)ˣ, χ (leviGSp A1) = χ (leviGSp A) ∧ A1.val 0 0 ≠ 0 := by
      by_cases h00 : A.val 0 0 ≠ 0
      · exact ⟨A, rfl, h00⟩
      · push Not at h00
        refine ⟨W * A, by rw [hlevi_mul, map_mul, hW, one_mul], ?_⟩
        intro h10
        have h10' : A.val 1 0 = 0 := by
          simpa [W, Matrix.mul_apply, Fin.sum_univ_two] using h10
        have hinv := congrFun (congrFun A.inv_val 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10'] at hinv
    obtain ⟨A1, hχA1, ha00⟩ := hA1
    rw [← hχA1]
    let a := A1.val 0 0
    let c := A1.val 1 0
    let A2 := Elo (-c / a) * A1
    have hA2_00 : A2.val 0 0 = a := by
      simp [A2, Elo, W, Eup, Matrix.mul_apply, Fin.sum_univ_two, a]
    have hA2_10 : A2.val 1 0 = 0 := by
      simp only [A2, Elo, W, Eup, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, a, c]
      field_simp [ha00]; ring
    have hA2_11_ne : A2.val 1 1 ≠ 0 := by
      intro h11
      have hdet : A2.val.det = 0 := by
        rw [Matrix.det_fin_two, hA2_10, h11]; ring
      have h1 := congrArg Matrix.det A2.val_inv
      rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    let ua : ℚˣ := Units.mk0 a ha00
    let ud : ℚˣ := Units.mk0 (A2.val 1 1) hA2_11_ne
    have hA2_eq : A2 = D2 ua ud * Eup (A2.val 0 1 / a) := Units.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D2, Eup, ua, ud, Matrix.mul_apply, Fin.sum_univ_two, hA2_00, hA2_10]
      exact (mul_div_cancel₀ _ ha00).symm)
    have hχA2 : χ (leviGSp A2) = χ (leviGSp A1) := by
      dsimp only [A2]; rw [hlevi_mul, map_mul, hElo, one_mul]
    rw [← hχA2, hA2_eq, hlevi_mul, map_mul, hD2, hEup, one_mul]
  exact hom_eq_one_on_gsp_rat χ hsim hsieg hJ hgl g

end CenterAndGenerators

/-! ### 3. Projective Group `PGSp₄(𝔸_ℚ)` and Discreteness of `PGSp₄(ℚ)` -/

/-- Center of `Global ℚ`. -/
abbrev globalCenter : Subgroup (Global ℚ) := Subgroup.center (Global ℚ)

/-- Projective adelic group `PGSp₄(𝔸_ℚ) = Global ℚ ⧸ center (Global ℚ)`. -/
abbrev PGlobal : Type := Global ℚ ⧸ globalCenter

/-- Rational projective group `PGSp₄(ℚ)` inside `PGlobal`. -/
def pRational : Subgroup PGlobal :=
  (principal ℚ).map (QuotientGroup.mk' globalCenter)

theorem globalCenter_isClosed : IsClosed (globalCenter : Set (Global ℚ)) := by
  have : T2Space (Global ℚ) := global_t2 ℚ
  have heq : (globalCenter : Set (Global ℚ)) = ⋂ g : Global ℚ, { z | z * g = g * z } := by
    ext z
    rw [Set.mem_iInter]
    exact Subgroup.mem_center_iff.trans (forall_congr' fun g => eq_comm)
  rw [heq]
  exact isClosed_iInter fun g =>
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

theorem pGlobal_t2 : T2Space PGlobal := by
  have : T2Space (Global ℚ) := global_t2 ℚ
  have : IsClosed (globalCenter : Set (Global ℚ)) := globalCenter_isClosed
  have : T1Space PGlobal := QuotientGroup.instT1Space
  infer_instance

theorem pGlobal_locallyCompact : LocallyCompactSpace PGlobal := by
  have : LocallyCompactSpace (Global ℚ) := global_compact ℚ
  exact QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace

theorem pGlobal_secondCountable : SecondCountableTopology PGlobal := by
  have : SecondCountableTopology (Global ℚ) := global_countable ℚ
  infer_instance

/-- Countability of `Rational ℚ = GSp ℚ` and hence of `pRational`. -/
theorem pRational_countable : Countable pRational := by
  have : Countable (Four ℚ) := inferInstanceAs (Countable (Index → Index → ℚ))
  have h1 : Function.Injective (fun g : Rational ℚ => (g.val.1.val, g.val.2.val)) := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))
  have : Countable (Rational ℚ) := h1.countable
  have hsurj : Function.Surjective
      (fun γ : Rational ℚ => (⟨QuotientGroup.mk (Betti.diagonal (archMap ℚ) (finiteMap ℚ) γ),
        ⟨_, ⟨γ, rfl⟩, rfl⟩⟩ : pRational)) := by
    rintro ⟨q, g, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, rfl⟩
  exact hsurj.countable

/-- Standard matrix unit `E_{i, j}` in `Four R`. -/
def matUnit (R : Type) [CommRing R] (i j : Index) : Four R :=
  Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

/-- Adjoint matrix coefficients `(g E_{i,j} g⁻¹)_{k,l}` in `𝔸[ℚ]` for `g : Global ℚ`. -/
def adGlobal (g : Global ℚ) (idx : Index × Index × Index × Index) : 𝔸[ℚ] :=
  let (i, j, k, l) := idx
  ((g.1.val.1.val * matUnit (InfiniteAdeleRing ℚ) i j * g.1.val.1.inv) k l,
   (g.2.val.1.val * matUnit 𝔸ᶠ[ℚ] i j * g.2.val.1.inv) k l)

theorem adGlobal_mul_center (g z : Global ℚ) (hz : z ∈ globalCenter) :
    adGlobal (g * z) = adGlobal g := by
  have hz1 : z.1 ∈ Subgroup.center (Arch ℚ) := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro a
    exact congrArg Prod.fst (hz (a, 1))
  have hz2 : z.2 ∈ Subgroup.center (FinitePart ℚ) := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro b
    exact congrArg Prod.snd (hz (1, b))
  obtain ⟨c₁, hc₁⟩ := center_gsp_eq_scalar (R := InfiniteAdeleRing ℚ) hz1
  obtain ⟨c₂, hc₂⟩ := center_gsp_eq_scalar (R := 𝔸ᶠ[ℚ]) hz2
  have hc₁_inv : z.1.val.1.inv = (↑c₁⁻¹ : InfiniteAdeleRing ℚ) • (1 : Four (InfiniteAdeleRing ℚ)) := by
    have h := z.1.val.1.inv_val
    rw [hc₁, Matrix.mul_smul, Matrix.mul_one] at h
    have h2 := congrArg (fun M => (↑c₁⁻¹ : InfiniteAdeleRing ℚ) • M) h
    simpa [smul_smul] using h2
  have hc₂_inv : z.2.val.1.inv = (↑c₂⁻¹ : 𝔸ᶠ[ℚ]) • (1 : Four 𝔸ᶠ[ℚ]) := by
    have h := z.2.val.1.inv_val
    rw [hc₂, Matrix.mul_smul, Matrix.mul_one] at h
    have h2 := congrArg (fun M => (↑c₂⁻¹ : 𝔸ᶠ[ℚ]) • M) h
    simpa [smul_smul] using h2
  funext ⟨i, j, k, l⟩
  apply Prod.ext
  · change ((g.1.val.1.val * z.1.val.1.val) * matUnit (InfiniteAdeleRing ℚ) i j *
        (z.1.val.1.inv * g.1.val.1.inv)) k l =
      (g.1.val.1.val * matUnit (InfiniteAdeleRing ℚ) i j * g.1.val.1.inv) k l
    rw [hc₁, hc₁_inv]
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  · change ((g.2.val.1.val * z.2.val.1.val) * matUnit 𝔸ᶠ[ℚ] i j *
        (z.2.val.1.inv * g.2.val.1.inv)) k l =
      (g.2.val.1.val * matUnit 𝔸ᶠ[ℚ] i j * g.2.val.1.inv) k l
    rw [hc₂, hc₂_inv]
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- Adjoint map descended to `PGlobal = Global ℚ ⧸ globalCenter`. -/
def adPGlobal : PGlobal → (Index × Index × Index × Index → 𝔸[ℚ]) :=
  Quotient.lift adGlobal (by
    intro a b h
    have h' : a⁻¹ * b ∈ globalCenter := (QuotientGroup.leftRel_apply).mp h
    have hmul : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
    rw [← hmul, adGlobal_mul_center a (a⁻¹ * b) h'])

theorem adPGlobal_continuous : Continuous adPGlobal := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  apply continuous_pi
  rintro ⟨i, j, k, l⟩
  have h1 : Continuous (fun g : Global ℚ =>
      (g.1.val.1.val * matUnit (InfiniteAdeleRing ℚ) i j * g.1.val.1.inv) k l) := by
    have hv : Continuous (fun g : Global ℚ => g.1.val.1.val) :=
      Units.continuous_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    have hi : Continuous (fun g : Global ℚ => g.1.val.1.inv) :=
      (Units.continuous_val.comp continuous_inv).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    exact ((hv.matrix_mul continuous_const).matrix_mul hi).matrix_elem k l
  have h2 : Continuous (fun g : Global ℚ =>
      (g.2.val.1.val * matUnit 𝔸ᶠ[ℚ] i j * g.2.val.1.inv) k l) := by
    have hv : Continuous (fun g : Global ℚ => g.2.val.1.val) :=
      Units.continuous_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hi : Continuous (fun g : Global ℚ => g.2.val.1.inv) :=
      (Units.continuous_val.comp continuous_inv).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    exact ((hv.matrix_mul continuous_const).matrix_mul hi).matrix_elem k l
  exact h1.prodMk h2

/-- If `adGlobal g = adGlobal 1`, then `g ∈ globalCenter`! -/
theorem mem_globalCenter_of_adGlobal_eq_one {g : Global ℚ} (h : adGlobal g = adGlobal 1) :
    g ∈ globalCenter := by
  have hcomm : ∀ {R : Type} [CommRing R] (M : (Four R)ˣ),
      (∀ i j k l, (M.val * matUnit R i j * M.inv) k l = (matUnit R i j) k l) →
      ∀ N : Four R, N * M.val = M.val * N := by
    intro R _ M hM N
    have hunit : ∀ i j, M.val * matUnit R i j = matUnit R i j * M.val := fun i j => by
      have h1 : M.val * matUnit R i j * M.inv = matUnit R i j := by
        ext k l; exact hM i j k l
      have h2 := congrArg (fun X => X * M.val) h1
      rwa [Matrix.mul_assoc, Matrix.mul_assoc, M.inv_val, Matrix.mul_one] at h2
    have hdecomp : N = ∑ i : Index, ∑ j : Index, N i j • matUnit R i j := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs.symm]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
      · intro i _ hir
        apply Finset.sum_eq_zero; intro j _; simp [hir.symm]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hunit]
  rw [Subgroup.mem_center_iff]
  intro x
  apply Prod.ext
  · apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (mul_comm _ _)
    apply hcomm g.1.val.1
    intro i j k l
    have he := congrArg Prod.fst (congrFun h (i, j, k, l))
    simpa [adGlobal] using he
  · apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (mul_comm _ _)
    apply hcomm g.2.val.1
    intro i j k l
    have he := congrArg Prod.snd (congrFun h (i, j, k, l))
    simpa [adGlobal] using he

/-- **Discreteness of `PGSp₄(ℚ)` in `PGSp₄(𝔸_ℚ)`**: there is an open neighborhood `U` of `1`
in `PGlobal` whose intersection with `pRational` is `{1}`! -/
theorem pRational_discrete :
    ∃ U : Set PGlobal, IsOpen U ∧ (1 : PGlobal) ∈ U ∧ ∀ γ ∈ pRational, γ ∈ U → γ = 1 := by
  let boxOpen : Set 𝔸[ℚ] :=
    { x | |ratInfRingEquiv x.1| < 1 ∧ x.2 ∈ intSubring ℚ }
  have hboxOpen : IsOpen boxOpen := by
    have h1 : IsOpen { x : 𝔸[ℚ] | |ratInfRingEquiv x.1| < 1 } :=
      isOpen_lt (continuous_abs.comp (ratInfRingEquiv_continuous.comp continuous_fst)) continuous_const
    have h2 : IsOpen { x : 𝔸[ℚ] | x.2 ∈ intSubring ℚ } :=
      (intSubring_isOpen ℚ).preimage continuous_snd
    exact h1.inter h2
  let U : Set PGlobal :=
    ⋂ idx : Index × Index × Index × Index,
      (fun q : PGlobal => adPGlobal q idx - adPGlobal 1 idx) ⁻¹' boxOpen
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun idx =>
      hboxOpen.preimage (((continuous_apply idx).comp adPGlobal_continuous).sub continuous_const)
  · simp only [U, Set.mem_iInter, Set.mem_preimage, sub_self]
    intro idx
    refine ⟨?_, zero_mem _⟩
    change |ratInfRingEquiv 0| < 1
    simp
  · intro q hq hqU
    rcases hq with ⟨_, ⟨γ, rfl⟩, rfl⟩
    change QuotientGroup.mk (Betti.diagonal (archMap ℚ) (finiteMap ℚ) γ) = (1 : PGlobal)
    rw [QuotientGroup.eq_one_iff]
    apply mem_globalCenter_of_adGlobal_eq_one
    funext ⟨i, j, k, l⟩
    have hmem : adGlobal (Betti.diagonal (archMap ℚ) (finiteMap ℚ) γ) (i, j, k, l) -
        adGlobal 1 (i, j, k, l) ∈ boxOpen := by
      have := Set.mem_iInter.mp hqU (i, j, k, l)
      exact this
    let r : ℚ := (γ.val.1.val * matUnit ℚ i j * γ.val.1.inv) k l - (matUnit ℚ i j) k l
    have hrat_eq : adGlobal (Betti.diagonal (archMap ℚ) (finiteMap ℚ) γ) (i, j, k, l) -
        adGlobal 1 (i, j, k, l) = ratDiag r := by
      have hmap_unit (R : Type) [CommRing R] (f : ℚ →+* R) :
          (matUnit ℚ i j).map f = matUnit R i j := by
        ext a b
        simp [matUnit, apply_ite f]
      have hmap_mul (R : Type) [CommRing R] (f : ℚ →+* R) :
          ((baseChange f γ).val.1.val * matUnit R i j * (baseChange f γ).val.1.inv) k l -
            (matUnit R i j) k l = f r := by
        have h1 : (baseChange f γ).val.1.val = γ.val.1.val.map f := rfl
        have h2 : (baseChange f γ).val.1.inv = γ.val.1.inv.map f := rfl
        rw [h1, h2, ← hmap_unit R f, ← Matrix.map_mul, ← Matrix.map_mul]
        simp [r, map_sub]
      apply Prod.ext
      · change ((archMap ℚ γ).val.1.val * matUnit (InfiniteAdeleRing ℚ) i j * (archMap ℚ γ).val.1.inv) k l -
            ((1 : Four (InfiniteAdeleRing ℚ)) * matUnit (InfiniteAdeleRing ℚ) i j * 1) k l =
          algebraMap ℚ (InfiniteAdeleRing ℚ) r
        rw [Matrix.one_mul, Matrix.mul_one]
        exact hmap_mul (InfiniteAdeleRing ℚ) (algebraMap ℚ (InfiniteAdeleRing ℚ))
      · change ((finiteMap ℚ γ).val.1.val * matUnit 𝔸ᶠ[ℚ] i j * (finiteMap ℚ γ).val.1.inv) k l -
            ((1 : Four 𝔸ᶠ[ℚ]) * matUnit 𝔸ᶠ[ℚ] i j * 1) k l =
          algebraMap ℚ 𝔸ᶠ[ℚ] r
        rw [Matrix.one_mul, Matrix.mul_one]
        exact hmap_mul 𝔸ᶠ[ℚ] (algebraMap ℚ 𝔸ᶠ[ℚ])
    rw [hrat_eq] at hmem
    have hr0 : r = 0 := rat_discrete_in_box hmem.1 hmem.2
    have hdiff0 : adGlobal (Betti.diagonal (archMap ℚ) (finiteMap ℚ) γ) (i, j, k, l) -
        adGlobal 1 (i, j, k, l) = 0 := by
      rw [hrat_eq, hr0, map_zero]
    exact sub_eq_zero.mp hdiff0

/-- **Unimodularity on `PGSp₄(ℚ)`**: the modular character of `PGlobal` is identically `1`
on every rational element `γ ∈ pRational`! -/
theorem pRational_modularCharacter_eq_one (γ : pRational) :
    letI : T2Space PGlobal := pGlobal_t2
    letI : LocallyCompactSpace PGlobal := pGlobal_locallyCompact
    modularCharacter γ.val = 1 := by
  let _ : T2Space PGlobal := pGlobal_t2
  let _ : LocallyCompactSpace PGlobal := pGlobal_locallyCompact
  rcases γ with ⟨q, _, ⟨g, rfl⟩, rfl⟩
  let χ : GSp ℚ →* ℝ≥0 :=
    modularCharacter.comp
      ((QuotientGroup.mk' globalCenter).comp (Betti.diagonal (archMap ℚ) (finiteMap ℚ)))
  change χ g = 1
  apply hom_eq_one_of_kills_center
  · intro x hx
    have h1 : (x : ℝ) * (x : ℝ) = 1 := by exact_mod_cast hx
    have h2 : (x : ℝ) = 1 := by nlinarith [x.coe_nonneg]
    exact NNReal.coe_injective h2
  · intro c
    have hmem : Betti.diagonal (archMap ℚ) (finiteMap ℚ) (scalarGSp c) ∈ globalCenter := by
      have h1 : archMap ℚ (scalarGSp c) = scalarGSp (Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom c) := by
        apply Subtype.ext
        refine Prod.ext (Units.ext ?_) (Units.ext (map_mul _ _ _))
        ext i j; by_cases hij : i = j <;> simp [archMap, baseChange, scalarGSp, hij, Algebra.smul_def]
      have h2 : finiteMap ℚ (scalarGSp c) = scalarGSp (Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom c) := by
        apply Subtype.ext
        refine Prod.ext (Units.ext ?_) (Units.ext (map_mul _ _ _))
        ext i j; by_cases hij : i = j <;> simp [finiteMap, baseChange, scalarGSp, hij, Algebra.smul_def]
      rw [Subgroup.mem_center_iff]
      intro y
      apply Prod.ext
      · change y.1 * archMap ℚ (scalarGSp c) = archMap ℚ (scalarGSp c) * y.1
        rw [h1]
        exact (Subgroup.mem_center_iff.mp (scalarGSp_mem_center _) y.1)
      · change y.2 * finiteMap ℚ (scalarGSp c) = finiteMap ℚ (scalarGSp c) * y.2
        rw [h2]
        exact (Subgroup.mem_center_iff.mp (scalarGSp_mem_center _) y.2)
    change modularCharacter (QuotientGroup.mk (Betti.diagonal (archMap ℚ) (finiteMap ℚ) (scalarGSp c))) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hmem, map_one]

/-! ### 4. Borel Cross-Section `D ⊆ PGlobal` & Canonical Measure on `Ambient ℚ` -/

/-- Canonical `Global ℚ`-equivariant homeomorphism `Ambient ℚ ≃ₜ PGlobal ⧸ pRational`. -/
def ambientHomeo : Ambient ℚ ≃ₜ (PGlobal ⧸ pRational) := by
  have hrel : ∀ a b : Global ℚ,
      (QuotientGroup.leftRel (rationalCenter ℚ) a b) ↔
      (QuotientGroup.leftRel pRational (QuotientGroup.mk a) (QuotientGroup.mk b)) := by
    intro a b
    rw [QuotientGroup.leftRel_eq, QuotientGroup.leftRel_eq]
    change a⁻¹ * b ∈ principal ℚ ⊔ globalCenter ↔
      QuotientGroup.mk (a⁻¹ * b) ∈ (principal ℚ).map (QuotientGroup.mk' globalCenter)
    constructor
    · intro h
      have hmem : a⁻¹ * b ∈ Subgroup.comap (QuotientGroup.mk' globalCenter) pRational := by
        have hle : principal ℚ ⊔ globalCenter ≤
            Subgroup.comap (QuotientGroup.mk' globalCenter) pRational := by
          refine sup_le ?_ ?_
          · intro x hx; exact ⟨x, hx, rfl⟩
          · intro z hz
            change QuotientGroup.mk z ∈ pRational
            rw [(QuotientGroup.eq_one_iff z).mpr hz]
            exact one_mem _
        exact hle h
      exact hmem
    · rintro ⟨x, hx, heq⟩
      have hdiff : x⁻¹ * (a⁻¹ * b) ∈ globalCenter :=
        QuotientGroup.eq.mp heq
      have hmul : a⁻¹ * b = x * (x⁻¹ * (a⁻¹ * b)) := (mul_inv_cancel_left x _).symm
      rw [hmul]
      exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hdiff)
  let toF : Ambient ℚ → PGlobal ⧸ pRational :=
    Quotient.lift (fun g : Global ℚ => QuotientGroup.mk (QuotientGroup.mk g : PGlobal))
      (fun a b h => Quotient.sound ((hrel a b).mp h))
  let invF : PGlobal ⧸ pRational → Ambient ℚ :=
    Quotient.lift
      (Quotient.lift (fun g : Global ℚ => (QuotientGroup.mk g : Ambient ℚ)) (by
        intro a b h
        apply Quotient.sound
        have h' : a⁻¹ * b ∈ globalCenter := QuotientGroup.leftRel_apply.mp h
        exact QuotientGroup.leftRel_apply.mpr (Subgroup.mem_sup_right h')))
      (by
        intro q₁ q₂ h
        induction q₁ using QuotientGroup.induction_on with
        | _ a =>
          induction q₂ using QuotientGroup.induction_on with
          | _ b =>
            exact Quotient.sound ((hrel a b).mpr h))
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun x => by induction x using QuotientGroup.induction_on; rfl
      right_inv := fun y => by
        induction y using QuotientGroup.induction_on with
        | _ q => induction q using QuotientGroup.induction_on; rfl
      continuous_toFun := by
        apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
      continuous_invFun := by
        apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        exact QuotientGroup.continuous_mk }

theorem ambientHomeo_smul (g : Global ℚ) (x : Ambient ℚ) :
    ambientHomeo (g • x) = (QuotientGroup.mk g : PGlobal) • ambientHomeo x := by
  induction x using QuotientGroup.induction_on with
  | _ a => rfl

/-- Canonical Borel measurable space on `Ambient ℚ`. -/
@[instance_reducible]
def ambientMeasurableSpace : MeasurableSpace (Ambient ℚ) :=
  borel (Ambient ℚ)

theorem ambientBorelSpace :
    @BorelSpace (Ambient ℚ) _ ambientMeasurableSpace :=
  @BorelSpace.mk (Ambient ℚ) _ ambientMeasurableSpace rfl

theorem ambientMeasurableConstSMul :
    @MeasurableConstSMul (Global ℚ) (Ambient ℚ) _ ambientMeasurableSpace := by
  let _ : MeasurableSpace (Ambient ℚ) := ambientMeasurableSpace
  have : BorelSpace (Ambient ℚ) := ambientBorelSpace
  have : ContinuousConstSMul (Global ℚ) (Ambient ℚ) := inferInstance
  exact ⟨fun g => (continuous_const_smul g).measurable⟩

section AmbientHaar

private local instance : T2Space PGlobal := pGlobal_t2
private local instance : LocallyCompactSpace PGlobal := pGlobal_locallyCompact
private local instance : SecondCountableTopology PGlobal := pGlobal_secondCountable
private local instance : MeasurableSpace PGlobal := borel PGlobal
private local instance : BorelSpace PGlobal := ⟨rfl⟩
private local instance : Countable pRational := pRational_countable

/-- Existence of a countable open cover `{W n}` of `PGlobal` whose members are disjoint from all
nontrivial right translates by `pRational`, yielding an exact Borel cross-section `D ⊆ PGlobal`! -/
private theorem exists_borel_crossSection :
    ∃ D : Set PGlobal, MeasurableSet D ∧
      ∀ x : PGlobal, ∃! γ : pRational, x * γ.val ∈ D := by
  obtain ⟨U, hU_open, hU1, hU_disc⟩ := pRational_discrete
  -- Choose open `V` around `1` with `V⁻¹ * V ⊆ U`.
  have hcont : Continuous (fun p : PGlobal × PGlobal => p.1⁻¹ * p.2) :=
    continuous_inv.comp continuous_fst |>.mul continuous_snd
  have hmem : ((1 : PGlobal), (1 : PGlobal)) ∈ (fun p : PGlobal × PGlobal => p.1⁻¹ * p.2) ⁻¹' U := by
    simpa using hU1
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hVsub⟩ :=
    isOpen_prod_iff.mp (hU_open.preimage hcont) 1 1 hmem
  let V := V₁ ∩ V₂
  have hV_open : IsOpen V := hV₁.inter hV₂
  have h1V : (1 : PGlobal) ∈ V := ⟨h1V₁, h1V₂⟩
  -- For every `q : PGlobal`, the open set `q • V` meets each `pRational`-coset in at most 1 point!
  have huniq_ball : ∀ q x : PGlobal, ∀ γ₁ γ₂ : pRational,
      x * γ₁.val ∈ (fun y => q * y) '' V → x * γ₂.val ∈ (fun y => q * y) '' V → γ₁ = γ₂ := by
    rintro q x γ₁ γ₂ ⟨v₁, hv₁, h1⟩ ⟨v₂, hv₂, h2⟩
    have hprod : v₁⁻¹ * v₂ = γ₁.val⁻¹ * γ₂.val := by
      have h1' : q⁻¹ * (x * γ₁.val) = v₁ := by rw [← h1, inv_mul_cancel_left]
      have h2' : q⁻¹ * (x * γ₂.val) = v₂ := by rw [← h2, inv_mul_cancel_left]
      rw [← h1', ← h2']
      group
    have hmemU : γ₁.val⁻¹ * γ₂.val ∈ U := by
      rw [← hprod]
      exact hVsub (Set.mk_mem_prod hv₁.1 hv₂.2)
    have hmemG : γ₁.val⁻¹ * γ₂.val ∈ pRational := mul_mem (inv_mem γ₁.property) γ₂.property
    have heq1 : γ₁.val⁻¹ * γ₂.val = 1 := hU_disc _ hmemG hmemU
    exact Subtype.ext (inv_mul_eq_one.mp heq1)
  -- Lindelöf (from `SecondCountableTopology PGlobal`) extracts a countable subcover `W : ℕ → Set PGlobal`!
  have hcov : (⋃ q : PGlobal, (fun y => q * y) '' V) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    exact ⟨x, 1, h1V, mul_one x⟩
  obtain ⟨s, hs_count, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : PGlobal => (fun y => q * y) '' V)
    (fun q => (isOpenMap_mul_left q) V hV_open)
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.biUnion_empty] at hs_cov
    have h1 : (1 : PGlobal) ∈ (Set.univ : Set PGlobal) := trivial
    rw [← hcov, ← hs_cov] at h1
    exact h1
  obtain ⟨seq, hseq_range⟩ := hs_count.exists_eq_range hs_ne
  let W (n : ℕ) : Set PGlobal := (fun y => seq n * y) '' V
  have hW_open : ∀ n, IsOpen (W n) := fun n => (isOpenMap_mul_left (seq n)) V hV_open
  have hW_cov : (⋃ n : ℕ, W n) = Set.univ := by
    rw [← hcov, ← hs_cov, hseq_range]
    ext x; simp [W]
  -- Define disjoint Borel fundamental slices `D_n` and `D = ⋃ n, D_n`.
  let sat (k : ℕ) : Set PGlobal := ⋃ γ : pRational, (fun x => x * γ.val) '' W k
  have hsat_open : ∀ k, IsOpen (sat k) := fun k =>
    isOpen_iUnion fun γ => (isOpenMap_mul_right γ.val) (W k) (hW_open k)
  let D_n (n : ℕ) : Set PGlobal := W n \ ⋃ k < n, sat k
  let D : Set PGlobal := ⋃ n : ℕ, D_n n
  have hD_meas : MeasurableSet D :=
    MeasurableSet.iUnion fun n =>
      (hW_open n).measurableSet.diff
        (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (hsat_open k).measurableSet)
  refine ⟨D, hD_meas, ?_⟩
  intro x
  have hex : ∃ n, ∃ γ : pRational, x * γ.val ∈ W n := by
    have hx : x ∈ ⋃ n, W n := by rw [hW_cov]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, 1, by simpa using hn⟩
  let n₀ := Nat.find hex
  obtain ⟨γ₀, hγ₀⟩ := Nat.find_spec hex
  have hγ₀_D : x * γ₀.val ∈ D := by
    refine Set.mem_iUnion.mpr ⟨n₀, hγ₀, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro k hk hmem_sat
    obtain ⟨γ₁, y, hyW, hy_eq⟩ := Set.mem_iUnion.mp hmem_sat
    have hmemW : x * (γ₀.val * γ₁.val⁻¹) ∈ W k := by
      have : x * (γ₀.val * γ₁.val⁻¹) = y := by
        rw [← mul_assoc, ← hy_eq, mul_inv_cancel_right]
      rwa [this]
    exact Nat.find_min hex hk ⟨⟨γ₀.val * γ₁.val⁻¹, mul_mem γ₀.property (inv_mem γ₁.property)⟩, hmemW⟩
  refine ⟨γ₀, hγ₀_D, ?_⟩
  intro γ hγD
  obtain ⟨m, hmW, hm_not⟩ := Set.mem_iUnion.mp hγD
  have hmn : m = n₀ := by
    rcases lt_trichotomy m n₀ with hlt | heq | hgt
    · exact absurd ⟨γ, hmW⟩ (Nat.find_min hex hlt)
    · exact heq
    · exfalso
      apply hm_not
      refine Set.mem_iUnion.mpr ⟨n₀, Set.mem_iUnion.mpr ⟨hgt, ?_⟩⟩
      refine Set.mem_iUnion.mpr ⟨⟨γ₀.val⁻¹ * γ.val, mul_mem (inv_mem γ₀.property) γ.property⟩,
        x * γ₀.val, hγ₀, ?_⟩
      group
  subst hmn
  exact huniq_ball (seq n₀) x γ γ₀ hmW hγ₀

/-- The chosen Borel cross-section `D ⊆ PGlobal`. -/
private def crossSection : Set PGlobal := exists_borel_crossSection.choose

private theorem crossSection_measurableSet : MeasurableSet crossSection :=
  exists_borel_crossSection.choose_spec.1

private theorem crossSection_unique (x : PGlobal) :
    ∃! γ : pRational, x * γ.val ∈ crossSection :=
  exists_borel_crossSection.choose_spec.2 x

/-- Canonical left-invariant open-positive Borel measure on `PGlobal ⧸ pRational`. -/
private def pQuotientMeasure : @Measure (PGlobal ⧸ pRational) (borel (PGlobal ⧸ pRational)) := by
  let _ : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
  exact ((Measure.haar : Measure PGlobal).restrict crossSection).map QuotientGroup.mk

/-- Right multiplication by any `γ : pRational` preserves `Measure.haar` on `PGlobal`! -/
private theorem haar_right_mul_pRational (γ : pRational) :
    MeasurePreserving (fun x : PGlobal => x * γ.val)
      (Measure.haar : Measure PGlobal) (Measure.haar : Measure PGlobal) := by
  have hmeas : Measurable (fun x : PGlobal => x * γ.val) :=
    (continuous_id.mul continuous_const).measurable
  refine ⟨hmeas, ?_⟩
  have hmod := map_right_mul_eq_modularCharacterFun_smul (Measure.haar : Measure PGlobal) γ.val
  have h1 : modularCharacterFun γ.val = 1 := pRational_modularCharacter_eq_one γ
  rw [h1, one_smul] at hmod
  exact hmod

private theorem pQuotientMeasure_smulInvariant :
    letI : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
    SMulInvariantMeasure PGlobal (PGlobal ⧸ pRational) pQuotientMeasure := by
  let _ : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
  have : BorelSpace (PGlobal ⧸ pRational) := ⟨rfl⟩
  let μ : Measure PGlobal := Measure.haar
  let D : Set PGlobal := crossSection
  have hD : MeasurableSet D := crossSection_measurableSet
  let π : PGlobal → PGlobal ⧸ pRational := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  constructor
  intro g s hs
  rw [pQuotientMeasure, Measure.map_apply hπ ((continuous_const_smul g).measurable hs),
    Measure.map_apply hπ hs, Measure.restrict_apply (hπ ((continuous_const_smul g).measurable hs)),
    Measure.restrict_apply (hπ hs)]
  -- Step 1: left-shift by `g` using left invariance of `μ = Measure.haar`.
  let E : Set PGlobal := π ⁻¹' s
  have hE : MeasurableSet E := hπ hs
  have hE_right : ∀ γ : pRational, (fun x => x * γ.val) ⁻¹' E = E := fun γ => by
    ext x
    change π (x * γ.val) ∈ s ↔ π x ∈ s
    have hq : π (x * γ.val) = π x := QuotientGroup.mk_mul_of_mem x γ.property
    rw [hq]
  have hpre_smul : π ⁻¹' ((fun y => g • y) ⁻¹' s) = (fun x => g * x) ⁻¹' E := rfl
  rw [hpre_smul]
  have hleft : μ (((fun x => g * x) ⁻¹' E) ∩ D) = μ (E ∩ ((fun x => g⁻¹ * x) ⁻¹' D)) := by
    have hmp := MeasureTheory.measurePreserving_mul_left μ g
    have hset : (fun x => g * x) ⁻¹' (E ∩ ((fun x => g⁻¹ * x) ⁻¹' D)) =
        ((fun x => g * x) ⁻¹' E) ∩ D := by
      ext x; simp [Set.mem_preimage]
    rw [← hset]
    exact hmp.measure_preimage (hE.inter ((continuous_const.mul continuous_id).measurable hD)).nullMeasurableSet
  rw [hleft]
  -- Step 2: partition `E ∩ (g⁻¹ * ·)⁻¹ D` by the countable partition `⋃ γ, (· * γ)⁻¹ D`!
  let piece₁ (γ : pRational) : Set PGlobal := (fun x => x * γ.val) ⁻¹' D
  have hpiece₁_meas : ∀ γ, MeasurableSet (piece₁ γ) := fun γ =>
    (continuous_id.mul continuous_const).measurable hD
  have hpiece₁_disj : Pairwise (Disjoint on piece₁) := by
    intro γ₁ γ₂ hne
    change Disjoint (piece₁ γ₁) (piece₁ γ₂)
    rw [Set.disjoint_left]
    intro x h1 h2
    exact hne ((crossSection_unique x).unique h1 h2)
  have hpiece₁_cover : (⋃ γ : pRational, piece₁ γ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact (crossSection_unique x).exists
  -- Similarly `piece₂ γ = (· * γ⁻¹)⁻¹ ((g⁻¹ * ·)⁻¹ D)` is a countable disjoint partition of `PGlobal`!
  let Dg : Set PGlobal := (fun x => g⁻¹ * x) ⁻¹' D
  have hDg : MeasurableSet Dg := (continuous_const.mul continuous_id).measurable hD
  let piece₂ (γ : pRational) : Set PGlobal := (fun x => x * γ.val⁻¹) ⁻¹' Dg
  have hpiece₂_meas : ∀ γ, MeasurableSet (piece₂ γ) := fun γ =>
    (continuous_id.mul continuous_const).measurable hDg
  have hpiece₂_disj : Pairwise (Disjoint on piece₂) := by
    intro γ₁ γ₂ hne
    change Disjoint (piece₂ γ₁) (piece₂ γ₂)
    rw [Set.disjoint_left]
    intro x h1 h2
    have h1' : (g⁻¹ * x) * γ₁.val⁻¹ ∈ D := by simpa [piece₂, Dg, mul_assoc] using h1
    have h2' : (g⁻¹ * x) * γ₂.val⁻¹ ∈ D := by simpa [piece₂, Dg, mul_assoc] using h2
    have heq := (crossSection_unique (g⁻¹ * x)).unique (y₁ := γ₁⁻¹) (y₂ := γ₂⁻¹) h1' h2'
    exact hne (inv_injective heq)
  have hpiece₂_cover : (⋃ γ : pRational, piece₂ γ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨γ, hγ⟩ := (crossSection_unique (g⁻¹ * x)).exists
    refine ⟨γ⁻¹, ?_⟩
    simpa [piece₂, Dg, mul_assoc] using hγ
  -- Expand both sides as countable sums over `γ : pRational` and match term-by-term via `haar_right_mul_pRational`!
  have hsum1 : μ (E ∩ Dg) = ∑' γ : pRational, μ (E ∩ Dg ∩ piece₁ γ) := by
    have heq : E ∩ Dg = ⋃ γ : pRational, (E ∩ Dg ∩ piece₁ γ) := by
      rw [← Set.inter_iUnion, hpiece₁_cover, Set.inter_univ]
    conv_lhs => rw [heq]
    rw [measure_iUnion]
    · exact fun γ₁ γ₂ hne => (hpiece₁_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    · exact fun γ => (hE.inter hDg).inter (hpiece₁_meas γ)
  have hsum2 : μ (E ∩ D) = ∑' γ : pRational, μ (E ∩ D ∩ piece₂ γ) := by
    have heq : E ∩ D = ⋃ γ : pRational, (E ∩ D ∩ piece₂ γ) := by
      rw [← Set.inter_iUnion, hpiece₂_cover, Set.inter_univ]
    conv_lhs => rw [heq]
    rw [measure_iUnion]
    · exact fun γ₁ γ₂ hne => (hpiece₂_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    · exact fun γ => (hE.inter hD).inter (hpiece₂_meas γ)
  rw [hsum1, hsum2]
  refine tsum_congr fun γ => ?_
  have hterm : (fun x => x * γ.val) ⁻¹' (E ∩ D ∩ piece₂ γ) = E ∩ Dg ∩ piece₁ γ := by
    ext x
    constructor
    · rintro ⟨⟨hxE, hxD⟩, hx2⟩
      refine ⟨⟨?_, ?_⟩, hxD⟩
      · have h := Set.ext_iff.mp (hE_right γ) x; exact h.mp hxE
      · simpa [piece₂, Dg, mul_assoc] using hx2
    · rintro ⟨⟨hxE, hxDg⟩, hx1⟩
      refine ⟨⟨?_, hx1⟩, ?_⟩
      · have h := Set.ext_iff.mp (hE_right γ) x; exact h.mpr hxE
      · simpa [piece₂, Dg, mul_assoc] using hxDg
  rw [← hterm]
  exact (haar_right_mul_pRational γ).measure_preimage
    ((hE.inter hD).inter (hpiece₂_meas γ)).nullMeasurableSet

private theorem pQuotientMeasure_isOpenPosMeasure :
    letI : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
    pQuotientMeasure.IsOpenPosMeasure := by
  let _ : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
  have : BorelSpace (PGlobal ⧸ pRational) := ⟨rfl⟩
  let μ : Measure PGlobal := Measure.haar
  let D : Set PGlobal := crossSection
  have hD : MeasurableSet D := crossSection_measurableSet
  let π : PGlobal → PGlobal ⧸ pRational := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  constructor
  intro U hU_open hU_ne hzero
  rw [pQuotientMeasure, Measure.map_apply hπ hU_open.measurableSet,
    Measure.restrict_apply (hπ hU_open.measurableSet)] at hzero
  let E : Set PGlobal := π ⁻¹' U
  have hE_open : IsOpen E := hU_open.preimage QuotientGroup.continuous_mk
  have hE_ne : E.Nonempty := by
    obtain ⟨y, hy⟩ := hU_ne
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨x, hy⟩
  have hE_pos : μ E ≠ 0 := hE_open.measure_ne_zero μ hE_ne
  apply hE_pos
  have hcover : E = ⋃ γ : pRational, E ∩ ((fun x => x * γ.val) ⁻¹' D) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hx
      obtain ⟨γ, hγ⟩ := (crossSection_unique x).exists
      exact ⟨γ, hx, hγ⟩
    · rintro ⟨_, hx, _⟩; exact hx
  rw [hcover]
  refine measure_iUnion_null fun γ => ?_
  have hE_right : (fun x => x * γ.val) ⁻¹' E = E := by
    ext x
    change QuotientGroup.mk (x * γ.val) ∈ U ↔ QuotientGroup.mk x ∈ U
    rw [QuotientGroup.mk_mul_of_mem x γ.property]
  have hset : E ∩ ((fun x => x * γ.val) ⁻¹' D) = (fun x => x * γ.val) ⁻¹' (E ∩ D) := by
    rw [Set.preimage_inter, hE_right]
  rw [hset, (haar_right_mul_pRational γ).measure_preimage (hE_open.measurableSet.inter hD).nullMeasurableSet]
  exact hzero

/-- **Canonical `Global ℚ`-Invariant Open-Positive Borel Measure on `Ambient ℚ`**! -/
def canonicalAmbientMeasure : @Measure (Ambient ℚ) ambientMeasurableSpace := by
  let _ : MeasurableSpace (Ambient ℚ) := ambientMeasurableSpace
  let _ : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
  exact pQuotientMeasure.map ambientHomeo.symm

/-- **Canonical `SMulInvariantMeasure` Discharge on `Ambient ℚ`**! -/
theorem canonicalAmbientMeasure_smulInvariant :
    letI : MeasurableSpace (Ambient ℚ) := ambientMeasurableSpace
    SMulInvariantMeasure (Global ℚ) (Ambient ℚ) canonicalAmbientMeasure := by
  let _ : MeasurableSpace (Ambient ℚ) := ambientMeasurableSpace
  have : BorelSpace (Ambient ℚ) := ambientBorelSpace
  let _ : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
  have : BorelSpace (PGlobal ⧸ pRational) := ⟨rfl⟩
  have : SMulInvariantMeasure PGlobal (PGlobal ⧸ pRational) pQuotientMeasure :=
    pQuotientMeasure_smulInvariant
  constructor
  intro g s hs
  rw [canonicalAmbientMeasure,
    Measure.map_apply ambientHomeo.symm.continuous.measurable ((continuous_const_smul g).measurable hs),
    Measure.map_apply ambientHomeo.symm.continuous.measurable hs]
  have hpre : ambientHomeo.symm ⁻¹' ((fun x => g • x) ⁻¹' s) =
      (fun y : PGlobal ⧸ pRational => (QuotientGroup.mk g : PGlobal) • y) ⁻¹' (ambientHomeo.symm ⁻¹' s) := by
    ext y
    simp only [Set.mem_preimage]
    have hsmul : g • ambientHomeo.symm y = ambientHomeo.symm ((QuotientGroup.mk g : PGlobal) • y) := by
      apply ambientHomeo.injective
      rw [ambientHomeo_smul, ambientHomeo.apply_symm_apply, ambientHomeo.apply_symm_apply]
    rw [hsmul]
  rw [hpre]
  exact measure_preimage_smul (μ := pQuotientMeasure) (QuotientGroup.mk g : PGlobal)
    (ambientHomeo.symm ⁻¹' s)

/-- **Canonical `IsOpenPosMeasure` Discharge on `Ambient ℚ`**! -/
theorem canonicalAmbientMeasure_isOpenPosMeasure :
    letI : MeasurableSpace (Ambient ℚ) := ambientMeasurableSpace
    canonicalAmbientMeasure.IsOpenPosMeasure := by
  let _ : MeasurableSpace (Ambient ℚ) := ambientMeasurableSpace
  have : BorelSpace (Ambient ℚ) := ambientBorelSpace
  let _ : MeasurableSpace (PGlobal ⧸ pRational) := borel (PGlobal ⧸ pRational)
  have : BorelSpace (PGlobal ⧸ pRational) := ⟨rfl⟩
  have : pQuotientMeasure.IsOpenPosMeasure := pQuotientMeasure_isOpenPosMeasure
  constructor
  intro U hU_open hU_ne
  rw [canonicalAmbientMeasure, Measure.map_apply ambientHomeo.symm.continuous.measurable hU_open.measurableSet]
  have hpre_open : IsOpen (ambientHomeo.symm ⁻¹' U) := hU_open.preimage ambientHomeo.symm.continuous
  have hpre_ne : (ambientHomeo.symm ⁻¹' U).Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne
    exact ⟨ambientHomeo x, by simpa using hx⟩
  exact hpre_open.measure_ne_zero pQuotientMeasure hpre_ne

end AmbientHaar

#print axioms ambientBorelSpace
#print axioms ambientMeasurableConstSMul
#print axioms pRational_discrete
#print axioms pRational_modularCharacter_eq_one
#print axioms canonicalAmbientMeasure_smulInvariant
#print axioms canonicalAmbientMeasure_isOpenPosMeasure

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
