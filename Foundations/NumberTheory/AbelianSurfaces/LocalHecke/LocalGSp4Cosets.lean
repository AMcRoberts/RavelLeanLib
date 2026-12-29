import Foundations.NumberTheory.AbelianSurfaces.LocalHecke.LocalGSp4Hecke

/-! Exact spherical Hecke double-coset decompositions and eigenvalues for
`T₀ = diag(ϖ, ϖ, ϖ, ϖ)`, `T₁ = diag(1, 1, ϖ, ϖ)`, and `T₂ = diag(1, ϖ, ϖ², ϖ)`
on `GSp₄(ℚ_w) / GSp₄(ℤ_w)`.

Pure DVR linear algebra, zero Galois, zero Faltings, zero analytics. -/
namespace Foundations.NumberTheory.AbelianSurfaces.LocalHecke

open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG
open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped NumberField.AdeleRing RestrictedProduct Classical

noncomputable section

variable (w : Prime)

/-! ### 1. Local Standard Hecke Elements & General Coset-Sum Criterion -/

/-- The three standard local Hecke elements at a finite place `w`. -/
def localHecke (j : Fin 3) : GSp (LocalField w) :=
  let ϖ := localPi w
  ![diagonalSimilitude (fun _ => ϖ) (ϖ ^ 2) (fun _ => by simp [pow_two]),
    diagonalSimilitude (Sum.elim (fun _ => 1) (fun _ => ϖ)) ϖ (fun _ => by simp),
    diagonalSimilitude (Sum.elim ![1, ϖ] ![ϖ ^ 2, ϖ]) (ϖ ^ 2)
      (by intro k; fin_cases k <;> simp [pow_two])] j

/-- Given a finite family `rep : I → localB w` forming a complete irredundant set of
`localK w`-coset representatives inside `localK w * t * localK w`, the local Hecke eigenvalue
of `phi w α₁ α₂ β` on `t` equals `∑ i, borelChar w α₁ α₂ β (rep i)`. -/
theorem hecke_sum_of_reps {I : Type} [Fintype I] (α₁ α₂ β : ℂˣ)
    (t : GSp (LocalField w)) [Fintype (Sheets (localK w) t)]
    (rep : I → localB w)
    (hmem : ∀ i, ∃ k₁ k₂ : localK w, (rep i).val = k₁.val * t * k₂.val)
    (hinj : ∀ i₁ i₂, (rep i₁).val⁻¹ * (rep i₂).val ∈ localK w → i₁ = i₂)
    (hsurj : ∀ k : localK w, ∃ i, (rep i).val⁻¹ * (k.val * t) ∈ localK w) :
    (∑ s : Sheets (localK w) t, phi w α₁ α₂ β ((Quotient.out s).val * t)) =
      ∑ i : I, borelChar w α₁ α₂ β (rep i) := by
  choose k₁ k₂ hk using hmem
  let toSheet (i : I) : Sheets (localK w) t := QuotientGroup.mk (k₁ i)
  have hbij : Function.Bijective toSheet := by
    constructor
    · intro i₁ i₂ h
      have hrel : (k₁ i₁)⁻¹ * (k₁ i₂) ∈ overlap (localK w) t :=
        QuotientGroup.eq.mp h
      apply hinj
      have heq : (rep i₁).val⁻¹ * (rep i₂).val =
          (k₂ i₁).val⁻¹ * (t⁻¹ * ((k₁ i₁)⁻¹.val * (k₁ i₂).val) * t) * (k₂ i₂).val := by
        rw [hk i₁, hk i₂]
        simp [mul_assoc]
      rw [heq]
      exact (localK w).mul_mem ((localK w).mul_mem ((localK w).inv_mem (k₂ i₁).property) hrel)
        (k₂ i₂).property
    · intro s
      obtain ⟨i, hi⟩ := hsurj (Quotient.out s)
      refine ⟨i, ?_⟩
      change QuotientGroup.mk (k₁ i) = s
      rw [← Quotient.out_eq' s, QuotientGroup.eq]
      change t⁻¹ * ((k₁ i)⁻¹.val * (Quotient.out s).val) * t ∈ localK w
      have heq : t⁻¹ * ((k₁ i)⁻¹.val * (Quotient.out s).val) * t =
          (k₂ i).val * ((rep i).val⁻¹ * ((Quotient.out s).val * t)) := by
        rw [hk i]
        simp [mul_assoc]
      rw [heq]
      exact (localK w).mul_mem (k₂ i).property hi
  let e : I ≃ Sheets (localK w) t := Equiv.ofBijective toSheet hbij
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrel : (Quotient.out (e i))⁻¹ * (k₁ i) ∈ overlap (localK w) t :=
    QuotientGroup.eq.mp (Quotient.out_eq' (e i))
  let k' : localK w := ⟨t⁻¹ * ((Quotient.out (e i))⁻¹.val * (k₁ i).val) * t, hrel⟩
  have heq : (Quotient.out (e i)).val * t = (rep i).val * ((k₂ i)⁻¹ * k'⁻¹).val := by
    change (Quotient.out (e i)).val * t = (rep i).val * ((k₂ i).val⁻¹ * k'.val⁻¹)
    rw [hk i]
    dsimp only [k']
    simp [mul_assoc]
  rw [heq, phi_eq_of_decomp]

/-! ### 2. Explicit Borel Matrix Builder `borelOf` -/

/-- Build an element `fromBlocks A (A * S) 0 (ν • A⁻ᵀ) ∈ localB w` from an upper-triangular
`A` (`A 1 0 = 0`, diagonal units `d₁, d₂`), a symmetric `2×2` matrix `S`, and multiplier `ν`. -/
def borelOf (d₁ d₂ : (LocalField w)ˣ) (u : LocalField w)
    (s₁ s₂ s₃ : LocalField w) (ν : (LocalField w)ˣ) : localB w := by
  let A : Matrix (Fin 2) (Fin 2) (LocalField w) := !![d₁.val, u; 0, d₂.val]
  let Ainv : Matrix (Fin 2) (Fin 2) (LocalField w) :=
    !![d₁⁻¹.val, -u * d₁⁻¹.val * d₂⁻¹.val; 0, d₂⁻¹.val]
  let S : Matrix (Fin 2) (Fin 2) (LocalField w) := !![s₁, s₂; s₂, s₃]
  let D : Matrix (Fin 2) (Fin 2) (LocalField w) := ν.val • Ainvᵀ
  let Dinv : Matrix (Fin 2) (Fin 2) (LocalField w) := ν⁻¹.val • Aᵀ
  let M : Four (LocalField w) := fromBlocks A (A * S) 0 D
  let Minv : Four (LocalField w) := fromBlocks Ainv (-S * Dinv) 0 Dinv
  have hAA : A * Ainv = 1 := by
    apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show -(d₁.val * (u * d₁.val⁻¹ * d₂.val⁻¹)) + u * d₂.val⁻¹ =
        (-(d₁.val * d₁.val⁻¹) + 1) * (u * d₂.val⁻¹) by ring,
      mul_inv_cancel₀ d₁.ne_zero, neg_add_cancel, zero_mul]
  have hAinvA : Ainv * A = 1 := mul_eq_one_comm.mp hAA
  have hDD : D * Dinv = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ν.mul_inv, one_smul, ← Matrix.transpose_mul,
      hAA, Matrix.transpose_one]
  have hDinvD : Dinv * D = 1 := mul_eq_one_comm.mp hDD
  have hMM : M * Minv = 1 := by
    dsimp only [M, Minv]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAA, hDD, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel, neg_zero]
    exact fromBlocks_one
  have hMinvM : Minv * M = 1 := mul_eq_one_comm.mp hMM
  have hsym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = ν.val • Matrix.J (Fin 2) (LocalField w) := by
    have hAtD : Aᵀ * D = ν.val • 1 := by
      dsimp only [D]
      rw [Matrix.mul_smul, ← Matrix.transpose_mul, hAinvA, Matrix.transpose_one]
    have hDtA : Dᵀ * A = ν.val • 1 := by
      dsimp only [D]
      rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, hAinvA]
    have hDtAS : Dᵀ * (A * S) = ν.val • S := by
      rw [← Matrix.mul_assoc, hDtA, Matrix.smul_mul, Matrix.one_mul]
    have hSt : Sᵀ = S := by apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;> simp [S]
    have hcancel : (A * S)ᵀ * D = Dᵀ * (A * S) := by
      calc
        (A * S)ᵀ * D = Sᵀ * (Aᵀ * D) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S * (ν.val • 1) := by rw [hSt, hAtD]
        _ = ν.val • S := by rw [Matrix.mul_smul, Matrix.mul_one]
        _ = Dᵀ * (A * S) := hDtAS.symm
    dsimp only [M]
    rw [fromBlocks_transpose, Matrix.J, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg,
      Matrix.neg_mul, add_zero, zero_add, Matrix.transpose_zero, hAtD, hDtA, hcancel,
      add_neg_cancel]
    rw [← smul_zero ν.val, ← smul_neg, ← fromBlocks_smul]
    simp [Matrix.J]
  let g : GSp (LocalField w) := ⟨(⟨M, Minv, hMM, hMinvM⟩, ν), hsym⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · change A 1 0 = 0; simp [A]
  · intro i j; change (0 : Matrix (Fin 2) (Fin 2) (LocalField w)) i j = 0; rfl
  · change D 0 1 = 0; simp [D, Ainv]

theorem borelChar_borelOf (α₁ α₂ β : ℂˣ) (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w)
    (ν : (LocalField w)ˣ) :
    borelChar w α₁ α₂ β (borelOf w d₁ d₂ u s₁ s₂ s₃ ν) =
      (α₁ : ℂ) ^ ord w d₁.val * (α₂ : ℂ) ^ ord w d₂.val * (β : ℂ) ^ ord w ν.val := rfl

/-! ### 3. Exact Eigenvalue for `T₀ = diag(ϖ, ϖ, ϖ, ϖ)` -/

theorem localHecke_zero_eigen (α₁ α₂ β : ℂˣ) [Fintype (Sheets (localK w) (localHecke w 0))] :
    (∑ s : Sheets (localK w) (localHecke w 0), phi w α₁ α₂ β ((Quotient.out s).val * localHecke w 0)) =
      (α₁ : ℂ) * α₂ * (β : ℂ) ^ 2 := by
  have hcent : localHecke w 0 ∈ Subgroup.center (GSp (LocalField w)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext; apply Prod.ext
    · apply Units.ext
      change (standard _ g).val * (standard _ (localHecke w 0)).val =
        (standard _ (localHecke w 0)).val * (standard _ g).val
      simp only [localHecke, Matrix.cons_val_zero, diagonalSimilitude_matrix]
      ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    · exact mul_comm _ _
  have : Subsingleton (Sheets (localK w) (localHecke w 0)) := central_singleton (localK w) _ hcent
  let s0 : Sheets (localK w) (localHecke w 0) := QuotientGroup.mk (1 : localK w)
  rw [Fintype.sum_subsingleton _ s0]
  let k : localK w := Quotient.out s0
  have hcomm : k.val * localHecke w 0 = localHecke w 0 * k.val :=
    Subgroup.mem_center_iff.mp hcent k.val
  have hb : localHecke w 0 ∈ localB w := by
    refine ⟨by simp [localHecke, diagonalSimilitude_matrix],
      fun i j => by simp [localHecke, diagonalSimilitude_matrix],
      by simp [localHecke, diagonalSimilitude_matrix]⟩
  change phi w α₁ α₂ β (k.val * localHecke w 0) = _
  rw [hcomm, phi_eq_of_decomp w α₁ α₂ β ⟨localHecke w 0, hb⟩ k]
  unfold borelChar
  have hd0 : ord w ((standard _ (localHecke w 0)).val (.inl 0) (.inl 0)) = 1 := by
    simp [localHecke, diagonalSimilitude_matrix, ord_localPi]
  have hd1 : ord w ((standard _ (localHecke w 0)).val (.inl 1) (.inl 1)) = 1 := by
    simp [localHecke, diagonalSimilitude_matrix, ord_localPi]
  have hm : ord w (multiplier _ (localHecke w 0)).val = 2 := by
    simp only [localHecke, Matrix.cons_val_zero, diagonalSimilitude_multiplier, Units.val_pow_eq_pow_val]
    rw [pow_two, ord_mul w (localPi w).ne_zero (localPi w).ne_zero, ord_localPi]
    norm_num
  rw [hd0, hd1, hm, zpow_one, zpow_one]
  norm_cast

/-! ### 4. Borel Normalization & Exact Right-Action Lemmas -/

/-- Matrix entries of `borelOf`. -/
theorem borelOf_matrix (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w) (ν : (LocalField w)ˣ) :
    let A : Matrix (Fin 2) (Fin 2) (LocalField w) := !![d₁.val, u; 0, d₂.val]
    let Ainv : Matrix (Fin 2) (Fin 2) (LocalField w) :=
      !![d₁⁻¹.val, -u * d₁⁻¹.val * d₂⁻¹.val; 0, d₂⁻¹.val]
    let S : Matrix (Fin 2) (Fin 2) (LocalField w) := !![s₁, s₂; s₂, s₃]
    (standard _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val).val =
      fromBlocks A (A * S) 0 (ν.val • Ainvᵀ) := rfl

theorem borelOf_multiplier (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w) (ν : (LocalField w)ˣ) :
    multiplier _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val = ν := rfl

/-- Every element of `localB w` is of the form `borelOf w d₁ d₂ u s₁ s₂ s₃ ν`. -/
theorem eq_borelOf (b : localB w) :
    ∃ (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w) (ν : (LocalField w)ˣ),
      b = borelOf w d₁ d₂ u s₁ s₂ s₃ ν ∧
      d₁.val = (standard _ b.val).val (.inl 0) (.inl 0) ∧
      d₂.val = (standard _ b.val).val (.inl 1) (.inl 1) ∧
      ν = multiplier _ b.val := by
  let d₁ : (LocalField w)ˣ := Units.mk0 _ (borel_diag_ne_zero w b 0)
  let d₂ : (LocalField w)ˣ := Units.mk0 _ (borel_diag_ne_zero w b 1)
  let u : LocalField w := (standard _ b.val).val (.inl 0) (.inl 1)
  let ν : (LocalField w)ˣ := multiplier _ b.val
  let A : Matrix (Fin 2) (Fin 2) (LocalField w) := !![d₁.val, u; 0, d₂.val]
  let Ainv : Matrix (Fin 2) (Fin 2) (LocalField w) :=
    !![d₁⁻¹.val, -u * d₁⁻¹.val * d₂⁻¹.val; 0, d₂⁻¹.val]
  let B : Matrix (Fin 2) (Fin 2) (LocalField w) := Matrix.of fun i j => (standard _ b.val).val (.inl i) (.inr j)
  let D : Matrix (Fin 2) (Fin 2) (LocalField w) := Matrix.of fun i j => (standard _ b.val).val (.inr i) (.inr j)
  let S : Matrix (Fin 2) (Fin 2) (LocalField w) := Ainv * B
  have hM : (standard _ b.val).val = fromBlocks A B 0 D := by
    apply Matrix.ext; intro i j
    rcases i with p | p <;> rcases j with q | q
    · fin_cases p <;> fin_cases q
      · rfl
      · rfl
      · exact b.property.1
      · rfl
    · rfl
    · exact b.property.2.1 p q
    · rfl
  have hAA : A * Ainv = 1 := by
    apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show -(d₁.val * (u * d₁.val⁻¹ * d₂.val⁻¹)) + u * d₂.val⁻¹ =
        (-(d₁.val * d₁.val⁻¹) + 1) * (u * d₂.val⁻¹) by ring,
      mul_inv_cancel₀ d₁.ne_zero, neg_add_cancel, zero_mul]
  have hAinvA : Ainv * A = 1 := mul_eq_one_comm.mp hAA
  have hsym : (standard _ b.val).valᵀ * Matrix.J (Fin 2) (LocalField w) * (standard _ b.val).val =
      ν.val • Matrix.J (Fin 2) (LocalField w) := b.val.property
  rw [hM, fromBlocks_transpose, Matrix.J, fromBlocks_multiply, fromBlocks_multiply] at hsym
  have hAtD : Aᵀ * D = ν.val • 1 := by
    apply Matrix.ext; intro p q
    have h := congrFun (congrFun hsym (.inl p)) (.inr q)
    simp only [fromBlocks_apply₁₂, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, Matrix.transpose_zero] at h
    exact neg_inj.mp (by simpa [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] using h)
  have hD : D = ν.val • Ainvᵀ := by
    have h1 := congrArg (Ainvᵀ * ·) hAtD
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hAA, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h1
    exact h1
  have hBD : Dᵀ * B = Bᵀ * D := by
    apply Matrix.ext; intro p q
    have h := congrFun (congrFun hsym (.inr p)) (.inr q)
    simp only [fromBlocks_apply₂₂, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, Matrix.transpose_zero,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero] at h
    exact eq_of_add_neg_eq_zero (by simpa using h)
  have hS_sym : S 1 0 = S 0 1 := by
    have h1 : ν.val • S = ν.val • Sᵀ := by
      calc
        ν.val • S = (ν.val • Ainv) * B := by rw [Matrix.smul_mul]
        _ = Dᵀ * B := by rw [hD, Matrix.transpose_smul, Matrix.transpose_transpose]
        _ = Bᵀ * D := hBD
        _ = Bᵀ * (ν.val • Ainvᵀ) := by rw [hD]
        _ = ν.val • (Bᵀ * Ainvᵀ) := by rw [Matrix.mul_smul]
        _ = ν.val • Sᵀ := by rw [Matrix.transpose_mul]
    have h01 := congrFun (congrFun h1 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply] at h01
    exact mul_left_cancel₀ ν.ne_zero h01
  have hS_eq : S = !![S 0 0, S 0 1; S 0 1, S 1 1] := by
    apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;> simp [hS_sym]
  have hAS : A * !![S 0 0, S 0 1; S 0 1, S 1 1] = B := by
    rw [← hS_eq]; dsimp only [S]; rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  refine ⟨d₁, d₂, u, S 0 0, S 0 1, S 1 1, ν, ?_, rfl, rfl, rfl⟩
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply Units.ext
    change (standard _ b.val).val = (standard _ (borelOf w d₁ d₂ u (S 0 0) (S 0 1) (S 1 1) ν).val).val
    rw [hM, borelOf_matrix, hAS, hD]
  · rfl

/-- Integral upper-unipotent shear `fromBlocks 1 !![r₁, r₂; r₂, r₃] 0 1 ∈ localK w`. -/
def upperShear (r₁ r₂ r₃ : LocalField w) (h1 : r₁ ∈ LocalInt w) (h2 : r₂ ∈ LocalInt w)
    (h3 : r₃ ∈ LocalInt w) : localK w :=
  spOfInt w (fromBlocks 1 !![r₁, r₂; r₂, r₃] 0 1)
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [h1, h2, h3, one_mem, zero_mem])
    (by
      ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

/-- Integral Levi shear `fromBlocks !![1, r; 0, 1] 0 0 !![1, 0; -r, 1] ∈ localK w`. -/
def leviShear (r : LocalField w) (hr : r ∈ LocalInt w) : localK w :=
  spOfInt w (fromBlocks !![1, r; 0, 1] 0 0 !![1, 0; -r, 1])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [hr, one_mem, zero_mem, neg_mem])
    (by
      ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

/-- Right multiplication by `upperShear` shifts `(s₁, s₂, s₃)` by `(r₁, r₂, r₃)`. -/
theorem borelOf_mul_upperShear (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w)
    (ν : (LocalField w)ˣ) (r₁ r₂ r₃ : LocalField w)
    (h1 : r₁ ∈ LocalInt w) (h2 : r₂ ∈ LocalInt w) (h3 : r₃ ∈ LocalInt w) :
    (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val * (upperShear w r₁ r₂ r₃ h1 h2 h3).val =
      (borelOf w d₁ d₂ u (s₁ + r₁) (s₂ + r₂) (s₃ + r₃) ν).val := by
  apply Subtype.ext; apply Prod.ext
  · apply Units.ext
    change (standard _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val).val *
        (standard _ (upperShear w r₁ r₂ r₃ h1 h2 h3).val).val =
      (standard _ (borelOf w d₁ d₂ u (s₁ + r₁) (s₂ + r₂) (s₃ + r₃) ν).val).val
    rw [borelOf_matrix, borelOf_matrix, upperShear, spOfInt_val, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    rw [← Matrix.mul_add]
    congr 1
    ext p q; fin_cases p <;> fin_cases q <;> simp [add_comm]
  · change ν * 1 = ν; simp

/-- Right multiplication by `leviShear r` shifts `u ↦ u + d₁ * r` and keeps `borelOf` form. -/
theorem borelOf_mul_leviShear (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w)
    (ν : (LocalField w)ˣ) (r : LocalField w) (hr : r ∈ LocalInt w) :
    ∃ s₁' s₂' s₃' : LocalField w,
      (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val * (leviShear w r hr).val =
        (borelOf w d₁ d₂ (u + d₁.val * r) s₁' s₂' s₃' ν).val := by
  have hB : (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val * (leviShear w r hr).val ∈ localB w := by
    have hL : (leviShear w r hr).val ∈ localB w := by
      refine ⟨?_, fun i j => ?_, ?_⟩
      · rw [leviShear, spOfInt_val]; simp
      · rw [leviShear, spOfInt_val]; rfl
      · rw [leviShear, spOfInt_val]; simp
    exact (localB w).mul_mem (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).property hL
  obtain ⟨d₁', d₂', u', s₁', s₂', s₃', ν', heq, hd₁', hd₂', hν'⟩ := eq_borelOf w ⟨_, hB⟩
  have hd1 : d₁' = d₁ := Units.ext (by
    rw [hd₁']
    change ((standard _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val).val *
      (standard _ (leviShear w r hr).val).val) (.inl 0) (.inl 0) = d₁.val
    rw [borelOf_matrix, leviShear, spOfInt_val, fromBlocks_multiply]
    simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hd2 : d₂' = d₂ := Units.ext (by
    rw [hd₂']
    change ((standard _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val).val *
      (standard _ (leviShear w r hr).val).val) (.inl 1) (.inl 1) = d₂.val
    rw [borelOf_matrix, leviShear, spOfInt_val, fromBlocks_multiply]
    simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hν : ν' = ν := by
    rw [hν']
    change multiplier _ ((borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val * (leviShear w r hr).val) = ν
    rw [map_mul, borelOf_multiplier]; exact mul_one _
  have hu' : u' = u + d₁.val * r := by
    have h01 := congrArg (fun g : localB w => (standard _ g.val).val (.inl 0) (.inl 1)) heq
    change ((standard _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val).val *
      (standard _ (leviShear w r hr).val).val) (.inl 0) (.inl 1) = u' at h01
    rw [borelOf_matrix, leviShear, spOfInt_val, fromBlocks_multiply] at h01
    simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using h01.symm
  subst hd1; subst hd2; subst hν; subst hu'
  exact ⟨s₁', s₂', s₃', congrArg Subtype.val heq⟩

/-- Normalize any integral `b : localB w` to diagonal `(ϖ^{n₁}, ϖ^{n₂})` and multiplier `ϖ^m`
by right-multiplying by a diagonal unit in `localK w`. -/
theorem borel_normalize_diag (b : localB w)
    (hint : ∀ i j, (standard _ b.val).val i j ∈ LocalInt w) :
    let n₁ := ord w ((standard _ b.val).val (.inl 0) (.inl 0))
    let n₂ := ord w ((standard _ b.val).val (.inl 1) (.inl 1))
    let m := ord w (multiplier _ b.val).val
    0 ≤ n₁ ∧ n₁ ≤ m ∧ 0 ≤ n₂ ∧ n₂ ≤ m ∧
    ∃ (k : localK w) (u s₁ s₂ s₃ : LocalField w),
      b.val * k.val = (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ m)).val ∧
      ∀ i j, (standard _ (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ m)).val).val i j ∈
        LocalInt w := by
  obtain ⟨d₁, d₂, u₀, s₁₀, s₂₀, s₃₀, ν, hbeq, hd₁, hd₂, hν⟩ := eq_borelOf w b
  have hint' : ∀ i j, (standard _ (borelOf w d₁ d₂ u₀ s₁₀ s₂₀ s₃₀ ν).val).val i j ∈ LocalInt w := by
    rw [← hbeq]; exact hint
  have hn1_eq : ord w ((standard _ b.val).val (.inl 0) (.inl 0)) = ord w d₁.val := by rw [hd₁]
  have hn2_eq : ord w ((standard _ b.val).val (.inl 1) (.inl 1)) = ord w d₂.val := by rw [hd₂]
  have hm_eq : ord w (multiplier _ b.val).val = ord w ν.val := by rw [hν]
  set n₁ := ord w d₁.val
  set n₂ := ord w d₂.val
  set m := ord w ν.val
  have hn1_ge : 0 ≤ n₁ := (mem_int_iff_ord_nonneg w d₁.ne_zero).mp (hint' (.inl 0) (.inl 0))
  have hn2_ge : 0 ≤ n₂ := (mem_int_iff_ord_nonneg w d₂.ne_zero).mp (hint' (.inl 1) (.inl 1))
  have hD00 : ν.val * d₁⁻¹.val ∈ LocalInt w := by
    have h := hint' (.inr 0) (.inr 0)
    rw [borelOf_matrix] at h
    simpa [Matrix.smul_apply, smul_eq_mul] using h
  have hD11 : ν.val * d₂⁻¹.val ∈ LocalInt w := by
    have h := hint' (.inr 1) (.inr 1)
    rw [borelOf_matrix] at h
    simpa [Matrix.smul_apply, smul_eq_mul] using h
  have hn1_le : n₁ ≤ m := by
    have h := (mem_int_iff_ord_nonneg w (mul_ne_zero ν.ne_zero d₁⁻¹.ne_zero)).mp hD00
    rw [ord_mul w ν.ne_zero d₁⁻¹.ne_zero, Units.val_inv_eq_inv_val, ord_inv w d₁.ne_zero] at h
    omega
  have hn2_le : n₂ ≤ m := by
    have h := (mem_int_iff_ord_nonneg w (mul_ne_zero ν.ne_zero d₂⁻¹.ne_zero)).mp hD11
    rw [ord_mul w ν.ne_zero d₂⁻¹.ne_zero, Units.val_inv_eq_inv_val, ord_inv w d₂.ne_zero] at h
    omega
  -- Diagonal unit `diag(u₁⁻¹, u₂⁻¹, u₀ u₁, u₀ u₂)` with multiplier `u₀ = (ν ϖ^{-m})⁻¹`.
  let u₁ : (LocalField w)ˣ := d₁ * (localPi w) ^ (-n₁)
  let u₂ : (LocalField w)ˣ := d₂ * (localPi w) ^ (-n₂)
  let u₀ : (LocalField w)ˣ := (ν * (localPi w) ^ (-m))⁻¹
  have hu1_int : u₁.val ∈ LocalInt w ∧ u₁⁻¹.val ∈ LocalInt w := by
    simpa [u₁] using mul_localPi_zpow_unit w d₁.ne_zero
  have hu2_int : u₂.val ∈ LocalInt w ∧ u₂⁻¹.val ∈ LocalInt w := by
    simpa [u₂] using mul_localPi_zpow_unit w d₂.ne_zero
  have hu0_int : u₀.val ∈ LocalInt w ∧ u₀⁻¹.val ∈ LocalInt w := by
    have h := mul_localPi_zpow_unit w ν.ne_zero
    exact ⟨by simpa [u₀] using h.2, by simpa [u₀] using h.1⟩
  let k_val : GSp (LocalField w) :=
    diagonalSimilitude (Sum.elim ![u₁⁻¹, u₂⁻¹] ![u₀ * u₁, u₀ * u₂]) u₀ (fun i => by
      fin_cases i <;> simp [mul_comm])
  have hk_mem : k_val ∈ localK w := by
    refine ⟨fun i j => ?_, fun i j => ?_, hu0_int.1, hu0_int.2⟩
    · rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [k_val, diagonalSimilitude_matrix, (LocalInt w).zero_mem]
      · simpa [Units.val_inv_eq_inv_val] using hu1_int.2
      · simpa [Units.val_inv_eq_inv_val] using hu2_int.2
      · exact mul_mem hu0_int.1 hu1_int.1
      · exact mul_mem hu0_int.1 hu2_int.1
    · have hinv_mat : (standard _ k_val⁻¹).val =
          Matrix.diagonal (Sum.elim ![u₁.val, u₂.val] ![(u₀⁻¹ * u₁⁻¹).val, (u₀⁻¹ * u₂⁻¹).val]) := by
        have hmul : (standard _ k_val).val *
            Matrix.diagonal (Sum.elim ![u₁.val, u₂.val] ![(u₀⁻¹ * u₁⁻¹).val, (u₀⁻¹ * u₂⁻¹).val]) = 1 := by
          rw [diagonalSimilitude_matrix, Matrix.diagonal_mul_diagonal]
          apply Matrix.ext; intro i j
          rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
            simp [mul_assoc, mul_left_comm]
        have hl : (standard _ k_val⁻¹).val * (standard _ k_val).val = 1 := (standard _ k_val).inv_val
        have := congrArg ((standard _ k_val⁻¹).val * ·) hmul
        simpa [Matrix.mul_assoc, hl] using this.symm
      rw [hinv_mat]
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [hu1_int.1, hu2_int.1, (LocalInt w).zero_mem]
      · simpa [Units.val_mul] using mul_mem hu0_int.2 hu1_int.2
      · simpa [Units.val_mul] using mul_mem hu0_int.2 hu2_int.2
  have hk_B : k_val ∈ localB w := by
    refine ⟨by simp [k_val, diagonalSimilitude_matrix],
      fun i j => by simp [k_val, diagonalSimilitude_matrix],
      by simp [k_val, diagonalSimilitude_matrix]⟩
  let b' : localB w := ⟨b.val * k_val, (localB w).mul_mem b.property hk_B⟩
  obtain ⟨d₁', d₂', u', s₁', s₂', s₃', ν', heq, hd₁', hd₂', hν'⟩ := eq_borelOf w b'
  have hd1' : d₁' = localPi w ^ n₁ := Units.ext (by
    rw [hd₁']
    change ((standard _ b.val).val * (standard _ k_val).val) (.inl 0) (.inl 0) = (localPi w ^ n₁).val
    rw [hbeq, borelOf_matrix, diagonalSimilitude_matrix, Matrix.mul_diagonal]
    simp only [Matrix.of_apply, fromBlocks_apply₁₁, Matrix.cons_val', Matrix.cons_val_zero,
      Sum.elim_inl]
    exact congrArg Units.val (show d₁ * u₁⁻¹ = localPi w ^ n₁ by simp [u₁]))
  have hd2' : d₂' = localPi w ^ n₂ := Units.ext (by
    rw [hd₂']
    change ((standard _ b.val).val * (standard _ k_val).val) (.inl 1) (.inl 1) = (localPi w ^ n₂).val
    rw [hbeq, borelOf_matrix, diagonalSimilitude_matrix, Matrix.mul_diagonal]
    simp only [Matrix.of_apply, fromBlocks_apply₁₁, Matrix.cons_val', Matrix.cons_val_one,
      Sum.elim_inl]
    exact congrArg Units.val (show d₂ * u₂⁻¹ = localPi w ^ n₂ by simp [u₂]))
  have hν_eq : ν' = localPi w ^ m := Units.ext (by
    rw [hν']
    change (multiplier _ (b.val * k_val)).val = (localPi w ^ m).val
    rw [map_mul, hbeq, borelOf_multiplier, diagonalSimilitude_multiplier]
    exact congrArg Units.val (show ν * u₀ = localPi w ^ m by simp [u₀]))
  subst hd1'; subst hd2'; subst hν_eq
  rw [hn1_eq, hn2_eq, hm_eq]
  refine ⟨hn1_ge, hn1_le, hn2_ge, hn2_le, ⟨k_val, hk_mem⟩, u', s₁', s₂', s₃',
    congrArg Subtype.val heq, fun i j => ?_⟩
  rw [← congrArg Subtype.val heq]
  change ((standard _ b.val).val * (standard _ k_val).val) i j ∈ LocalInt w
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (hint i l) (hk_mem.1 l j)

private theorem borelOf_inv_matrix (d₁ d₂ : (LocalField w)ˣ) (u s₁ s₂ s₃ : LocalField w) (ν : (LocalField w)ˣ) :
    let A : Matrix (Fin 2) (Fin 2) (LocalField w) := !![d₁.val, u; 0, d₂.val]
    let S : Matrix (Fin 2) (Fin 2) (LocalField w) := !![s₁, s₂; s₂, s₃]
    let Ainv : Matrix (Fin 2) (Fin 2) (LocalField w) :=
      !![d₁⁻¹.val, -u * d₁⁻¹.val * d₂⁻¹.val; 0, d₂⁻¹.val]
    let Dinv : Matrix (Fin 2) (Fin 2) (LocalField w) := ν⁻¹.val • Aᵀ
    (standard _ (borelOf w d₁ d₂ u s₁ s₂ s₃ ν).val⁻¹).val =
      fromBlocks Ainv (-S * Dinv) 0 Dinv := rfl

/-- Exact injectivity criterion for `borelOf` representatives with the same multiplier `ν`. -/
theorem borelOf_rel_localK_iff (n₁ n₂ n₁' n₂' m : ℤ) (u s₁ s₂ s₃ u' s₁' s₂' s₃' : LocalField w) :
    let b := borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ m)
    let b' := borelOf w (localPi w ^ n₁') (localPi w ^ n₂') u' s₁' s₂' s₃' (localPi w ^ m)
    (b.val⁻¹ * b'.val ∈ localK w) →
      n₁ = n₁' ∧ n₂ = n₂' ∧
      (u' - u) * (localPi w)⁻¹.val ^ n₁ ∈ LocalInt w ∧
      (u = u' → s₁' - s₁ ∈ LocalInt w ∧ s₂' - s₂ ∈ LocalInt w ∧ s₃' - s₃ ∈ LocalInt w) := by
  intro b b' hmem
  let c : localB w := b⁻¹ * b'
  have hc_K : c.val ∈ localK w := hmem
  have hdiag (i : Fin 2) : ord w ((standard _ c.val).val (.inl i) (.inl i)) = 0 := by
    have h1 : (standard _ c.val).val (.inl i) (.inl i) ∈ LocalInt w := hc_K.1 (.inl i) (.inl i)
    have h2 : (standard _ c⁻¹.val).val (.inl i) (.inl i) ∈ LocalInt w := hc_K.2.1 (.inl i) (.inl i)
    have hne := borel_diag_ne_zero w c i
    have hprod : (standard _ c.val).val (.inl i) (.inl i) *
        (standard _ c⁻¹.val).val (.inl i) (.inl i) = 1 := by
      have h := borel_mul_diag w c c⁻¹ i
      rw [mul_inv_cancel] at h
      simpa using h.symm
    have hinv_eq : (standard _ c⁻¹.val).val (.inl i) (.inl i) =
        ((standard _ c.val).val (.inl i) (.inl i))⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have ho1 := (mem_int_iff_ord_nonneg w hne).mp h1
    have ho2 := (mem_int_iff_ord_nonneg w (inv_ne_zero hne)).mp (hinv_eq ▸ h2)
    rw [ord_inv w hne] at ho2
    omega
  have hmul0 : (standard _ c.val).val (.inl 0) (.inl 0) =
      ((localPi w ^ n₁).val)⁻¹ * (localPi w ^ n₁').val := by
    have h := borel_mul_diag w b⁻¹ b' 0
    have hbinv : (standard _ b⁻¹.val).val (.inl 0) (.inl 0) = ((localPi w ^ n₁).val)⁻¹ := by
      have hp := borel_mul_diag w b⁻¹ b 0
      rw [inv_mul_cancel] at hp
      have hp' : (standard _ b⁻¹.val).val (.inl 0) (.inl 0) * (localPi w ^ n₁).val = 1 := by
        simpa [b, borelOf_matrix] using hp.symm
      exact eq_inv_of_mul_eq_one_left hp'
    change (standard _ (b⁻¹ * b').val).val (.inl 0) (.inl 0) = _ at h
    rw [h, hbinv]; rfl
  have hmul1 : (standard _ c.val).val (.inl 1) (.inl 1) =
      ((localPi w ^ n₂).val)⁻¹ * (localPi w ^ n₂').val := by
    have h := borel_mul_diag w b⁻¹ b' 1
    have hbinv : (standard _ b⁻¹.val).val (.inl 1) (.inl 1) = ((localPi w ^ n₂).val)⁻¹ := by
      have hp := borel_mul_diag w b⁻¹ b 1
      rw [inv_mul_cancel] at hp
      have hp' : (standard _ b⁻¹.val).val (.inl 1) (.inl 1) * (localPi w ^ n₂).val = 1 := by
        simpa [b, borelOf_matrix] using hp.symm
      exact eq_inv_of_mul_eq_one_left hp'
    change (standard _ (b⁻¹ * b').val).val (.inl 1) (.inl 1) = _ at h
    rw [h, hbinv]; rfl
  have hn1 : n₁ = n₁' := by
    have h := hdiag 0
    rw [hmul0, ord_mul w (inv_ne_zero (localPi w ^ n₁).ne_zero) (localPi w ^ n₁').ne_zero,
      ord_inv w (localPi w ^ n₁).ne_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      ord_zpow, ord_zpow] at h
    omega
  have hn2 : n₂ = n₂' := by
    have h := hdiag 1
    rw [hmul1, ord_mul w (inv_ne_zero (localPi w ^ n₂).ne_zero) (localPi w ^ n₂').ne_zero,
      ord_inv w (localPi w ^ n₂).ne_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      ord_zpow, ord_zpow] at h
    omega
  subst hn1; subst hn2
  have h01 : (standard _ (b.val⁻¹ * b'.val)).val (.inl 0) (.inl 1) =
      (u' - u) * (localPi w)⁻¹.val ^ n₁ := by
    rw [map_mul, Units.val_mul]
    change ((standard _ b.val⁻¹).val * (standard _ b'.val).val) (.inl 0) (.inl 1) = _
    rw [borelOf_inv_matrix, borelOf_matrix, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_apply₁₁, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (localPi w ^ n₂)⁻¹.val * (localPi w ^ n₂).val = 1 := (localPi w ^ n₂).inv_mul
    have h2 : (localPi w ^ n₁)⁻¹.val = (localPi w)⁻¹.val ^ n₁ := by
      rw [← _root_.inv_zpow, Units.val_zpow_eq_zpow_val]
    rw [mul_assoc (-u * (localPi w ^ n₁)⁻¹.val), h1, mul_one, h2]
    ring
  refine ⟨rfl, rfl, h01 ▸ hmem.1 (.inl 0) (.inl 1), fun hu => ?_⟩
  subst hu
  have hBblk : ∀ p q : Fin 2,
      (standard _ (b.val⁻¹ * b'.val)).val (.inl p) (.inr q) =
        (!![s₁', s₂'; s₂', s₃'] - !![s₁, s₂; s₂, s₃] : Matrix (Fin 2) (Fin 2) (LocalField w)) p q := by
    intro p q
    rw [map_mul, Units.val_mul]
    change ((standard _ b.val⁻¹).val * (standard _ b'.val).val) (.inl p) (.inr q) = _
    rw [borelOf_inv_matrix, borelOf_matrix, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_apply₁₂, Matrix.neg_mul]
    set A : Matrix (Fin 2) (Fin 2) (LocalField w) := !![(localPi w ^ n₁).val, u; 0, (localPi w ^ n₂).val]
    set Ainv : Matrix (Fin 2) (Fin 2) (LocalField w) :=
      !![(localPi w ^ n₁)⁻¹.val, -u * (localPi w ^ n₁)⁻¹.val * (localPi w ^ n₂)⁻¹.val; 0, (localPi w ^ n₂)⁻¹.val]
    have hAinvA : Ainv * A = 1 := by
      apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
        simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two, Units.val_zpow_eq_zpow_val,
          inv_mul_cancel₀ (localPi w).ne_zero, zpow_ne_zero _ (localPi w).ne_zero]
      ring
    have hDD : ((localPi w ^ m)⁻¹.val • Aᵀ) * ((localPi w ^ m).val • Ainvᵀ) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
        ← Matrix.transpose_mul, hAinvA, Matrix.transpose_one]
    rw [← Matrix.mul_assoc Ainv A, hAinvA, Matrix.one_mul, Matrix.mul_assoc (!![s₁, s₂; s₂, s₃]),
      hDD, Matrix.mul_one, ← sub_eq_add_neg]
  exact ⟨by have hi := hmem.1 (.inl 0) (.inr 0); rwa [hBblk 0 0] at hi,
    by have hi := hmem.1 (.inl 0) (.inr 1); rwa [hBblk 0 1] at hi,
    by have hi := hmem.1 (.inl 1) (.inr 1); rwa [hBblk 1 1] at hi⟩

/-! ### 5. Residue Lifting, Weyl Elements, and Exact Eigenvalues for `T₁` and `T₂` -/

theorem not_localPi_inv_mem : (localPi w)⁻¹.val ∉ LocalInt w := by
  intro h
  have ho := (mem_int_iff_ord_nonneg w (localPi w)⁻¹.ne_zero).mp h
  rw [Units.val_inv_eq_inv_val, ord_inv w (localPi w).ne_zero, ord_localPi] at ho
  omega

theorem resMk_sub_eq_zero_iff (x y : LocalInt w) :
    (x.val - y.val) * (localPi w)⁻¹.val ∈ LocalInt w ↔ resMk w x = resMk w y := by
  rw [← sub_eq_zero, ← map_sub, resMk_eq_zero_iff]
  change (x.val - y.val) * (localPi w)⁻¹.val ∈ LocalInt w ↔ Valued.v (x.val - y.val) < 1
  by_cases h0 : x.val - y.val = 0
  · simp [h0, (LocalInt w).zero_mem, zero_lt_one]
  · have hne : (x.val - y.val) * (localPi w)⁻¹.val ≠ 0 := mul_ne_zero h0 (localPi w)⁻¹.ne_zero
    rw [mem_int_iff_ord_nonneg w hne, ord_mul w h0 (localPi w)⁻¹.ne_zero,
      Units.val_inv_eq_inv_val, ord_inv w (localPi w).ne_zero, ord_localPi,
      val_eq_exp_neg_ord w h0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

theorem exists_resLift_mod (x : LocalInt w) :
    ∃ c : ResField w, (x.val - (resLift w c).val) * (localPi w)⁻¹.val ∈ LocalInt w :=
  ⟨resMk w x, (resMk_sub_eq_zero_iff w x (resLift w (resMk w x))).mpr (resMk_resLift w _).symm⟩

theorem exists_resLift2_mod (x : LocalInt w) :
    ∃ c₀ c₁ : ResField w,
      (x.val - ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) *
        (localPi w)⁻¹.val ^ 2 ∈ LocalInt w := by
  obtain ⟨c₀, hc₀⟩ := exists_resLift_mod w x
  obtain ⟨c₁, hc₁⟩ := exists_resLift_mod w ⟨_, hc₀⟩
  refine ⟨c₀, c₁, ?_⟩
  have heq : (x.val - ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) *
      (localPi w)⁻¹.val ^ 2 =
      ((x.val - (resLift w c₀).val) * (localPi w)⁻¹.val - (resLift w c₁).val) *
        (localPi w)⁻¹.val := by
    calc
      (x.val - ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) *
          (localPi w)⁻¹.val ^ 2
          = ((x.val - (resLift w c₀).val) * (localPi w)⁻¹.val -
              (resLift w c₁).val * ((localPi w).val * (localPi w)⁻¹.val)) *
              (localPi w)⁻¹.val := by ring
      _ = ((x.val - (resLift w c₀).val) * (localPi w)⁻¹.val - (resLift w c₁).val) *
              (localPi w)⁻¹.val := by
            rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
  rwa [heq]

theorem resLift_unit_inv_mem (z : (ResField w)ˣ) :
    ((resLift w z.val).val)⁻¹ ∈ LocalInt w ∧ (resLift w z.val).val ≠ 0 := by
  have hz_ne : resMk w (resLift w z.val) ≠ 0 := by rw [resMk_resLift]; exact z.ne_zero
  have hlt : ¬ Valued.v (resLift w z.val).val < 1 := by
    rwa [← resMk_eq_zero_iff]
  have hle : Valued.v (resLift w z.val).val ≤ 1 := (mem_adicCompletionIntegers (𝓞 ℚ) ℚ w).mp (resLift w z.val).property
  have hne : (resLift w z.val).val ≠ 0 := by
    intro h0; apply hlt; simp [h0, zero_lt_one]
  have ho_le : ord w (resLift w z.val).val ≤ 0 := by
    have : ¬ (0 < ord w (resLift w z.val).val) := by
      intro hpos
      apply hlt
      rw [val_eq_exp_neg_ord w hne, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    omega
  refine ⟨(mem_int_iff_ord_nonneg w (inv_ne_zero hne)).mpr ?_, hne⟩
  rw [ord_inv w hne]; omega

/-- Swap `e₁ ↔ f₁` in `Sp₄(O_w)`. -/
def weyl1 : localK w :=
  spOfInt w (fromBlocks !![0, 0; 0, 1] !![1, 0; 0, 0] !![-1, 0; 0, 0] !![0, 0; 0, 1])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [(LocalInt w).one_mem, (LocalInt w).zero_mem, neg_mem])
    (by
      apply Matrix.ext; intro i j
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

/-- Swap `e₂ ↔ f₂` in `Sp₄(O_w)`. -/
def weyl2 : localK w :=
  spOfInt w (fromBlocks !![1, 0; 0, 0] !![0, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [(LocalInt w).one_mem, (LocalInt w).zero_mem, neg_mem])
    (by
      apply Matrix.ext; intro i j
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

/-- Swap `(e₁, f₁) ↔ (e₂, f₂)` in `Sp₄(O_w)`. -/
def weyl12 : localK w :=
  spOfInt w (fromBlocks !![0, 1; 1, 0] 0 0 !![0, 1; 1, 0])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [(LocalInt w).one_mem, (LocalInt w).zero_mem])
    (by
      apply Matrix.ext; intro i j
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

/-- Standard Weyl involution `J` in `Sp₄(O_w)`. -/
def weylJ : localK w :=
  spOfInt w (Matrix.J (Fin 2) (LocalField w))
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, (LocalInt w).one_mem, (LocalInt w).zero_mem, neg_mem])
    (by
      apply Matrix.ext; intro i j
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

/-- Integral lower Levi shear `fromBlocks !![1, 0; r, 1] 0 0 !![1, -r; 0, 1] ∈ localK w`. -/
def lowerLeviShear (r : LocalField w) (hr : r ∈ LocalInt w) : localK w :=
  spOfInt w (fromBlocks !![1, 0; r, 1] 0 0 !![1, -r; 0, 1])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [hr, (LocalInt w).one_mem, (LocalInt w).zero_mem, neg_mem])
    (by
      apply Matrix.ext; intro i j
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

private theorem spOfInt_multiplier (M : Four (LocalField w)) (hM : ∀ i j, M i j ∈ LocalInt w)
    (hsym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = Matrix.J (Fin 2) (LocalField w)) :
    multiplier _ (spOfInt w M hM hsym).val = 1 := rfl

private theorem gsp_eq_of_matrix {x y : GSp (LocalField w)}
    (hM : (standard _ x).val = (standard _ y).val)
    (hν : multiplier _ x = multiplier _ y) : x = y :=
  Subtype.ext (Prod.ext (Units.ext hM) hν)

private theorem weyl1_inv_val : (standard _ ((weyl1 w)⁻¹ : localK w).val).val =
    fromBlocks !![(0 : LocalField w), 0; 0, 1] !![-1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 0, 1] := by
  have h : (standard _ (weyl1 w).val).val *
      fromBlocks !![(0 : LocalField w), 0; 0, 1] !![-1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 0, 1] = 1 := by
    rw [weyl1, spOfInt_val, fromBlocks_multiply]
    apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hl := (standard _ (weyl1 w).val).inv_val
  simpa [Matrix.mul_assoc, hl] using (congrArg ((standard _ ((weyl1 w)⁻¹ : localK w).val).val * ·) h).symm

private theorem weyl2_inv_val : (standard _ ((weyl2 w)⁻¹ : localK w).val).val =
    fromBlocks !![(1 : LocalField w), 0; 0, 0] !![0, 0; 0, -1] !![0, 0; 0, 1] !![1, 0; 0, 0] := by
  have h : (standard _ (weyl2 w).val).val *
      fromBlocks !![(1 : LocalField w), 0; 0, 0] !![0, 0; 0, -1] !![0, 0; 0, 1] !![1, 0; 0, 0] = 1 := by
    rw [weyl2, spOfInt_val, fromBlocks_multiply]
    apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hl := (standard _ (weyl2 w).val).inv_val
  simpa [Matrix.mul_assoc, hl] using (congrArg ((standard _ ((weyl2 w)⁻¹ : localK w).val).val * ·) h).symm

private theorem weyl12_inv_val : (standard _ ((weyl12 w)⁻¹ : localK w).val).val =
    fromBlocks !![(0 : LocalField w), 1; 1, 0] 0 0 !![0, 1; 1, 0] := by
  have h : (standard _ (weyl12 w).val).val *
      fromBlocks !![(0 : LocalField w), 1; 1, 0] 0 0 !![0, 1; 1, 0] = 1 := by
    rw [weyl12, spOfInt_val, fromBlocks_multiply]
    apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hl := (standard _ (weyl12 w).val).inv_val
  simpa [Matrix.mul_assoc, hl] using (congrArg ((standard _ ((weyl12 w)⁻¹ : localK w).val).val * ·) h).symm

private theorem weylJ_inv_val : (standard _ ((weylJ w)⁻¹ : localK w).val).val =
    -Matrix.J (Fin 2) (LocalField w) := by
  have h : (standard _ (weylJ w).val).val * (-Matrix.J (Fin 2) (LocalField w)) = 1 := by
    rw [weylJ, spOfInt_val]
    apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hl := (standard _ (weylJ w).val).inv_val
  simpa [Matrix.mul_assoc, hl] using (congrArg ((standard _ ((weylJ w)⁻¹ : localK w).val).val * ·) h).symm

private abbrev T1Idx (w : Prime) : Type :=
  Unit ⊕ ResField w ⊕ (ResField w × ResField w) ⊕ (ResField w × ResField w × ResField w)

private def t1Rep (w : Prime) : T1Idx w → localB w
  | .inl () => borelOf w 1 1 0 0 0 0 (localPi w)
  | .inr (.inl c) =>
      borelOf w 1 (localPi w) 0 0 0 ((resLift w c).val * (localPi w)⁻¹.val) (localPi w)
  | .inr (.inr (.inl (a, b))) =>
      borelOf w (localPi w) 1 (resLift w a).val ((resLift w b).val * (localPi w)⁻¹.val) 0 0 (localPi w)
  | .inr (.inr (.inr (c₁, c₂, c₃))) =>
      borelOf w (localPi w) (localPi w) 0 ((resLift w c₁).val * (localPi w)⁻¹.val)
        ((resLift w c₂).val * (localPi w)⁻¹.val) ((resLift w c₃).val * (localPi w)⁻¹.val) (localPi w)

private lemma J_eq_fromBlocks :
    Matrix.J (Fin 2) (LocalField w) =
      fromBlocks (0 : Matrix (Fin 2) (Fin 2) (LocalField w)) (-1) 1 0 := by
  apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [Matrix.J]

private lemma localHecke_one_matrix :
    (standard _ (localHecke w 1)).val =
      fromBlocks (1 : Matrix (Fin 2) (Fin 2) (LocalField w)) 0 0
        !![(localPi w).val, 0; 0, (localPi w).val] := by
  apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [localHecke, diagonalSimilitude_matrix]

private lemma localHecke_two_matrix :
    (standard _ (localHecke w 2)).val =
      fromBlocks !![(1 : LocalField w), 0; 0, (localPi w).val] 0 0
        !![(localPi w).val ^ 2, 0; 0, (localPi w).val] := by
  apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [localHecke, diagonalSimilitude_matrix, pow_two]

private lemma weylJ_val :
    (standard _ (weylJ w).val).val =
      fromBlocks (0 : Matrix (Fin 2) (Fin 2) (LocalField w)) (-1) 1 0 := by
  rw [weylJ, spOfInt_val, J_eq_fromBlocks]

private lemma weylJ_inv_fromBlocks :
    (standard _ ((weylJ w)⁻¹ : localK w).val).val =
      fromBlocks (0 : Matrix (Fin 2) (Fin 2) (LocalField w)) 1 (-1) 0 := by
  rw [weylJ_inv_val, J_eq_fromBlocks]
  apply Matrix.ext; intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;> simp

private theorem t1_mem (i : T1Idx w) : ∃ k₁ k₂ : localK w, (t1Rep w i).val = k₁.val * localHecke w 1 * k₂.val := by
  rcases i with ⟨⟩ | c | ⟨a, b⟩ | ⟨c₁, c₂, c₃⟩
  · refine ⟨1, 1, gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t1Rep]; simp only [Subgroup.coe_one, one_mul, mul_one]
      rw [borelOf_matrix, localHecke_one_matrix]
      congr 1 <;> (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> simp)
    · dsimp only [t1Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier]
  · refine ⟨upperShear w 0 0 (resLift w c).val (LocalInt w).zero_mem (LocalInt w).zero_mem
        (resLift w c).property * weyl2 w, (weyl2 w)⁻¹, gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t1Rep]
      rw [borelOf_matrix, map_mul, map_mul, Units.val_mul, Units.val_mul, Subgroup.coe_mul,
        map_mul, Units.val_mul, weyl2_inv_val, upperShear, spOfInt_val, weyl2, spOfInt_val,
        localHecke_one_matrix]
      simp only [fromBlocks_multiply]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val])
      rw [mul_comm _ (localPi w).val⁻¹, ← mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero, one_mul]
    · dsimp only [t1Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, upperShear,
        spOfInt_multiplier, weyl2]
  · refine ⟨leviShear w (resLift w a).val (resLift w a).property *
        upperShear w (resLift w b).val 0 0 (resLift w b).property
          (LocalInt w).zero_mem (LocalInt w).zero_mem * weyl1 w, (weyl1 w)⁻¹,
        gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t1Rep]
      rw [borelOf_matrix, map_mul, map_mul, Units.val_mul, Units.val_mul, Subgroup.coe_mul,
        Subgroup.coe_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
        weyl1_inv_val, leviShear, spOfInt_val, upperShear, spOfInt_val, weyl1, spOfInt_val,
        localHecke_one_matrix]
      simp only [fromBlocks_multiply]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val]) <;>
        (try rw [mul_comm _ (localPi w).val⁻¹, ← mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero, one_mul])
    · dsimp only [t1Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, leviShear,
        upperShear, spOfInt_multiplier, weyl1]
  · refine ⟨upperShear w (resLift w c₁).val (resLift w c₂).val (resLift w c₃).val
        (resLift w c₁).property (resLift w c₂).property (resLift w c₃).property * weylJ w,
        (weylJ w)⁻¹, gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t1Rep]
      rw [borelOf_matrix, map_mul, map_mul, Units.val_mul, Units.val_mul, Subgroup.coe_mul,
        map_mul, Units.val_mul, weylJ_inv_fromBlocks, upperShear, spOfInt_val, weylJ_val,
        localHecke_one_matrix]
      simp only [fromBlocks_multiply]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val]) <;>
        (try rw [mul_comm _ (localPi w).val⁻¹, ← mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero, one_mul])
    · dsimp only [t1Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, upperShear,
        spOfInt_multiplier, weylJ]

private theorem t1_inj (i₁ i₂ : T1Idx w) (hmem : (t1Rep w i₁).val⁻¹ * (t1Rep w i₂).val ∈ localK w) :
    i₁ = i₂ := by
  rcases i₁ with ⟨⟩ | c | ⟨a, b⟩ | ⟨c₁, c₂, c₃⟩ <;>
    rcases i₂ with ⟨⟩ | c' | ⟨a', b'⟩ | ⟨c₁', c₂', c₃'⟩ <;>
    dsimp only [t1Rep] at hmem
  · rfl
  · have h := borelOf_rel_localK_iff w 0 0 0 1 1 0 0 0 0 0 0 0 ((resLift w c').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 0 1 0 1 0 0 0 0 (resLift w a').val
      ((resLift w b').val * (localPi w)⁻¹.val) 0 0 (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 0 1 1 1 0 0 0 0 0
      ((resLift w c₁').val * (localPi w)⁻¹.val) ((resLift w c₂').val * (localPi w)⁻¹.val)
      ((resLift w c₃').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 1 0 0 1 0 0 0 ((resLift w c).val * (localPi w)⁻¹.val) 0 0 0 0 (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := (borelOf_rel_localK_iff w 0 1 0 1 1 0 0 0 ((resLift w c).val * (localPi w)⁻¹.val)
      0 0 0 ((resLift w c').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using hmem)).2.2.2 rfl
    have hs : ((resLift w c').val - (resLift w c).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [sub_mul] using h.2.2
    have hcc := (resMk_sub_eq_zero_iff w (resLift w c') (resLift w c)).mp hs
    rw [resMk_resLift, resMk_resLift] at hcc
    exact congrArg (Sum.inr ∘ Sum.inl) hcc.symm
  · have h := borelOf_rel_localK_iff w 0 1 1 0 1 0 0 0 ((resLift w c).val * (localPi w)⁻¹.val)
      (resLift w a').val ((resLift w b').val * (localPi w)⁻¹.val) 0 0 (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 1 1 1 1 0 0 0 ((resLift w c).val * (localPi w)⁻¹.val)
      0 ((resLift w c₁').val * (localPi w)⁻¹.val) ((resLift w c₂').val * (localPi w)⁻¹.val)
      ((resLift w c₃').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 0 0 1 (resLift w a).val ((resLift w b).val * (localPi w)⁻¹.val)
      0 0 0 0 0 0 (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 0 1 1 (resLift w a).val ((resLift w b).val * (localPi w)⁻¹.val)
      0 0 0 0 0 ((resLift w c').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 1 0 1 (resLift w a).val ((resLift w b).val * (localPi w)⁻¹.val)
      0 0 (resLift w a').val ((resLift w b').val * (localPi w)⁻¹.val) 0 0  (by simpa only [zpow_zero, zpow_one] using hmem)
    have haa : a = a' := by
      have h1 : ((resLift w a').val - (resLift w a).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa using h.2.2.1
      have hmk := (resMk_sub_eq_zero_iff w (resLift w a') (resLift w a)).mp h1
      rw [resMk_resLift, resMk_resLift] at hmk
      exact hmk.symm
    subst haa
    have hb := (h.2.2.2 rfl).1
    have hbs : ((resLift w b').val - (resLift w b).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [sub_mul] using hb
    have hbb := (resMk_sub_eq_zero_iff w (resLift w b') (resLift w b)).mp hbs
    rw [resMk_resLift, resMk_resLift] at hbb
    exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inl (a, x)))) hbb.symm
  · have h := borelOf_rel_localK_iff w 1 0 1 1 1 (resLift w a).val ((resLift w b).val * (localPi w)⁻¹.val)
      0 0 0 ((resLift w c₁').val * (localPi w)⁻¹.val) ((resLift w c₂').val * (localPi w)⁻¹.val)
      ((resLift w c₃').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 0 0 1 0 ((resLift w c₁).val * (localPi w)⁻¹.val)
      ((resLift w c₂).val * (localPi w)⁻¹.val) ((resLift w c₃).val * (localPi w)⁻¹.val) 0 0 0 0 (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 0 1 1 0 ((resLift w c₁).val * (localPi w)⁻¹.val)
      ((resLift w c₂).val * (localPi w)⁻¹.val) ((resLift w c₃).val * (localPi w)⁻¹.val) 0 0 0
      ((resLift w c').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 1 0 1 0 ((resLift w c₁).val * (localPi w)⁻¹.val)
      ((resLift w c₂).val * (localPi w)⁻¹.val) ((resLift w c₃).val * (localPi w)⁻¹.val) (resLift w a').val
      ((resLift w b').val * (localPi w)⁻¹.val) 0 0 (by simpa only [zpow_zero, zpow_one] using (by simpa only [zpow_zero, zpow_one] using hmem)); omega
  · have h := (borelOf_rel_localK_iff w 1 1 1 1 1 0 ((resLift w c₁).val * (localPi w)⁻¹.val)
      ((resLift w c₂).val * (localPi w)⁻¹.val) ((resLift w c₃).val * (localPi w)⁻¹.val) 0
      ((resLift w c₁').val * (localPi w)⁻¹.val) ((resLift w c₂').val * (localPi w)⁻¹.val)
      ((resLift w c₃').val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one] using hmem)).2.2.2 rfl
    have h1 : c₁ = c₁' := by
      have hs : ((resLift w c₁').val - (resLift w c₁).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [sub_mul] using h.1
      have hmk := (resMk_sub_eq_zero_iff w (resLift w c₁') (resLift w c₁)).mp hs
      rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
    have h2 : c₂ = c₂' := by
      have hs : ((resLift w c₂').val - (resLift w c₂).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [sub_mul] using h.2.1
      have hmk := (resMk_sub_eq_zero_iff w (resLift w c₂') (resLift w c₂)).mp hs
      rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
    have h3 : c₃ = c₃' := by
      have hs : ((resLift w c₃').val - (resLift w c₃).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [sub_mul] using h.2.2
      have hmk := (resMk_sub_eq_zero_iff w (resLift w c₃') (resLift w c₃)).mp hs
      rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
    subst h1; subst h2; subst h3; rfl

private theorem t1_surj_norm (n₁ n₂ : ℤ) (hn1_0 : 0 ≤ n₁) (hn1_le : n₁ ≤ 1)
    (hn2_0 : 0 ≤ n₂) (hn2_le : n₂ ≤ 1) (u s₁ s₂ s₃ : LocalField w)
    (h_int : ∀ i j,
      (standard _ (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w)).val).val i j ∈
        LocalInt w) :
    ∃ (i : T1Idx w) (k_adj : localK w),
      (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w)).val * k_adj.val =
        (t1Rep w i).val := by
  interval_cases n₁ <;> interval_cases n₂
  · -- `(0, 0)`
    have hu : u ∈ LocalInt w := by simpa [borelOf_matrix] using h_int (.inl 0) (.inl 1)
    obtain ⟨s₁', s₂', s₃', hl⟩ := borelOf_mul_leviShear w 1 1 u s₁ s₂ s₃ (localPi w) (-u) (neg_mem hu)
    have hb'_eq : (borelOf w (localPi w ^ (0 : ℤ)) (localPi w ^ (0 : ℤ)) u s₁ s₂ s₃ (localPi w)).val *
        (leviShear w (-u) (neg_mem hu)).val = (borelOf w 1 1 0 s₁' s₂' s₃' (localPi w)).val := by
      simpa [add_neg_cancel] using hl
    have h_b' : ∀ i j, (standard _ (borelOf w 1 1 0 s₁' s₂' s₃' (localPi w)).val).val i j ∈ LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w (-u) _).property.1 l j)
    have hs1'_int : s₁' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 0)
    have hs2'_int : s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 0)
    have hs3'_int : s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 1)
    refine ⟨.inl (), leviShear w (-u) (neg_mem hu) *
      upperShear w (-s₁') (-s₂') (-s₃') (neg_mem hs1'_int) (neg_mem hs2'_int) (neg_mem hs3'_int), ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t1Rep]
  · -- `(0, 1)`
    have hu : u ∈ LocalInt w := by simpa [borelOf_matrix] using h_int (.inl 0) (.inl 1)
    obtain ⟨s₁', s₂', s₃', hl⟩ :=
      borelOf_mul_leviShear w 1 (localPi w) u s₁ s₂ s₃ (localPi w) (-u) (neg_mem hu)
    have hb'_eq : (borelOf w (localPi w ^ (0 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w)).val *
        (leviShear w (-u) (neg_mem hu)).val = (borelOf w 1 (localPi w) 0 s₁' s₂' s₃' (localPi w)).val := by
      simpa [add_neg_cancel] using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w 1 (localPi w) 0 s₁' s₂' s₃' (localPi w)).val).val i j ∈ LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w (-u) _).property.1 l j)
    have hs1'_int : s₁' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 0)
    have hs2'_int : s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 1)
    have hws3'_int : (localPi w).val * s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 1)
    obtain ⟨c, hc⟩ := exists_resLift_mod w ⟨(localPi w).val * s₃', hws3'_int⟩
    have hs3_diff : (resLift w c).val * (localPi w)⁻¹.val - s₃' ∈ LocalInt w := by
      have h1 := neg_mem hc
      have heq : -(((localPi w).val * s₃' - (resLift w c).val) * (localPi w)⁻¹.val) =
          (resLift w c).val * (localPi w)⁻¹.val - s₃' := by
        calc
          _ = (resLift w c).val * (localPi w)⁻¹.val - s₃' * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rwa [← heq]
    refine ⟨.inr (.inl c), leviShear w (-u) (neg_mem hu) *
      upperShear w (-s₁') (-s₂') ((resLift w c).val * (localPi w)⁻¹.val - s₃')
        (neg_mem hs1'_int) (neg_mem hs2'_int) hs3_diff, ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t1Rep]
  · -- `(1, 0)`
    have hu : u ∈ LocalInt w := by simpa [borelOf_matrix] using h_int (.inl 0) (.inl 1)
    obtain ⟨a, ha⟩ := exists_resLift_mod w ⟨u, hu⟩
    have hr : ((resLift w a).val - u) * (localPi w)⁻¹.val ∈ LocalInt w := by
      rw [show ((resLift w a).val - u) * (localPi w)⁻¹.val = -((u - (resLift w a).val) * (localPi w)⁻¹.val) by ring]
      exact neg_mem ha
    obtain ⟨s₁', s₂', s₃', hl⟩ :=
      borelOf_mul_leviShear w (localPi w) 1 u s₁ s₂ s₃ (localPi w)
        (((resLift w a).val - u) * (localPi w)⁻¹.val) hr
    have hu' : u + (localPi w).val * (((resLift w a).val - u) * (localPi w)⁻¹.val) = (resLift w a).val := by
      calc
        _ = u + ((resLift w a).val - u) * ((localPi w).val * (localPi w)⁻¹.val) := by ring
        _ = (resLift w a).val := by
          rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]; ring
    rw [hu'] at hl
    have hb'_eq : (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (0 : ℤ)) u s₁ s₂ s₃ (localPi w)).val *
        (leviShear w _ hr).val =
        (borelOf w (localPi w) 1 (resLift w a).val s₁' s₂' s₃' (localPi w)).val := by
      simpa using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w (localPi w) 1 (resLift w a).val s₁' s₂' s₃' (localPi w)).val).val i j ∈
          LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w _ hr).property.1 l j)
    have hs2'_int : s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 0)
    have hs3'_int : s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 1)
    have hB00 : (localPi w).val * s₁' + (resLift w a).val * s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 0)
    have hws1'_int : (localPi w).val * s₁' ∈ LocalInt w := by
      have : (localPi w).val * s₁' =
          ((localPi w).val * s₁' + (resLift w a).val * s₂') - (resLift w a).val * s₂' := by ring
      rw [this]; exact sub_mem hB00 (mul_mem (resLift w a).property hs2'_int)
    obtain ⟨b_res, hb_res⟩ := exists_resLift_mod w ⟨(localPi w).val * s₁', hws1'_int⟩
    have hs1_diff : (resLift w b_res).val * (localPi w)⁻¹.val - s₁' ∈ LocalInt w := by
      have h1 := neg_mem hb_res
      have heq : -(((localPi w).val * s₁' - (resLift w b_res).val) * (localPi w)⁻¹.val) =
          (resLift w b_res).val * (localPi w)⁻¹.val - s₁' := by
        calc
          _ = (resLift w b_res).val * (localPi w)⁻¹.val - s₁' * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rwa [← heq]
    refine ⟨.inr (.inr (.inl (a, b_res))), leviShear w _ hr *
      upperShear w ((resLift w b_res).val * (localPi w)⁻¹.val - s₁') (-s₂') (-s₃')
        hs1_diff (neg_mem hs2'_int) (neg_mem hs3'_int), ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t1Rep]
  · -- `(1, 1)`
    have hD10 : (localPi w).val * (-(u * (localPi w)⁻¹.val * (localPi w)⁻¹.val)) ∈ LocalInt w := by
      have h : ((localPi w).val • !![(localPi w)⁻¹.val, -u * (localPi w)⁻¹.val * (localPi w)⁻¹.val;
          0, (localPi w)⁻¹.val]ᵀ : Matrix (Fin 2) (Fin 2) (LocalField w)) 1 0 ∈ LocalInt w := by
        simpa [borelOf_matrix] using h_int (.inr 1) (.inr 0)
      simpa [Matrix.smul_apply, smul_eq_mul] using h
    have huw : -u * (localPi w)⁻¹.val ∈ LocalInt w := by
      have heq : (localPi w).val * (-(u * (localPi w)⁻¹.val * (localPi w)⁻¹.val)) =
          -u * (localPi w)⁻¹.val := by
        rw [Units.val_inv_eq_inv_val]
        calc
          _ = -(u * ((localPi w).val * (localPi w).val⁻¹)) * (localPi w).val⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rwa [← heq]
    obtain ⟨s₁', s₂', s₃', hl⟩ := borelOf_mul_leviShear w (localPi w) (localPi w) u s₁ s₂ s₃
      (localPi w) (-u * (localPi w)⁻¹.val) huw
    have hu' : u + (localPi w).val * (-u * (localPi w)⁻¹.val) = 0 := by
      calc
        _ = u - u * ((localPi w).val * (localPi w)⁻¹.val) := by ring
        _ = 0 := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one, sub_self]
    rw [hu'] at hl
    have hb'_eq : (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w)).val *
        (leviShear w (-u * (localPi w)⁻¹.val) huw).val =
        (borelOf w (localPi w) (localPi w) 0 s₁' s₂' s₃' (localPi w)).val := by
      simpa using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w (localPi w) (localPi w) 0 s₁' s₂' s₃' (localPi w)).val).val i j ∈
          LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w _ huw).property.1 l j)
    have hws1' : (localPi w).val * s₁' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 0)
    have hws2' : (localPi w).val * s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 1)
    have hws3' : (localPi w).val * s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 1)
    obtain ⟨c₁, hc₁⟩ := exists_resLift_mod w ⟨(localPi w).val * s₁', hws1'⟩
    obtain ⟨c₂, hc₂⟩ := exists_resLift_mod w ⟨(localPi w).val * s₂', hws2'⟩
    obtain ⟨c₃, hc₃⟩ := exists_resLift_mod w ⟨(localPi w).val * s₃', hws3'⟩
    have mk_diff {s c} (hc : ((localPi w).val * s - (resLift w c).val) * (localPi w)⁻¹.val ∈ LocalInt w) :
        (resLift w c).val * (localPi w)⁻¹.val - s ∈ LocalInt w := by
      have h1 := neg_mem hc
      have heq : -(((localPi w).val * s - (resLift w c).val) * (localPi w)⁻¹.val) =
          (resLift w c).val * (localPi w)⁻¹.val - s := by
        calc
          _ = (resLift w c).val * (localPi w)⁻¹.val - s * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rwa [← heq]
    refine ⟨.inr (.inr (.inr (c₁, c₂, c₃))), leviShear w (-u * (localPi w)⁻¹.val) huw *
      upperShear w ((resLift w c₁).val * (localPi w)⁻¹.val - s₁')
        ((resLift w c₂).val * (localPi w)⁻¹.val - s₂')
        ((resLift w c₃).val * (localPi w)⁻¹.val - s₃') (mk_diff hc₁) (mk_diff hc₂) (mk_diff hc₃), ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t1Rep]

private theorem t1_surj (k : localK w) : ∃ i : T1Idx w, (t1Rep w i).val⁻¹ * (k.val * localHecke w 1) ∈ localK w := by
  let t₁ := localHecke w 1
  have hkt_int : ∀ i j, (standard _ (k.val * t₁)).val i j ∈ LocalInt w := by
    intro i j
    rw [map_mul, Units.val_mul, Matrix.mul_apply]
    refine sum_mem fun l _ => mul_mem (k.property.1 i l) ?_
    rcases l with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [t₁, localHecke, diagonalSimilitude_matrix, (LocalInt w).one_mem,
        (LocalInt w).zero_mem, localPi_mem_int]
  obtain ⟨b₀, k₀, hbk₀⟩ := iwasawa w (k.val * t₁)
  have hb₀_int : ∀ i j, (standard _ b₀.val).val i j ∈ LocalInt w := by
    intro i j
    have heq : b₀.val = (k.val * t₁) * k₀⁻¹.val := by rw [hbk₀]; simp [mul_assoc]
    rw [heq, map_mul, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (hkt_int i l) (k₀.property.2.1 l j)
  have hm_b₀ : ord w (multiplier _ b₀.val).val = 1 := by
    have heq : multiplier _ b₀.val = multiplier _ k.val * multiplier _ t₁ * multiplier _ k₀⁻¹.val := by
      have := congrArg (multiplier _) (show b₀.val = k.val * t₁ * k₀⁻¹.val by rw [hbk₀]; simp [mul_assoc])
      simpa [map_mul] using this
    have hk_ord : ord w (multiplier _ k.val).val = 0 := by
      have h1 := (mem_int_iff_ord_nonneg w (multiplier _ k.val).ne_zero).mp k.property.2.2.1
      have h2 := (mem_int_iff_ord_nonneg w (inv_ne_zero (multiplier _ k.val).ne_zero)).mp
        (by simpa [map_inv] using k.property.2.2.2)
      rw [ord_inv w (multiplier _ k.val).ne_zero] at h2; omega
    have hk₀_ord : ord w (multiplier _ k₀⁻¹.val).val = 0 := by
      have h1 := (mem_int_iff_ord_nonneg w (multiplier _ k₀⁻¹.val).ne_zero).mp k₀.property.2.2.2
      have h2 := (mem_int_iff_ord_nonneg w (inv_ne_zero (multiplier _ k₀⁻¹.val).ne_zero)).mp
        (by simpa [map_inv] using k₀.property.2.2.1)
      rw [ord_inv w (multiplier _ k₀⁻¹.val).ne_zero] at h2; omega
    have ht₁_ord : ord w (multiplier _ t₁).val = 1 := by
      simp [t₁, localHecke, diagonalSimilitude_multiplier, ord_localPi]
    rw [heq, Units.val_mul, Units.val_mul,
      ord_mul w (mul_ne_zero (multiplier _ k.val).ne_zero (multiplier _ t₁).ne_zero)
        (multiplier _ k₀⁻¹.val).ne_zero,
      ord_mul w (multiplier _ k.val).ne_zero (multiplier _ t₁).ne_zero,
      hk_ord, ht₁_ord, hk₀_ord]
    omega
  obtain ⟨hn1_0, hn1_le, hn2_0, hn2_le, k_norm, u, s₁, s₂, s₃, hbn, h_int⟩ :=
    borel_normalize_diag w b₀ hb₀_int
  rw [hm_b₀] at hn1_le hn2_le
  set n₁ := ord w ((standard _ b₀.val).val (.inl 0) (.inl 0))
  set n₂ := ord w ((standard _ b₀.val).val (.inl 1) (.inl 1))
  set b_norm := borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w)
  have hbn' : b₀.val * k_norm.val = b_norm.val := by simpa [b_norm, hm_b₀] using hbn
  have h_int' : ∀ i j, (standard _ b_norm.val).val i j ∈ LocalInt w := by
    simpa [b_norm, hm_b₀] using h_int
  have hkt_b : k.val * t₁ = b_norm.val * (k_norm⁻¹ * k₀).val := by
    calc
      k.val * t₁ = b₀.val * k₀.val := hbk₀
      _ = b₀.val * (k_norm * (k_norm⁻¹ * k₀)).val := by rw [mul_inv_cancel_left]
      _ = (b₀.val * k_norm.val) * (k_norm⁻¹ * k₀).val := by simp [Subgroup.coe_mul, mul_assoc]
      _ = b_norm.val * (k_norm⁻¹ * k₀).val := by rw [hbn']
  obtain ⟨i, k_adj, hi⟩ := t1_surj_norm w n₁ n₂ hn1_0 hn1_le hn2_0 hn2_le u s₁ s₂ s₃ h_int'
  refine ⟨i, ?_⟩
  have heq : (t1Rep w i).val⁻¹ * (k.val * t₁) = (k_adj⁻¹ * (k_norm⁻¹ * k₀)).val := by
    rw [hkt_b, ← hi, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rfl
  rw [heq]
  exact (k_adj⁻¹ * (k_norm⁻¹ * k₀)).property

/-- Exact eigenvalue of `T₁ = diag(1, 1, ϖ, ϖ)`:
`β + q α₂ β + q² α₁ β + q³ α₁ α₂ β` across its `1 + q + q² + q³` right cosets. -/
theorem localHecke_one_eigen (α₁ α₂ β : ℂˣ) [Fintype (Sheets (localK w) (localHecke w 1))] :
    (∑ s : Sheets (localK w) (localHecke w 1), phi w α₁ α₂ β ((Quotient.out s).val * localHecke w 1)) =
      (β : ℂ) + (qNorm w : ℂ) * α₂ * β + (qNorm w : ℂ) ^ 2 * α₁ * β +
        (qNorm w : ℂ) ^ 3 * α₁ * α₂ * β := by
  rw [hecke_sum_of_reps w α₁ α₂ β (localHecke w 1) (t1Rep w) (t1_mem w) (t1_inj w) (t1_surj w)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  have hc₀ : borelChar w α₁ α₂ β (t1Rep w (.inl ())) = (β : ℂ) := by
    simp [t1Rep, borelChar_borelOf, ord_one, ord_localPi]
  have hc₁ : ∀ c, borelChar w α₁ α₂ β (t1Rep w (.inr (.inl c))) = (α₂ : ℂ) * β := by
    intro c; simp [t1Rep, borelChar_borelOf, ord_one, ord_localPi]
  have hc₂ : ∀ a b, borelChar w α₁ α₂ β (t1Rep w (.inr (.inr (.inl (a, b))))) = (α₁ : ℂ) * β := by
    intro a b; simp [t1Rep, borelChar_borelOf, ord_one, ord_localPi]
  have hc₃ : ∀ c₁ c₂ c₃,
      borelChar w α₁ α₂ β (t1Rep w (.inr (.inr (.inr (c₁, c₂, c₃))))) = (α₁ : ℂ) * α₂ * β := by
    intro c₁ c₂ c₃; simp [t1Rep, borelChar_borelOf, ord_localPi]
  simp_rw [hc₀, hc₁, hc₂, hc₃, Finset.sum_const, Finset.card_univ, card_resField, nsmul_eq_mul]
  ring

private theorem minor_div_pi_of_t2 (k₁ k₂ : localK w) :
    let M := (standard _ (k₁.val * localHecke w 2 * k₂.val)).val
    (∃ i j, M i j * (localPi w)⁻¹.val ∉ LocalInt w) ∧
    (∀ i₁ i₂ j₁ j₂, (M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) * (localPi w)⁻¹.val ∈ LocalInt w) := by
  intro M
  constructor
  · by_contra hall
    push Not at hall
    have ht2 : (standard _ (localHecke w 2)).val (.inl 0) (.inl 0) * (localPi w)⁻¹.val ∈ LocalInt w := by
      have heq : localHecke w 2 = k₁⁻¹.val * (k₁.val * localHecke w 2 * k₂.val) * k₂⁻¹.val := by
        simp [mul_assoc]
      have hmul : (standard _ (localHecke w 2)).val (.inl 0) (.inl 0) * (localPi w)⁻¹.val =
          ∑ r : Index, ∑ s : Index,
            ((standard _ k₁⁻¹.val).val (.inl 0) r) * (M r s * (localPi w)⁻¹.val) *
              ((standard _ k₂⁻¹.val).val s (.inl 0)) := by
        rw [heq, map_mul, map_mul, Units.val_mul, Units.val_mul]
        change ((standard _ k₁⁻¹.val).val * M * (standard _ k₂⁻¹.val).val) (.inl 0) (.inl 0) *
            (localPi w)⁻¹.val = _
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        ring
      rw [hmul]
      exact sum_mem fun r _ => sum_mem fun s _ =>
        mul_mem (mul_mem (k₁.property.2.1 (.inl 0) r) (hall r s)) (k₂.property.2.1 s (.inl 0))
    have h1 : (1 : LocalField w) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [localHecke, diagonalSimilitude_matrix] using ht2
    rw [one_mul] at h1
    exact not_localPi_inv_mem w h1
  · intro i₁ i₂ j₁ j₂
    let u₁ : Index → LocalField w := fun i => (standard _ k₁.val).val i (.inl 0)
    let u₂ : Index → LocalField w := fun j => (standard _ k₂.val).val (.inl 0) j
    have hM_approx : ∀ i j, ∃ d ∈ LocalInt w, M i j = u₁ i * u₂ j + (localPi w).val * d := by
      intro i j
      let d : LocalField w :=
        (standard _ k₁.val).val i (.inl 1) * (standard _ k₂.val).val (.inl 1) j +
        (standard _ k₁.val).val i (.inr 0) * (localPi w).val * (standard _ k₂.val).val (.inr 0) j +
        (standard _ k₁.val).val i (.inr 1) * (standard _ k₂.val).val (.inr 1) j
      have hd : d ∈ LocalInt w :=
        add_mem (add_mem (mul_mem (k₁.property.1 i (.inl 1)) (k₂.property.1 (.inl 1) j))
          (mul_mem (mul_mem (k₁.property.1 i (.inr 0)) (localPi_mem_int w)) (k₂.property.1 (.inr 0) j)))
          (mul_mem (k₁.property.1 i (.inr 1)) (k₂.property.1 (.inr 1) j))
      refine ⟨d, hd, ?_⟩
      dsimp only [M, u₁, u₂, d]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [localHecke, diagonalSimilitude_matrix, pow_two]
      ring
    obtain ⟨d₁₁, hd₁₁, h11⟩ := hM_approx i₁ j₁
    obtain ⟨d₁₂, hd₁₂, h12⟩ := hM_approx i₁ j₂
    obtain ⟨d₂₁, hd₂₁, h21⟩ := hM_approx i₂ j₁
    obtain ⟨d₂₂, hd₂₂, h22⟩ := hM_approx i₂ j₂
    have heq : (M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) * (localPi w)⁻¹.val =
        d₁₁ * u₁ i₂ * u₂ j₂ + u₁ i₁ * u₂ j₁ * d₂₂ + (localPi w).val * (d₁₁ * d₂₂) -
        (d₁₂ * u₁ i₂ * u₂ j₁ + u₁ i₁ * u₂ j₂ * d₂₁ + (localPi w).val * (d₁₂ * d₂₁)) := by
      rw [h11, h12, h21, h22]
      calc
        ((u₁ i₁ * u₂ j₁ + (localPi w).val * d₁₁) * (u₁ i₂ * u₂ j₂ + (localPi w).val * d₂₂) -
          (u₁ i₁ * u₂ j₂ + (localPi w).val * d₁₂) * (u₁ i₂ * u₂ j₁ + (localPi w).val * d₂₁)) *
            (localPi w)⁻¹.val
            = ((localPi w).val * (localPi w)⁻¹.val) *
                (d₁₁ * u₁ i₂ * u₂ j₂ + u₁ i₁ * u₂ j₁ * d₂₂ + (localPi w).val * (d₁₁ * d₂₂) -
                  (d₁₂ * u₁ i₂ * u₂ j₁ + u₁ i₁ * u₂ j₂ * d₂₁ + (localPi w).val * (d₁₂ * d₂₁))) := by ring
        _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, one_mul]
    rw [heq]
    have hu1 : ∀ i, u₁ i ∈ LocalInt w := fun i => k₁.property.1 i (.inl 0)
    have hu2 : ∀ j, u₂ j ∈ LocalInt w := fun j => k₂.property.1 (.inl 0) j
    exact sub_mem
      (add_mem (add_mem (mul_mem (mul_mem hd₁₁ (hu1 i₂)) (hu2 j₂))
        (mul_mem (mul_mem (hu1 i₁) (hu2 j₁)) hd₂₂))
        (mul_mem (localPi_mem_int w) (mul_mem hd₁₁ hd₂₂)))
      (add_mem (add_mem (mul_mem (mul_mem hd₁₂ (hu1 i₂)) (hu2 j₁))
        (mul_mem (mul_mem (hu1 i₁) (hu2 j₂)) hd₂₁))
        (mul_mem (localPi_mem_int w) (mul_mem hd₁₂ hd₂₁)))

private abbrev T2Idx (w : Prime) : Type :=
  Unit ⊕
  ResField w ⊕
  (ResField w × ResField w × ResField w) ⊕
  (ResField w × ResField w × ResField w × ResField w) ⊕
  ((ResField w)ˣ ⊕ ((ResField w)ˣ × ResField w))

private def t2Rep (w : Prime) : T2Idx w → localB w
  | .inl () => borelOf w 1 (localPi w) 0 0 0 0 (localPi w ^ 2)
  | .inr (.inl a) => borelOf w (localPi w) 1 (resLift w a).val 0 0 0 (localPi w ^ 2)
  | .inr (.inr (.inl (b, c₀, c₁))) =>
      borelOf w (localPi w) (localPi w ^ 2) 0 0
        ((resLift w b).val * (localPi w)⁻¹.val)
        (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2)
        (localPi w ^ 2)
  | .inr (.inr (.inr (.inl (a, b, c₀, c₁)))) =>
      borelOf w (localPi w ^ 2) (localPi w) ((resLift w a).val * (localPi w).val)
        (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2)
        ((resLift w b).val * (localPi w)⁻¹.val) 0 (localPi w ^ 2)
  | .inr (.inr (.inr (.inr (.inl z)))) =>
      borelOf w (localPi w) (localPi w) 0 0 0 ((resLift w z.val).val * (localPi w)⁻¹.val) (localPi w ^ 2)
  | .inr (.inr (.inr (.inr (.inr (x, y))))) =>
      borelOf w (localPi w) (localPi w) 0
        ((resLift w x.val).val * (localPi w)⁻¹.val)
        ((resLift w y).val * (localPi w)⁻¹.val)
        ((resLift w (y ^ 2 * x.val⁻¹)).val * (localPi w)⁻¹.val)
        (localPi w ^ 2)

private def k11A_L (u : LocalField w) (hu_int : u ∈ LocalInt w)
    (huinv_int : u⁻¹ ∈ LocalInt w) (hu_ne : u ≠ 0) : localK w :=
  spOfInt w
    (fromBlocks !![1, 0; 0, u] 0 !![0, 0; 0, (localPi w).val] !![1, 0; 0, u⁻¹])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [(LocalInt w).one_mem, (LocalInt w).zero_mem, localPi_mem_int, hu_int, huinv_int])
    (by
      rw [J_eq_fromBlocks, fromBlocks_transpose]
      simp only [fromBlocks_multiply]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]) <;>
        (first | exact mul_inv_cancel₀ hu_ne | exact inv_mul_cancel₀ hu_ne | ring))

private def k11A_R (u : LocalField w) (huinv_int : u⁻¹ ∈ LocalInt w) : localK w :=
  spOfInt w
    (fromBlocks !![1, 0; 0, u⁻¹ * (localPi w).val] !![0, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0])
    (fun i j => by
      rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
        simp [(LocalInt w).one_mem, (LocalInt w).zero_mem, neg_mem]; exact mul_mem huinv_int (localPi_mem_int w))
    (by
      rw [J_eq_fromBlocks, fromBlocks_transpose]
      simp only [fromBlocks_multiply]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]))

private lemma k11A_L_val (u : LocalField w) (hu_int : u ∈ LocalInt w)
    (huinv_int : u⁻¹ ∈ LocalInt w) (hu_ne : u ≠ 0) :
    (standard _ (k11A_L w u hu_int huinv_int hu_ne).val).val =
      fromBlocks !![1, 0; 0, u] 0 !![0, 0; 0, (localPi w).val] !![1, 0; 0, u⁻¹] := rfl

private lemma k11A_R_val (u : LocalField w) (huinv_int : u⁻¹ ∈ LocalInt w) :
    (standard _ (k11A_R w u huinv_int).val).val =
      fromBlocks !![1, 0; 0, u⁻¹ * (localPi w).val] !![0, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0] := rfl

private theorem t2_mem_11A_gen (u : LocalField w) (hu_int : u ∈ LocalInt w)
    (huinv_int : u⁻¹ ∈ LocalInt w) (hu_ne : u ≠ 0) :
    ∃ k₁ k₂ : localK w,
      (borelOf w (localPi w) (localPi w) 0 0 0 (u * (localPi w)⁻¹.val)
        (localPi w ^ 2)).val = k₁.val * localHecke w 2 * k₂.val := by
  refine ⟨k11A_L w u hu_int huinv_int hu_ne * weyl12 w,
      (weyl12 w)⁻¹ * k11A_R w u huinv_int, gsp_eq_of_matrix w ?_ ?_⟩
  · rw [borelOf_matrix, map_mul, map_mul, Units.val_mul, Units.val_mul, Subgroup.coe_mul,
      Subgroup.coe_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
      k11A_L_val, k11A_R_val, weyl12_inv_val, weyl12, spOfInt_val, localHecke_two_matrix]
    have hD : ((localPi w ^ 2).val • !![(localPi w)⁻¹.val, -0 * (localPi w)⁻¹.val * (localPi w)⁻¹.val;
        0, (localPi w)⁻¹.val]ᵀ) = !![(localPi w).val, 0; 0, (localPi w).val] := by
      apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, pow_two] <;>
        field_simp [(localPi w).ne_zero]
    rw [hD]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg]
    congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, Units.val_inv_eq_inv_val]) <;>
      (field_simp [(localPi w).ne_zero, hu_ne]; try ring)
  · simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, k11A_L, k11A_R,
      spOfInt_multiplier, weyl12, pow_two]

private theorem t2_mem_11A (z : (ResField w)ˣ) :
    ∃ k₁ k₂ : localK w,
      (borelOf w (localPi w) (localPi w) 0 0 0 ((resLift w z.val).val * (localPi w)⁻¹.val)
        (localPi w ^ 2)).val = k₁.val * localHecke w 2 * k₂.val :=
  let ⟨hi, hne⟩ := resLift_unit_inv_mem w z
  t2_mem_11A_gen w (resLift w z.val).val (resLift w z.val).property hi hne

private lemma t2_mem_11B_mat (ϖ u v r q₃ err : LocalField w)
    (hϖ : ϖ ≠ 0) (hu : u ≠ 0) (hr : r = v * u⁻¹) (herr : err = (q₃ - r * v) * ϖ⁻¹) :
    fromBlocks !![ϖ, 0; 0, ϖ]
        (!![ϖ, 0; 0, ϖ] * !![u * ϖ⁻¹, v * ϖ⁻¹; v * ϖ⁻¹, q₃ * ϖ⁻¹]) 0
        (ϖ ^ 2 • !![ϖ⁻¹, -0 * ϖ⁻¹ * ϖ⁻¹; 0, ϖ⁻¹]ᵀ) =
      fromBlocks !![1, 0; r, 1] 0 0 !![1, -r; 0, 1] *
        fromBlocks !![(0 : LocalField w), 1; 1, 0] 0 0 !![0, 1; 1, 0] *
        fromBlocks !![ϖ, 0; 0, ϖ] (!![ϖ, 0; 0, ϖ] * !![0, 0; 0, u * ϖ⁻¹]) 0
          (ϖ ^ 2 • !![ϖ⁻¹, -0 * ϖ⁻¹ * ϖ⁻¹; 0, ϖ⁻¹]ᵀ) *
        fromBlocks !![(0 : LocalField w), 1; 1, 0] 0 0 !![0, 1; 1, 0] *
        fromBlocks !![1, 0; -r, 1] 0 0 !![1, -(-r); 0, 1] *
        fromBlocks 1 !![0, 0; 0, err] 0 1 := by
  have hD : (ϖ ^ 2 • !![ϖ⁻¹, -0 * ϖ⁻¹ * ϖ⁻¹; 0, ϖ⁻¹]ᵀ) = !![ϖ, 0; 0, ϖ] := by
    apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;> simp [pow_two] <;>
      field_simp [hϖ]
  rw [hD]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg]
  congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, hr, herr]) <;>
    (field_simp [hϖ, hu]; try ring)

private theorem t2_mem_11B_gen (u v q₃ : LocalField w) (hu_int : u ∈ LocalInt w)
    (hv_int : v ∈ LocalInt w) (huinv_int : u⁻¹ ∈ LocalInt w)
    (herr_int : (q₃ - v * u⁻¹ * v) * (localPi w)⁻¹.val ∈ LocalInt w) (hu_ne : u ≠ 0) :
    ∃ k₁ k₂ : localK w,
      (borelOf w (localPi w) (localPi w) 0 (u * (localPi w)⁻¹.val)
        (v * (localPi w)⁻¹.val) (q₃ * (localPi w)⁻¹.val) (localPi w ^ 2)).val =
        k₁.val * localHecke w 2 * k₂.val := by
  have hr_int : v * u⁻¹ ∈ LocalInt w := mul_mem hv_int huinv_int
  obtain ⟨k₁A, k₂A, hAeq⟩ := t2_mem_11A_gen w u hu_int huinv_int hu_ne
  refine ⟨lowerLeviShear w (v * u⁻¹) hr_int * weyl12 w * k₁A,
      k₂A * (weyl12 w)⁻¹ * lowerLeviShear w (-(v * u⁻¹)) (neg_mem hr_int) *
        upperShear w 0 0 ((q₃ - v * u⁻¹ * v) * (localPi w)⁻¹.val)
          (LocalInt w).zero_mem (LocalInt w).zero_mem herr_int, ?_⟩
  have hassoc : (lowerLeviShear w (v * u⁻¹) hr_int * weyl12 w * k₁A).val * localHecke w 2 *
        (k₂A * (weyl12 w)⁻¹ * lowerLeviShear w (-(v * u⁻¹)) (neg_mem hr_int) *
          upperShear w 0 0 ((q₃ - v * u⁻¹ * v) * (localPi w)⁻¹.val)
            (LocalInt w).zero_mem (LocalInt w).zero_mem herr_int).val =
      (lowerLeviShear w (v * u⁻¹) hr_int).val * (weyl12 w).val * (k₁A.val * localHecke w 2 * k₂A.val) *
        ((weyl12 w)⁻¹ : localK w).val * (lowerLeviShear w (-(v * u⁻¹)) (neg_mem hr_int)).val *
        (upperShear w 0 0 ((q₃ - v * u⁻¹ * v) * (localPi w)⁻¹.val)
          (LocalInt w).zero_mem (LocalInt w).zero_mem herr_int).val := by
    simp [mul_assoc]
  rw [hassoc, ← hAeq]
  refine gsp_eq_of_matrix w ?_ ?_
  · rw [borelOf_matrix, map_mul, map_mul, map_mul, map_mul, map_mul,
      Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      weyl12_inv_val, borelOf_matrix]
    unfold lowerLeviShear weyl12 upperShear
    simp only [spOfInt_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, ← Matrix.mul_assoc]
    exact t2_mem_11B_mat w (localPi w).val u v (v * u⁻¹) q₃ ((q₃ - v * u⁻¹ * v) * (localPi w).val⁻¹)
      (localPi w).ne_zero hu_ne rfl rfl
  · simp [borelOf_multiplier, lowerLeviShear, spOfInt_multiplier, weyl12, upperShear]

private theorem t2_mem_11B (x : (ResField w)ˣ) (y : ResField w) :
    ∃ k₁ k₂ : localK w,
      (t2Rep w (.inr (.inr (.inr (.inr (.inr (x, y))))))).val =
        k₁.val * localHecke w 2 * k₂.val := by
  let ϖ := (localPi w).val
  obtain ⟨huinv_int, hu_ne⟩ := resLift_unit_inv_mem w x
  let u := (resLift w x.val).val
  let v := (resLift w y).val
  let r := v * u⁻¹
  have hr_int : r ∈ LocalInt w := mul_mem (resLift w y).property huinv_int
  let q₃ := (resLift w (y ^ 2 * x.val⁻¹)).val
  have herr_int : (q₃ - r * v) * ϖ⁻¹ ∈ LocalInt w := by
    let rx : LocalInt w := ⟨r, hr_int⟩
    have hrx : x.val * resMk w rx = y := by
      have hmul : (resLift w x.val) * rx = resLift w y := by
        apply Subtype.ext
        change u * (v * u⁻¹) = v
        rw [mul_comm u _, mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
      have := congrArg (resMk w) hmul
      simpa [map_mul, resMk_resLift] using this
    have hmk_r : resMk w rx = y * x.val⁻¹ := by
      calc
        resMk w rx = x.val⁻¹ * (x.val * resMk w rx) := by
          rw [← mul_assoc, inv_mul_cancel₀ x.ne_zero, one_mul]
        _ = y * x.val⁻¹ := by rw [hrx, mul_comm]
    have hmk_rv : resMk w ⟨q₃, (resLift w (y ^ 2 * x.val⁻¹)).property⟩ =
        resMk w ⟨r * v, mul_mem hr_int (resLift w y).property⟩ := by
      change resMk w (resLift w (y ^ 2 * x.val⁻¹)) = resMk w (rx * resLift w y)
      rw [resMk_resLift, map_mul, hmk_r, resMk_resLift]
      ring
    exact (resMk_sub_eq_zero_iff w ⟨q₃, (resLift w _).property⟩ ⟨r * v, _⟩).mpr hmk_rv
  exact t2_mem_11B_gen w u v q₃ (resLift w x.val).property (resLift w y).property huinv_int herr_int hu_ne

private lemma t2_mem_21_mat (ϖ a b c : LocalField w) (hϖ : ϖ ≠ 0) :
    fromBlocks !![ϖ ^ 2, a * ϖ; 0, ϖ]
        (!![ϖ ^ 2, a * ϖ; 0, ϖ] * !![c * ϖ⁻¹ ^ 2, b * ϖ⁻¹; b * ϖ⁻¹, 0]) 0
        (ϖ ^ 2 • !![(ϖ ^ 2)⁻¹, -(a * ϖ) * (ϖ ^ 2)⁻¹ * ϖ⁻¹; 0, ϖ⁻¹]ᵀ) =
      fromBlocks !![1, a; 0, 1] 0 0 !![1, 0; -a, 1] *
        fromBlocks 1 !![c, b; b, 0] 0 1 *
        fromBlocks !![(0 : LocalField w), 0; 0, 1] !![1, 0; 0, 0] !![-1, 0; 0, 0] !![0, 0; 0, 1] *
        fromBlocks !![(1 : LocalField w), 0; 0, ϖ] 0 0 !![ϖ ^ 2, 0; 0, ϖ] *
        fromBlocks !![(0 : LocalField w), 0; 0, 1] !![-1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 0, 1] := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg]
  congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;>
    (try field_simp [hϖ]; try ring))

private theorem t2_mem (i : T2Idx w) :
    ∃ k₁ k₂ : localK w, (t2Rep w i).val = k₁.val * localHecke w 2 * k₂.val := by
  rcases i with ⟨⟩ | a | ⟨b, c₀, c₁⟩ | ⟨a, b, c₀, c₁⟩ | z | ⟨x, y⟩
  · refine ⟨1, 1, gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t2Rep]; simp only [Subgroup.coe_one, one_mul, mul_one]
      rw [borelOf_matrix, localHecke_two_matrix]
      congr 1 <;> (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> simp [pow_two])
    · dsimp only [t2Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, pow_two]
  · refine ⟨leviShear w (resLift w a).val (resLift w a).property * weyl12 w, (weyl12 w)⁻¹,
        gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t2Rep]
      rw [borelOf_matrix, map_mul, map_mul, Units.val_mul, Units.val_mul, Subgroup.coe_mul,
        map_mul, Units.val_mul, weyl12_inv_val, leviShear, spOfInt_val, weyl12, spOfInt_val,
        localHecke_two_matrix]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
        add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, Units.val_inv_eq_inv_val])
      calc
        _ = ((localPi w).val * (localPi w).val⁻¹) * ((resLift w a).val * (localPi w).val) := by ring
        _ = (resLift w a).val * (localPi w).val := by
          rw [mul_inv_cancel₀ (localPi w).ne_zero, one_mul]
    · dsimp only [t2Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, leviShear,
        spOfInt_multiplier, weyl12]
  · refine ⟨upperShear w 0 (resLift w b).val ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)
          (LocalInt w).zero_mem (resLift w b).property
          (add_mem (resLift w c₀).property (mul_mem (resLift w c₁).property (localPi_mem_int w))) *
        (weyl2 w * weyl12 w), (weyl2 w * weyl12 w)⁻¹, gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t2Rep]
      rw [borelOf_matrix, _root_.mul_inv_rev, map_mul, map_mul, Units.val_mul, Units.val_mul,
        Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, map_mul,
        Units.val_mul, Units.val_mul, Units.val_mul,
        weyl12_inv_val, weyl2_inv_val, upperShear, spOfInt_val, weyl2, spOfInt_val, weyl12, spOfInt_val,
        localHecke_two_matrix]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
        add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg]
      congr 1 <;> (apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, Units.val_inv_eq_inv_val])
      · rw [mul_comm _ ((localPi w).val⁻¹), ← mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero, one_mul]
      · calc
          ((localPi w).val * (localPi w).val) * ((resLift w b).val * (localPi w).val⁻¹)
              = ((localPi w).val * (localPi w).val⁻¹) * ((resLift w b).val * (localPi w).val) := by ring
          _ = (resLift w b).val * (localPi w).val := by
              rw [mul_inv_cancel₀ (localPi w).ne_zero, one_mul]
      · calc
          ((localPi w).val * (localPi w).val) *
              (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * ((localPi w).val⁻¹ * (localPi w).val⁻¹))
              = ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) *
                  (((localPi w).val * (localPi w).val⁻¹) * ((localPi w).val * (localPi w).val⁻¹)) := by ring
          _ = (resLift w c₀).val + (resLift w c₁).val * (localPi w).val := by
              rw [mul_inv_cancel₀ (localPi w).ne_zero, mul_one, mul_one]
      · calc
          ((localPi w).val * (localPi w).val) * ((localPi w).val⁻¹ * (localPi w).val⁻¹)
              = ((localPi w).val * (localPi w).val⁻¹) * ((localPi w).val * (localPi w).val⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
    · dsimp only [t2Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, upperShear,
        spOfInt_multiplier, weyl2, weyl12, pow_two]
  · refine ⟨leviShear w (resLift w a).val (resLift w a).property *
          upperShear w ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) (resLift w b).val 0
            (add_mem (resLift w c₀).property (mul_mem (resLift w c₁).property (localPi_mem_int w)))
            (resLift w b).property (LocalInt w).zero_mem * weyl1 w,
        (weyl1 w)⁻¹, gsp_eq_of_matrix w ?_ ?_⟩
    · dsimp only [t2Rep]
      rw [borelOf_matrix, map_mul, map_mul, Units.val_mul, Units.val_mul,
        Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
        weyl1_inv_val, leviShear, spOfInt_val, upperShear, spOfInt_val, weyl1, spOfInt_val,
        localHecke_two_matrix]
      simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      exact t2_mem_21_mat w (localPi w).val (resLift w a).val (resLift w b).val
        ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) (localPi w).ne_zero
    · dsimp only [t2Rep]; simp [borelOf_multiplier, localHecke, diagonalSimilitude_multiplier, leviShear,
        upperShear, spOfInt_multiplier, weyl1, pow_two]
  · exact t2_mem_11A w z
  · exact t2_mem_11B w x y

private theorem resLift2_eq_of_sub_div_sq {c₀ c₁ c₀' c₁' : ResField w}
    (h : ((resLift w c₀' + (resLift w c₁' : LocalInt w) * ⟨(localPi w).val, localPi_mem_int w⟩ : LocalInt w).val -
        ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) * (localPi w)⁻¹.val ^ 2 ∈ LocalInt w) :
    c₀ = c₀' ∧ c₁ = c₁' := by
  have h1 : ((resLift w c₀').val - (resLift w c₀).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
    have hmul := mul_mem h (localPi_mem_int w)
    have heq : (((resLift w c₀').val + (resLift w c₁').val * (localPi w).val) -
        ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) * (localPi w)⁻¹.val ^ 2 * (localPi w).val =
        ((resLift w c₀').val - (resLift w c₀).val) * (localPi w)⁻¹.val +
          ((resLift w c₁').val - (resLift w c₁).val) := by
      calc
        _ = ((resLift w c₀').val - (resLift w c₀).val) * ((localPi w)⁻¹.val * ((localPi w)⁻¹.val * (localPi w).val)) +
            ((resLift w c₁').val - (resLift w c₁).val) * (((localPi w).val * (localPi w)⁻¹.val) * ((localPi w).val * (localPi w)⁻¹.val)) := by ring
        _ = _ := by rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ (localPi w).ne_zero,
            mul_inv_cancel₀ (localPi w).ne_zero, mul_one, mul_one, mul_one]
    have hmul' : ((resLift w c₀').val + (resLift w c₁').val * (localPi w).val -
        ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) * (localPi w)⁻¹.val ^ 2 * (localPi w).val ∈
        LocalInt w := hmul
    have hsum : ((resLift w c₀').val - (resLift w c₀).val) * (localPi w)⁻¹.val +
        ((resLift w c₁').val - (resLift w c₁).val) ∈ LocalInt w := by
      rwa [← heq]
    have := sub_mem hsum (sub_mem (resLift w c₁').property (resLift w c₁).property)
    simpa [add_sub_cancel_right] using this
  have hc₀ : c₀ = c₀' := by
    have hm := (resMk_sub_eq_zero_iff w (resLift w c₀') (resLift w c₀)).mp h1
    rw [resMk_resLift, resMk_resLift] at hm; exact hm.symm
  subst hc₀
  have h2 : ((resLift w c₁').val - (resLift w c₁).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
    have heq : (((resLift w c₀).val + (resLift w c₁').val * (localPi w).val) -
        ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) * (localPi w)⁻¹.val ^ 2 =
        ((resLift w c₁').val - (resLift w c₁).val) * (localPi w)⁻¹.val := by
      calc
        _ = ((resLift w c₁').val - (resLift w c₁).val) * ((localPi w).val * (localPi w)⁻¹.val) * (localPi w)⁻¹.val := by ring
        _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
    rwa [← heq]
  have hc₁ : c₁ = c₁' := by
    have hm := (resMk_sub_eq_zero_iff w (resLift w c₁') (resLift w c₁)).mp h2
    rw [resMk_resLift, resMk_resLift] at hm; exact hm.symm
  exact ⟨rfl, hc₁⟩

private theorem t2_inj_11B (x x' : (ResField w)ˣ) (y y' : ResField w)
    (hmem : (t2Rep w (.inr (.inr (.inr (.inr (.inr (x, y))))))).val⁻¹ *
      (t2Rep w (.inr (.inr (.inr (.inr (.inr (x', y'))))))).val ∈ localK w) :
    x = x' ∧ y = y' := by
  dsimp only [t2Rep] at hmem
  have hz2 : (localPi w) ^ (2 : ℤ) = (localPi w) ^ 2 := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have h := (borelOf_rel_localK_iff w 1 1 1 1 2 0 ((resLift w x.val).val * (localPi w)⁻¹.val)
      ((resLift w y).val * (localPi w)⁻¹.val) ((resLift w (y ^ 2 * x.val⁻¹)).val * (localPi w)⁻¹.val)
      0 ((resLift w x'.val).val * (localPi w)⁻¹.val) ((resLift w y').val * (localPi w)⁻¹.val)
      ((resLift w (y' ^ 2 * x'.val⁻¹)).val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one, hz2] using hmem)).2.2.2 rfl
  have hx : x = x' := by
    have hs : ((resLift w x'.val).val - (resLift w x.val).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [sub_mul] using h.1
    have hmk := (resMk_sub_eq_zero_iff w (resLift w x'.val) (resLift w x.val)).mp hs
    rw [resMk_resLift, resMk_resLift] at hmk; exact Units.ext hmk.symm
  have hy : y = y' := by
    have hs : ((resLift w y').val - (resLift w y).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [sub_mul] using h.2.1
    have hmk := (resMk_sub_eq_zero_iff w (resLift w y') (resLift w y)).mp hs
    rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
  exact ⟨hx, hy⟩

private theorem t2_inj (i₁ i₂ : T2Idx w) (hmem : (t2Rep w i₁).val⁻¹ * (t2Rep w i₂).val ∈ localK w) :
    i₁ = i₂ := by
  have h_unit_zero : ∀ z : (ResField w)ˣ, (resLift w z.val).val * (localPi w)⁻¹.val ∉ LocalInt w := by
    intro z h0
    have hsub : ((resLift w z.val).val - (resLift w 0).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [resLift_zero] using h0
    have hmk := (resMk_sub_eq_zero_iff w (resLift w z.val) (resLift w 0)).mp hsub
    rw [resMk_resLift, resMk_resLift] at hmk
    exact z.ne_zero hmk
  rcases i₁ with ⟨⟩ | a | ⟨b, c₀, c₁⟩ | ⟨a, b, c₀, c₁⟩ | z | ⟨x, y⟩ <;>
    rcases i₂ with ⟨⟩ | a' | ⟨b', c₀', c₁'⟩ | ⟨a', b', c₀', c₁'⟩ | z' | ⟨x', y'⟩
  · rfl
  all_goals dsimp only [t2Rep] at hmem
  all_goals have hz2 : (localPi w) ^ (2 : ℤ) = (localPi w) ^ 2 := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  · have h := borelOf_rel_localK_iff w 0 1 1 0 2 0 0 0 0 (resLift w a').val 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 1 1 2 2 0 0 0 0 0 0 _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 1 2 1 2 0 0 0 0 _ _ _ 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 1 1 1 2 0 0 0 0 0 0 0 _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 0 1 1 1 2 0 0 0 0 0 _ _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 0 1 2 (resLift w a).val 0 0 0 0 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 1 0 2 (resLift w a).val 0 0 0 (resLift w a').val 0 0 0  (by simpa only [zpow_zero, zpow_one, hz2] using hmem)
    have hs : ((resLift w a').val - (resLift w a).val) * (localPi w)⁻¹.val ∈ LocalInt w := by simpa using h.2.2.1
    have hmk := (resMk_sub_eq_zero_iff w (resLift w a') (resLift w a)).mp hs
    rw [resMk_resLift, resMk_resLift] at hmk
    exact congrArg (Sum.inr ∘ Sum.inl) hmk.symm
  · have h := borelOf_rel_localK_iff w 1 0 1 2 2 (resLift w a).val 0 0 0 0 0 _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 2 1 2 (resLift w a).val 0 0 0 _ _ _ 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 1 1 2 (resLift w a).val 0 0 0 0 0 0 _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 0 1 1 2 (resLift w a).val 0 0 0 0 _ _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 2 0 1 2 0 0 _ _ 0 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 2 1 0 2 0 0 _ _ (resLift w a').val 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := (borelOf_rel_localK_iff w 1 2 1 2 2 0 0 ((resLift w b).val * (localPi w)⁻¹.val)
        (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2)
        0 0 ((resLift w b').val * (localPi w)⁻¹.val)
        (((resLift w c₀').val + (resLift w c₁').val * (localPi w).val) * (localPi w)⁻¹.val ^ 2)
        (by simpa only [zpow_zero, zpow_one, hz2] using hmem)).2.2.2 rfl
    have hb : b = b' := by
      have hs : ((resLift w b').val - (resLift w b).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [sub_mul] using h.2.1
      have hmk := (resMk_sub_eq_zero_iff w (resLift w b') (resLift w b)).mp hs
      rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
    have hc : c₀ = c₀' ∧ c₁ = c₁' := resLift2_eq_of_sub_div_sq w (by simpa [sub_mul] using h.2.2)
    rcases hc with ⟨rfl, rfl⟩; subst hb; rfl
  · have h := borelOf_rel_localK_iff w 1 2 2 1 2 0 0 _ _ _ _ _ 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 2 1 1 2 0 0 _ _ 0 0 0 _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 2 1 1 2 0 0 _ _ 0 _ _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 2 1 0 1 2 _ _ _ 0 0 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 2 1 1 0 2 _ _ _ 0 (resLift w a').val 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 2 1 1 2 2 _ _ _ 0 0 0 _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 2 1 2 1 2 ((resLift w a).val * (localPi w).val)
        (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2)
        ((resLift w b).val * (localPi w)⁻¹.val) 0
        ((resLift w a').val * (localPi w).val)
        (((resLift w c₀').val + (resLift w c₁').val * (localPi w).val) * (localPi w)⁻¹.val ^ 2)
        ((resLift w b').val * (localPi w)⁻¹.val) 0  (by simpa only [zpow_zero, zpow_one, hz2] using hmem)
    have ha : a = a' := by
      have hs : ((resLift w a').val - (resLift w a).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        have h' : ((resLift w a').val * (localPi w).val - (resLift w a).val * (localPi w).val) *
            (localPi w)⁻¹.val ^ 2 ∈ LocalInt w := by simpa [pow_two] using h.2.2.1
        have heq : ((resLift w a').val - (resLift w a).val) * (localPi w)⁻¹.val =
            ((resLift w a').val * (localPi w).val - (resLift w a).val * (localPi w).val) *
              (localPi w)⁻¹.val ^ 2 := by
          calc
            _ = ((resLift w a').val - (resLift w a).val) * ((localPi w).val * (localPi w)⁻¹.val) *
                  (localPi w)⁻¹.val := by
                rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
            _ = _ := by ring
        rwa [heq]
      have hmk := (resMk_sub_eq_zero_iff w (resLift w a') (resLift w a)).mp hs
      rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
    subst ha
    have hs := h.2.2.2 rfl
    have hb : b = b' := by
      have hbs : ((resLift w b').val - (resLift w b).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [sub_mul] using hs.2.1
      have hmk := (resMk_sub_eq_zero_iff w (resLift w b') (resLift w b)).mp hbs
      rw [resMk_resLift, resMk_resLift] at hmk; exact hmk.symm
    have hc : c₀ = c₀' ∧ c₁ = c₁' := resLift2_eq_of_sub_div_sq w (by simpa [sub_mul] using hs.1)
    rcases hc with ⟨rfl, rfl⟩; subst hb; rfl
  · have h := borelOf_rel_localK_iff w 2 1 1 1 2 _ _ _ 0 0 0 0 _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 2 1 1 1 2 _ _ _ 0 0 _ _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 0 1 2 0 0 0 _ 0 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 1 0 2 0 0 0 _ (resLift w a').val 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 1 2 2 0 0 0 _ 0 0 _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 2 1 2 0 0 0 _ _ _ _ 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := (borelOf_rel_localK_iff w 1 1 1 1 2 0 0 0 ((resLift w z.val).val * (localPi w)⁻¹.val)
        0 0 0 ((resLift w z'.val).val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one, hz2] using hmem)).2.2.2 rfl
    have hs : ((resLift w z'.val).val - (resLift w z.val).val) * (localPi w)⁻¹.val ∈ LocalInt w := by
      simpa [sub_mul] using h.2.2
    have hmk := (resMk_sub_eq_zero_iff w (resLift w z'.val) (resLift w z.val)).mp hs
    rw [resMk_resLift, resMk_resLift] at hmk
    have hz : z = z' := Units.ext hmk.symm
    subst hz; rfl
  · have h := (borelOf_rel_localK_iff w 1 1 1 1 2 0 0 0 ((resLift w z.val).val * (localPi w)⁻¹.val)
        0 ((resLift w x'.val).val * (localPi w)⁻¹.val) ((resLift w y').val * (localPi w)⁻¹.val)
        ((resLift w (y' ^ 2 * x'.val⁻¹)).val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one, hz2] using hmem)).2.2.2 rfl
    exact False.elim (h_unit_zero x' (by simpa using h.1))
  · have h := borelOf_rel_localK_iff w 1 1 0 1 2 0 _ _ _ 0 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 1 0 2 0 _ _ _ (resLift w a').val 0 0 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 1 2 2 0 _ _ _ 0 0 _ _ (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := borelOf_rel_localK_iff w 1 1 2 1 2 0 _ _ _ _ _ _ 0 (by simpa only [zpow_zero, zpow_one, hz2] using (by simpa only [zpow_zero, zpow_one, hz2] using hmem)); omega
  · have h := (borelOf_rel_localK_iff w 1 1 1 1 2 0 ((resLift w x.val).val * (localPi w)⁻¹.val)
        ((resLift w y).val * (localPi w)⁻¹.val) ((resLift w (y ^ 2 * x.val⁻¹)).val * (localPi w)⁻¹.val)
        0 0 0 ((resLift w z'.val).val * (localPi w)⁻¹.val) (by simpa only [zpow_zero, zpow_one, hz2] using hmem)).2.2.2 rfl
    exact False.elim (h_unit_zero x (by simpa using neg_mem h.1))
  · obtain ⟨rfl, rfl⟩ := t2_inj_11B w x x' y y' hmem; rfl

private theorem t2_surj_norm (n₁ n₂ : ℤ) (hn1_0 : 0 ≤ n₁) (hn1_le : n₁ ≤ 2)
    (hn2_0 : 0 ≤ n₂) (hn2_le : n₂ ≤ 2) (u s₁ s₂ s₃ : LocalField w)
    (h_int : ∀ i j,
      (standard _ (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ 2)).val).val i j ∈
        LocalInt w)
    (hmin : ∀ (k' : localK w) (b' : GSp (LocalField w)),
      b' = (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ 2)).val * k'.val →
      (∃ i j, (standard _ b').val i j * (localPi w)⁻¹.val ∉ LocalInt w) ∧
      (∀ i₁ i₂ j₁ j₂, ((standard _ b').val i₁ j₁ * (standard _ b').val i₂ j₂ -
          (standard _ b').val i₁ j₂ * (standard _ b').val i₂ j₁) * (localPi w)⁻¹.val ∈ LocalInt w)) :
    ∃ (i : T2Idx w) (k_adj : localK w),
      (borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ 2)).val * k_adj.val =
        (t2Rep w i).val := by
  have hminor := (hmin 1 _ (mul_one _).symm).2
  interval_cases n₁ <;> interval_cases n₂
  · -- `(0, 0)`
    exfalso; apply not_localPi_inv_mem w
    have h := hminor (.inl 0) (.inl 1) (.inl 0) (.inl 1)
    simpa [borelOf_matrix] using h
  · -- `(0, 1)`
    have hu : u ∈ LocalInt w := by simpa [borelOf_matrix] using h_int (.inl 0) (.inl 1)
    obtain ⟨s₁', s₂', s₃', hl⟩ :=
      borelOf_mul_leviShear w 1 (localPi w) u s₁ s₂ s₃ (localPi w ^ 2) (-u) (neg_mem hu)
    have hb'_eq : (borelOf w (localPi w ^ (0 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val *
        (leviShear w (-u) (neg_mem hu)).val =
        (borelOf w 1 (localPi w) 0 s₁' s₂' s₃' (localPi w ^ 2)).val := by
      simpa [add_neg_cancel] using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w 1 (localPi w) 0 s₁' s₂' s₃' (localPi w ^ 2)).val).val i j ∈ LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w (-u) _).property.1 l j)
    have hs1'_int : s₁' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 0)
    have hs2'_int : s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 1)
    have hs3'_int : s₃' ∈ LocalInt w := by
      have hm' := (hmin (leviShear w (-u) (neg_mem hu)) _ hb'_eq.symm).2 (.inl 0) (.inl 1) (.inl 0) (.inr 1)
      have hm'' : (localPi w).val * s₃' * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using hm'
      rwa [mul_comm (localPi w).val s₃', mul_assoc, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ (localPi w).ne_zero, mul_one] at hm''
    refine ⟨.inl (), leviShear w (-u) (neg_mem hu) *
      upperShear w (-s₁') (-s₂') (-s₃') (neg_mem hs1'_int) (neg_mem hs2'_int) (neg_mem hs3'_int), ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t2Rep]
  · -- `(0, 2)`
    exfalso; apply not_localPi_inv_mem w
    have h := hminor (.inl 0) (.inr 1) (.inl 0) (.inr 1)
    simpa [borelOf_matrix, Matrix.smul_apply, smul_eq_mul, pow_two,
      Units.val_inv_eq_inv_val, mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero] using h
  · -- `(1, 0)`
    have hu : u ∈ LocalInt w := by simpa [borelOf_matrix] using h_int (.inl 0) (.inl 1)
    obtain ⟨a, ha⟩ := exists_resLift_mod w ⟨u, hu⟩
    have hr : ((resLift w a).val - u) * (localPi w)⁻¹.val ∈ LocalInt w := by
      rw [show ((resLift w a).val - u) * (localPi w)⁻¹.val = -((u - (resLift w a).val) * (localPi w)⁻¹.val) by ring]
      exact neg_mem ha
    obtain ⟨s₁', s₂', s₃', hl⟩ :=
      borelOf_mul_leviShear w (localPi w) 1 u s₁ s₂ s₃ (localPi w ^ 2)
        (((resLift w a).val - u) * (localPi w)⁻¹.val) hr
    have hu' : u + (localPi w).val * (((resLift w a).val - u) * (localPi w)⁻¹.val) = (resLift w a).val := by
      calc
        _ = u + ((resLift w a).val - u) * ((localPi w).val * (localPi w)⁻¹.val) := by ring
        _ = (resLift w a).val := by
          rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]; ring
    rw [hu'] at hl
    have hb'_eq : (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (0 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val *
        (leviShear w (((resLift w a).val - u) * (localPi w)⁻¹.val) hr).val =
        (borelOf w (localPi w) 1 (resLift w a).val s₁' s₂' s₃' (localPi w ^ 2)).val := by
      simpa using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w (localPi w) 1 (resLift w a).val s₁' s₂' s₃' (localPi w ^ 2)).val).val i j ∈
          LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w _ hr).property.1 l j)
    have hs2'_int : s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 0)
    have hs3'_int : s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 1)
    have hs1'_int : s₁' ∈ LocalInt w := by
      have hm' := (hmin (leviShear w _ hr) _ hb'_eq.symm).2 (.inl 0) (.inl 1) (.inr 0) (.inl 1)
      have heq : ((standard _ (borelOf w (localPi w) 1 (resLift w a).val s₁' s₂' s₃' (localPi w ^ 2)).val).val
          (.inl 0) (.inr 0) * 1 - (resLift w a).val * s₂') * (localPi w)⁻¹.val = s₁' := by
        simp only [borelOf_matrix, fromBlocks_apply₁₂, Matrix.mul_apply, Fin.sum_univ_two]
        calc
          (((localPi w).val * s₁' + (resLift w a).val * s₂') * 1 - (resLift w a).val * s₂') * (localPi w)⁻¹.val
              = s₁' * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = s₁' := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      have hm'' : ((standard _ (borelOf w (localPi w) 1 (resLift w a).val s₁' s₂' s₃' (localPi w ^ 2)).val).val
          (.inl 0) (.inr 0) * 1 - (resLift w a).val * s₂') * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using hm'
      rwa [heq] at hm''
    refine ⟨.inr (.inl a), leviShear w (((resLift w a).val - u) * (localPi w)⁻¹.val) hr *
      upperShear w (-s₁') (-s₂') (-s₃') (neg_mem hs1'_int) (neg_mem hs2'_int) (neg_mem hs3'_int), ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t2Rep]
  · -- `(1, 1)`
    have hu_int : u ∈ LocalInt w := by
      simpa [borelOf_matrix] using h_int (.inl 0) (.inl 1)
    have hu2_div : u ^ 2 * (localPi w)⁻¹.val ∈ LocalInt w := by
      have hm' := hminor (.inl 0) (.inr 1) (.inl 1) (.inr 0)
      have heq : u * (-u) * (localPi w)⁻¹.val = -(u ^ 2 * (localPi w)⁻¹.val) := by ring
      have hD10' : (standard _ (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val).val
          (.inr 1) (.inr 0) = -u := by
        simp only [borelOf_matrix, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_pow_eq_pow_val, pow_two,
          Units.val_mul, zpow_one, Units.val_inv_eq_inv_val]
        calc
          _ = -u * (((localPi w).val * (localPi w).val⁻¹) * ((localPi w).val * (localPi w).val⁻¹)) := by ring
          _ = -u := by rw [mul_inv_cancel₀ (localPi w).ne_zero, mul_one, mul_one]
      have hA01 : (standard _ (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val).val
          (.inl 0) (.inl 1) = u := by simp [borelOf_matrix]
      have hD11_0 : (standard _ (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val).val
          (.inr 1) (.inl 1) = 0 := by simp [borelOf_matrix]
      rw [hA01, hD10', hD11_0, mul_zero, sub_zero, heq] at hm'
      exact neg_mem_iff.mp hm'
    have hu_div : u * (localPi w)⁻¹.val ∈ LocalInt w := by
      have hsq : resMk w (⟨u, hu_int⟩ ^ 2) = 0 := by
        rw [resMk_eq_zero_iff]
        have heq : (⟨u, hu_int⟩ ^ 2 : LocalInt w).val = u ^ 2 := rfl
        rw [heq]
        by_cases h0 : u ^ 2 = 0
        · simp [h0, zero_lt_one]
        · have ho := (mem_int_iff_ord_nonneg w (mul_ne_zero h0 (localPi w)⁻¹.ne_zero)).mp hu2_div
          rw [ord_mul w h0 (localPi w)⁻¹.ne_zero, Units.val_inv_eq_inv_val,
            ord_inv w (localPi w).ne_zero, ord_localPi] at ho
          rw [val_eq_exp_neg_ord w h0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      rw [map_pow, pow_two, mul_self_eq_zero] at hsq
      simpa using (resMk_sub_eq_zero_iff w ⟨u, hu_int⟩ 0).mpr hsq
    have huw : -u * (localPi w)⁻¹.val ∈ LocalInt w := by simpa using neg_mem hu_div
    obtain ⟨s₁', s₂', s₃', hl⟩ := borelOf_mul_leviShear w (localPi w) (localPi w) u s₁ s₂ s₃
      (localPi w ^ 2) (-u * (localPi w)⁻¹.val) huw
    have hu' : u + (localPi w).val * (-u * (localPi w)⁻¹.val) = 0 := by
      calc
        _ = u - u * ((localPi w).val * (localPi w)⁻¹.val) := by ring
        _ = 0 := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one, sub_self]
    rw [hu'] at hl
    have hb'_eq : (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val *
        (leviShear w (-u * (localPi w)⁻¹.val) huw).val =
        (borelOf w (localPi w) (localPi w) 0 s₁' s₂' s₃' (localPi w ^ 2)).val := by
      simpa using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w (localPi w) (localPi w) 0 s₁' s₂' s₃' (localPi w ^ 2)).val).val i j ∈
          LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w _ huw).property.1 l j)
    have hb1 : (localPi w).val * s₁' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 0)
    have hb2 : (localPi w).val * s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 1)
    have hb3 : (localPi w).val * s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 1)
    have hnz_and_det := hmin (leviShear w (-u * (localPi w)⁻¹.val) huw) _ hb'_eq.symm
    have hdet_mod : ((localPi w).val * s₁' * ((localPi w).val * s₃') -
        ((localPi w).val * s₂') ^ 2) * (localPi w)⁻¹.val ∈ LocalInt w := by
      have hm' := hnz_and_det.2 (.inl 0) (.inl 1) (.inr 0) (.inr 1)
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using hm'
    have hdet_res : resMk w ⟨(localPi w).val * s₁', hb1⟩ * resMk w ⟨(localPi w).val * s₃', hb3⟩ -
        resMk w ⟨(localPi w).val * s₂', hb2⟩ ^ 2 = 0 := by
      rw [← map_pow, ← map_mul, ← map_sub]
      have hsub : (⟨(localPi w).val * s₁', hb1⟩ * ⟨(localPi w).val * s₃', hb3⟩ -
          ⟨(localPi w).val * s₂', hb2⟩ ^ 2 : LocalInt w) =
          ⟨(localPi w).val * s₁' * ((localPi w).val * s₃') - ((localPi w).val * s₂') ^ 2,
            sub_mem (mul_mem hb1 hb3) (pow_mem hb2 2)⟩ := rfl
      rw [hsub]
      exact (resMk_sub_eq_zero_iff w _ 0).mp (by simpa using hdet_mod)
    have mk_diff {s c} (hc : ((localPi w).val * s - (resLift w c).val) * (localPi w)⁻¹.val ∈ LocalInt w) :
        (resLift w c).val * (localPi w)⁻¹.val - s ∈ LocalInt w := by
      have h1 := neg_mem hc
      have heq : -(((localPi w).val * s - (resLift w c).val) * (localPi w)⁻¹.val) =
          (resLift w c).val * (localPi w)⁻¹.val - s := by
        calc
          _ = (resLift w c).val * (localPi w)⁻¹.val - s * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rwa [← heq]
    have unpi {s} {hs : (localPi w).val * s ∈ LocalInt w}
        (h0 : resMk w ⟨(localPi w).val * s, hs⟩ = 0) : s ∈ LocalInt w := by
      have h1 := (resMk_sub_eq_zero_iff w ⟨(localPi w).val * s, hs⟩ 0).mpr h0
      have h2 : ((localPi w).val * s - (0 : LocalInt w).val) * (localPi w)⁻¹.val = s := by
        simp only [ZeroMemClass.coe_zero, sub_zero, Units.val_inv_eq_inv_val]
        rw [mul_comm (localPi w).val s, mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rwa [h2] at h1
    have mul_pi_inv_mem {s} (hs : s ∈ LocalInt w) :
        (localPi w).val * s * (localPi w)⁻¹.val ∈ LocalInt w := by
      rw [mul_comm (localPi w).val s, mul_assoc, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      exact hs
    by_cases hx0 : resMk w ⟨(localPi w).val * s₁', hb1⟩ = 0
    · have hs1_int : s₁' ∈ LocalInt w := unpi hx0
      have hy0 : resMk w ⟨(localPi w).val * s₂', hb2⟩ = 0 := by
        rw [hx0, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hdet_res; exact hdet_res
      have hs2_int : s₂' ∈ LocalInt w := unpi hy0
      have hz0 : resMk w ⟨(localPi w).val * s₃', hb3⟩ ≠ 0 := by
        intro hz
        have hs3_int : s₃' ∈ LocalInt w := unpi hz
        obtain ⟨i, j, hij⟩ := hnz_and_det.1
        apply hij
        rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
            pow_two, Units.val_inv_eq_inv_val, (LocalInt w).zero_mem]
        · exact mul_pi_inv_mem hs1_int
        · exact mul_pi_inv_mem hs2_int
        · exact mul_pi_inv_mem hs2_int
        · exact mul_pi_inv_mem hs3_int
      let z : (ResField w)ˣ := Units.mk0 _ hz0
      have hz_mod : ((localPi w).val * s₃' - (resLift w z.val).val) * (localPi w)⁻¹.val ∈ LocalInt w :=
        (resMk_sub_eq_zero_iff w ⟨(localPi w).val * s₃', hb3⟩ (resLift w z.val)).mpr (resMk_resLift w z.val).symm
      refine ⟨.inr (.inr (.inr (.inr (.inl z)))), leviShear w (-u * (localPi w)⁻¹.val) huw *
        upperShear w (-s₁') (-s₂') ((resLift w z.val).val * (localPi w)⁻¹.val - s₃')
          (neg_mem hs1_int) (neg_mem hs2_int) (mk_diff hz_mod), ?_⟩
      rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
      simp [t2Rep]
    · let x : (ResField w)ˣ := Units.mk0 _ hx0
      let y : ResField w := resMk w ⟨(localPi w).val * s₂', hb2⟩
      have hx_mod : ((localPi w).val * s₁' - (resLift w x.val).val) * (localPi w)⁻¹.val ∈ LocalInt w :=
        (resMk_sub_eq_zero_iff w ⟨(localPi w).val * s₁', hb1⟩ (resLift w x.val)).mpr (resMk_resLift w x.val).symm
      have hy_mod : ((localPi w).val * s₂' - (resLift w y).val) * (localPi w)⁻¹.val ∈ LocalInt w :=
        (resMk_sub_eq_zero_iff w ⟨(localPi w).val * s₂', hb2⟩ (resLift w y)).mpr (resMk_resLift w _).symm
      have hz_res : resMk w ⟨(localPi w).val * s₃', hb3⟩ = y ^ 2 * x.val⁻¹ := by
        have hm1 : x.val * resMk w ⟨(localPi w).val * s₃', hb3⟩ = y ^ 2 := sub_eq_zero.mp hdet_res
        calc
          _ = x.val⁻¹ * (x.val * resMk w ⟨(localPi w).val * s₃', hb3⟩) := by
            rw [← mul_assoc, inv_mul_cancel₀ x.ne_zero, one_mul]
          _ = y ^ 2 * x.val⁻¹ := by rw [hm1, mul_comm]
      have hz_mod : ((localPi w).val * s₃' - (resLift w (y ^ 2 * x.val⁻¹)).val) * (localPi w)⁻¹.val ∈ LocalInt w :=
        (resMk_sub_eq_zero_iff w ⟨(localPi w).val * s₃', hb3⟩ (resLift w (y ^ 2 * x.val⁻¹))).mpr
          (by rw [resMk_resLift, hz_res])
      refine ⟨.inr (.inr (.inr (.inr (.inr (x, y))))), leviShear w (-u * (localPi w)⁻¹.val) huw *
        upperShear w ((resLift w x.val).val * (localPi w)⁻¹.val - s₁')
          ((resLift w y).val * (localPi w)⁻¹.val - s₂')
          ((resLift w (y ^ 2 * x.val⁻¹)).val * (localPi w)⁻¹.val - s₃')
          (mk_diff hx_mod) (mk_diff hy_mod) (mk_diff hz_mod), ?_⟩
      rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
      simp [t2Rep]
  · -- `(1, 2)`
    have hD10 : (localPi w).val ^ 2 * (-(u * (localPi w)⁻¹.val * ((localPi w ^ 2)⁻¹.val))) ∈ LocalInt w := by
      have hz2 : (localPi w) ^ (2 : ℤ) = (localPi w) ^ 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have h : ((localPi w ^ 2).val • !![(localPi w)⁻¹.val, -u * (localPi w)⁻¹.val * (localPi w ^ 2)⁻¹.val;
          0, (localPi w ^ 2)⁻¹.val]ᵀ : Matrix (Fin 2) (Fin 2) (LocalField w)) 1 0 ∈ LocalInt w := by
        simpa [borelOf_matrix, zpow_one, hz2] using h_int (.inr 1) (.inr 0)
      simpa [Matrix.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val] using h
    have huw : -u * (localPi w)⁻¹.val ∈ LocalInt w := by
      have heq : (localPi w).val ^ 2 * (-(u * (localPi w)⁻¹.val * (localPi w ^ 2)⁻¹.val)) =
          -u * (localPi w)⁻¹.val := by
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        calc
          _ = -(u * (localPi w).val⁻¹) * ((localPi w).val ^ 2 * ((localPi w).val ^ 2)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 (localPi w).ne_zero), mul_one, neg_mul]
      rwa [← heq]
    obtain ⟨s₁', s₂', s₃', hl⟩ := borelOf_mul_leviShear w (localPi w) (localPi w ^ 2) u s₁ s₂ s₃
      (localPi w ^ 2) (-u * (localPi w)⁻¹.val) huw
    have hu' : u + (localPi w).val * (-u * (localPi w)⁻¹.val) = 0 := by
      calc
        _ = u - u * ((localPi w).val * (localPi w)⁻¹.val) := by ring
        _ = 0 := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one, sub_self]
    rw [hu'] at hl
    have hb'_eq : (borelOf w (localPi w ^ (1 : ℤ)) (localPi w ^ (2 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val *
        (leviShear w (-u * (localPi w)⁻¹.val) huw).val =
        (borelOf w (localPi w) (localPi w ^ 2) 0 s₁' s₂' s₃' (localPi w ^ 2)).val := by
      simpa using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w (localPi w) (localPi w ^ 2) 0 s₁' s₂' s₃' (localPi w ^ 2)).val).val i j ∈
          LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w _ huw).property.1 l j)
    have hs1'_int : s₁' ∈ LocalInt w := by
      have hm' := (hmin (leviShear w _ huw) _ hb'_eq.symm).2 (.inl 0) (.inr 1) (.inr 0) (.inr 1)
      have hm'' : (localPi w).val * s₁' * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
          Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, pow_two, mul_assoc,
          mul_inv_cancel₀ (localPi w).ne_zero] using hm'
      rwa [mul_comm (localPi w).val s₁', mul_assoc, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ (localPi w).ne_zero, mul_one] at hm''
    have hws2' : (localPi w).val * s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 0) (.inr 1)
    have hw2s3' : (localPi w).val ^ 2 * s₃' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val] using
        h_b' (.inl 1) (.inr 1)
    obtain ⟨b_res, hb_res⟩ := exists_resLift_mod w ⟨(localPi w).val * s₂', hws2'⟩
    obtain ⟨c₀, c₁, hc⟩ := exists_resLift2_mod w ⟨(localPi w).val ^ 2 * s₃', hw2s3'⟩
    have hs2_diff : (resLift w b_res).val * (localPi w)⁻¹.val - s₂' ∈ LocalInt w := by
      have heq : -(((localPi w).val * s₂' - (resLift w b_res).val) * (localPi w)⁻¹.val) =
          (resLift w b_res).val * (localPi w)⁻¹.val - s₂' := by
        calc
          _ = (resLift w b_res).val * (localPi w)⁻¹.val - s₂' * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rw [← heq]; exact neg_mem hb_res
    have hs3_diff : ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 - s₃' ∈
        LocalInt w := by
      have heq : -(((localPi w).val ^ 2 * s₃' -
          ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) * (localPi w)⁻¹.val ^ 2) =
          ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 - s₃' := by
        calc
          _ = ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 -
              s₃' * (((localPi w).val * (localPi w)⁻¹.val) ^ 2) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, one_pow, mul_one]
      rw [← heq]; exact neg_mem hc
    refine ⟨.inr (.inr (.inl (b_res, c₀, c₁))), leviShear w (-u * (localPi w)⁻¹.val) huw *
      upperShear w (-s₁') ((resLift w b_res).val * (localPi w)⁻¹.val - s₂')
        (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 - s₃')
        (neg_mem hs1'_int) hs2_diff hs3_diff, ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t2Rep]
  · -- `(2, 0)`
    exfalso; apply not_localPi_inv_mem w
    have h := hminor (.inl 1) (.inr 0) (.inl 1) (.inr 0)
    simpa [borelOf_matrix, Matrix.smul_apply, smul_eq_mul, pow_two,
      Units.val_inv_eq_inv_val, mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero] using h
  · -- `(2, 1)`
    have hD10 : (localPi w).val ^ 2 * (-(u * (localPi w ^ 2)⁻¹.val * (localPi w)⁻¹.val)) ∈ LocalInt w := by
      have hz2 : (localPi w) ^ (2 : ℤ) = (localPi w) ^ 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have h : ((localPi w ^ 2).val • !![(localPi w ^ 2)⁻¹.val, -u * (localPi w ^ 2)⁻¹.val * (localPi w)⁻¹.val;
          0, (localPi w)⁻¹.val]ᵀ : Matrix (Fin 2) (Fin 2) (LocalField w)) 1 0 ∈ LocalInt w := by
        simpa [borelOf_matrix, zpow_one, hz2] using h_int (.inr 1) (.inr 0)
      simpa [Matrix.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val] using h
    have hu_div : -u * (localPi w)⁻¹.val ∈ LocalInt w := by
      have heq : (localPi w).val ^ 2 * (-(u * (localPi w ^ 2)⁻¹.val * (localPi w)⁻¹.val)) =
          -u * (localPi w)⁻¹.val := by
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        calc
          _ = -(u * (localPi w).val⁻¹) * ((localPi w).val ^ 2 * ((localPi w).val ^ 2)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 (localPi w).ne_zero), mul_one, neg_mul]
      rwa [← heq]
    obtain ⟨a, ha⟩ := exists_resLift_mod w ⟨u * (localPi w)⁻¹.val, by simpa using neg_mem hu_div⟩
    have ha' : -((u * (localPi w)⁻¹.val - (resLift w a).val) * (localPi w)⁻¹.val) ∈ LocalInt w := neg_mem ha
    have hr : ((resLift w a).val * (localPi w).val - u) * (localPi w ^ 2)⁻¹.val ∈ LocalInt w := by
      have heq : ((resLift w a).val * (localPi w).val - u) * (localPi w ^ 2)⁻¹.val =
          -((u * (localPi w)⁻¹.val - (resLift w a).val) * (localPi w)⁻¹.val) := by
        simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        calc
          ((resLift w a).val * (localPi w).val - u) * ((localPi w).val ^ 2)⁻¹
              = ((resLift w a).val * ((localPi w).val * (localPi w).val⁻¹) - u * (localPi w).val⁻¹) * (localPi w).val⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ (localPi w).ne_zero, mul_one]; ring
      rw [heq]; exact ha'
    obtain ⟨s₁', s₂', s₃', hl⟩ :=
      borelOf_mul_leviShear w (localPi w ^ 2) (localPi w) u s₁ s₂ s₃ (localPi w ^ 2)
        (((resLift w a).val * (localPi w).val - u) * (localPi w ^ 2)⁻¹.val) hr
    have hu' : u + (localPi w ^ 2).val *
        (((resLift w a).val * (localPi w).val - u) * (localPi w ^ 2)⁻¹.val) =
        (resLift w a).val * (localPi w).val := by
      calc
        _ = u + ((resLift w a).val * (localPi w).val - u) *
            ((localPi w ^ 2).val * (localPi w ^ 2)⁻¹.val) := by ring
        _ = (resLift w a).val * (localPi w).val := by
          rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w ^ 2).ne_zero, mul_one]; ring
    rw [hu'] at hl
    have hb'_eq : (borelOf w (localPi w ^ (2 : ℤ)) (localPi w ^ (1 : ℤ)) u s₁ s₂ s₃ (localPi w ^ 2)).val *
        (leviShear w _ hr).val =
        (borelOf w (localPi w ^ 2) (localPi w) ((resLift w a).val * (localPi w).val) s₁' s₂' s₃'
          (localPi w ^ 2)).val := by
      simpa using hl
    have h_b' : ∀ i j,
        (standard _ (borelOf w (localPi w ^ 2) (localPi w) ((resLift w a).val * (localPi w).val)
          s₁' s₂' s₃' (localPi w ^ 2)).val).val i j ∈ LocalInt w := by
      intro i j; rw [← hb'_eq, map_mul, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (h_int i l) ((leviShear w _ hr).property.1 l j)
    have hs3'_int : s₃' ∈ LocalInt w := by
      have hm' := (hmin (leviShear w _ hr) _ hb'_eq.symm).2 (.inl 1) (.inr 0) (.inr 1) (.inr 0)
      have hm'' : (localPi w).val * s₃' * (localPi w)⁻¹.val ∈ LocalInt w := by
        simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
          Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, pow_two, mul_assoc,
          mul_inv_cancel₀ (localPi w).ne_zero] using hm'
      rwa [mul_comm (localPi w).val s₃', mul_assoc, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ (localPi w).ne_zero, mul_one] at hm''
    have hws2' : (localPi w).val * s₂' ∈ LocalInt w := by
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two] using h_b' (.inl 1) (.inr 0)
    have hB00 : (localPi w).val ^ 2 * s₁' + (resLift w a).val * ((localPi w).val * s₂') ∈ LocalInt w := by
      have h := h_b' (.inl 0) (.inr 0)
      simpa [borelOf_matrix, Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val, mul_assoc] using h
    have hw2s1' : (localPi w).val ^ 2 * s₁' ∈ LocalInt w := by
      have : (localPi w).val ^ 2 * s₁' =
          ((localPi w).val ^ 2 * s₁' + (resLift w a).val * ((localPi w).val * s₂')) -
          (resLift w a).val * ((localPi w).val * s₂') := by ring
      rw [this]; exact sub_mem hB00 (mul_mem (resLift w a).property hws2')
    obtain ⟨b_res, hb_res⟩ := exists_resLift_mod w ⟨(localPi w).val * s₂', hws2'⟩
    obtain ⟨c₀, c₁, hc⟩ := exists_resLift2_mod w ⟨(localPi w).val ^ 2 * s₁', hw2s1'⟩
    have hs2_diff : (resLift w b_res).val * (localPi w)⁻¹.val - s₂' ∈ LocalInt w := by
      have heq : -(((localPi w).val * s₂' - (resLift w b_res).val) * (localPi w)⁻¹.val) =
          (resLift w b_res).val * (localPi w)⁻¹.val - s₂' := by
        calc
          _ = (resLift w b_res).val * (localPi w)⁻¹.val - s₂' * ((localPi w).val * (localPi w)⁻¹.val) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, mul_one]
      rw [← heq]; exact neg_mem hb_res
    have hs1_diff : ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 - s₁' ∈
        LocalInt w := by
      have heq : -(((localPi w).val ^ 2 * s₁' -
          ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val)) * (localPi w)⁻¹.val ^ 2) =
          ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 - s₁' := by
        calc
          _ = ((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 -
              s₁' * (((localPi w).val * (localPi w)⁻¹.val) ^ 2) := by ring
          _ = _ := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (localPi w).ne_zero, one_pow, mul_one]
      rw [← heq]; exact neg_mem hc
    refine ⟨.inr (.inr (.inr (.inl (a, b_res, c₀, c₁)))), leviShear w _ hr *
      upperShear w (((resLift w c₀).val + (resLift w c₁).val * (localPi w).val) * (localPi w)⁻¹.val ^ 2 - s₁')
        ((resLift w b_res).val * (localPi w)⁻¹.val - s₂') (-s₃') hs1_diff hs2_diff (neg_mem hs3'_int), ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, hb'_eq, borelOf_mul_upperShear]
    simp [t2Rep]
  · -- `(2, 2)`
    exfalso; apply not_localPi_inv_mem w
    have h := hminor (.inr 0) (.inr 1) (.inr 0) (.inr 1)
    simpa [borelOf_matrix, Matrix.smul_apply, smul_eq_mul, pow_two,
      Units.val_inv_eq_inv_val, mul_assoc, mul_inv_cancel₀ (localPi w).ne_zero] using h

private theorem t2_surj (k : localK w) :
    ∃ i : T2Idx w, (t2Rep w i).val⁻¹ * (k.val * localHecke w 2) ∈ localK w := by
  let t₂ := localHecke w 2
  have hkt_int : ∀ i j, (standard _ (k.val * t₂)).val i j ∈ LocalInt w := by
    intro i j
    rw [map_mul, Units.val_mul, Matrix.mul_apply]
    refine sum_mem fun l _ => mul_mem (k.property.1 i l) ?_
    rcases l with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [t₂, localHecke, diagonalSimilitude_matrix, (LocalInt w).one_mem,
        (LocalInt w).zero_mem, localPi_mem_int, pow_two, mul_mem (localPi_mem_int w) (localPi_mem_int w)]
  obtain ⟨b₀, k₀, hbk₀⟩ := iwasawa w (k.val * t₂)
  have hb₀_int : ∀ i j, (standard _ b₀.val).val i j ∈ LocalInt w := by
    intro i j
    have heq : b₀.val = (k.val * t₂) * k₀⁻¹.val := by rw [hbk₀]; simp [mul_assoc]
    rw [heq, map_mul, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (hkt_int i l) (k₀.property.2.1 l j)
  have hm_b₀ : ord w (multiplier _ b₀.val).val = 2 := by
    have heq : multiplier _ b₀.val = multiplier _ k.val * multiplier _ t₂ * multiplier _ k₀⁻¹.val := by
      have := congrArg (multiplier _) (show b₀.val = k.val * t₂ * k₀⁻¹.val by rw [hbk₀]; simp [mul_assoc])
      simpa [map_mul] using this
    have hk_ord : ord w (multiplier _ k.val).val = 0 := by
      have h1 := (mem_int_iff_ord_nonneg w (multiplier _ k.val).ne_zero).mp k.property.2.2.1
      have h2 := (mem_int_iff_ord_nonneg w (inv_ne_zero (multiplier _ k.val).ne_zero)).mp
        (by simpa [map_inv] using k.property.2.2.2)
      rw [ord_inv w (multiplier _ k.val).ne_zero] at h2; omega
    have hk₀_ord : ord w (multiplier _ k₀⁻¹.val).val = 0 := by
      have h1 := (mem_int_iff_ord_nonneg w (multiplier _ k₀⁻¹.val).ne_zero).mp k₀.property.2.2.2
      have h2 := (mem_int_iff_ord_nonneg w (inv_ne_zero (multiplier _ k₀⁻¹.val).ne_zero)).mp
        (by simpa [map_inv] using k₀.property.2.2.1)
      rw [ord_inv w (multiplier _ k₀⁻¹.val).ne_zero] at h2; omega
    have ht₂_ord : ord w (multiplier _ t₂).val = 2 := by
      simp [t₂, localHecke, diagonalSimilitude_multiplier, pow_two,
        ord_mul w (localPi w).ne_zero (localPi w).ne_zero, ord_localPi]
    rw [heq, Units.val_mul, Units.val_mul,
      ord_mul w (mul_ne_zero (multiplier _ k.val).ne_zero (multiplier _ t₂).ne_zero)
        (multiplier _ k₀⁻¹.val).ne_zero,
      ord_mul w (multiplier _ k.val).ne_zero (multiplier _ t₂).ne_zero,
      hk_ord, ht₂_ord, hk₀_ord]
    omega
  obtain ⟨hn1_0, hn1_le, hn2_0, hn2_le, k_norm, u, s₁, s₂, s₃, hbn, h_int⟩ :=
    borel_normalize_diag w b₀ hb₀_int
  rw [hm_b₀] at hn1_le hn2_le
  set n₁ := ord w ((standard _ b₀.val).val (.inl 0) (.inl 0))
  set n₂ := ord w ((standard _ b₀.val).val (.inl 1) (.inl 1))
  set b_norm := borelOf w (localPi w ^ n₁) (localPi w ^ n₂) u s₁ s₂ s₃ (localPi w ^ 2)
  have hbn' : b₀.val * k_norm.val = b_norm.val := by simpa [b_norm, hm_b₀] using hbn
  have h_int' : ∀ i j, (standard _ b_norm.val).val i j ∈ LocalInt w := by
    simpa [b_norm, hm_b₀] using h_int
  have hkt_b : k.val * t₂ = b_norm.val * (k_norm⁻¹ * k₀).val := by
    calc
      k.val * t₂ = b₀.val * k₀.val := hbk₀
      _ = b₀.val * (k_norm * (k_norm⁻¹ * k₀)).val := by rw [mul_inv_cancel_left]
      _ = (b₀.val * k_norm.val) * (k_norm⁻¹ * k₀).val := by simp [Subgroup.coe_mul, mul_assoc]
      _ = b_norm.val * (k_norm⁻¹ * k₀).val := by rw [hbn']
  have hmin : ∀ (k' : localK w) (b' : GSp (LocalField w)), b' = b_norm.val * k'.val →
      (∃ i j, (standard _ b').val i j * (localPi w)⁻¹.val ∉ LocalInt w) ∧
      (∀ i₁ i₂ j₁ j₂, ((standard _ b').val i₁ j₁ * (standard _ b').val i₂ j₂ -
          (standard _ b').val i₁ j₂ * (standard _ b').val i₂ j₁) * (localPi w)⁻¹.val ∈ LocalInt w) := by
    intro k' b' hb'
    have heq : b' = k.val * localHecke w 2 * (k₀⁻¹ * k_norm * k').val := by
      calc
        b' = b_norm.val * k'.val := hb'
        _ = (b₀.val * k_norm.val) * k'.val := by rw [← hbn']
        _ = (b₀.val * (k₀ * k₀⁻¹).val) * k_norm.val * k'.val := by simp
        _ = (k.val * localHecke w 2) * (k₀⁻¹ * k_norm * k').val := by
              simp only [Subgroup.coe_mul, mul_assoc]
              rw [← mul_assoc b₀.val k₀.val, ← hbk₀, mul_assoc]
    rw [heq]
    exact minor_div_pi_of_t2 w k (k₀⁻¹ * k_norm * k')
  obtain ⟨i, k_adj, hi⟩ := t2_surj_norm w n₁ n₂ hn1_0 hn1_le hn2_0 hn2_le u s₁ s₂ s₃ h_int' hmin
  refine ⟨i, ?_⟩
  have heq : (t2Rep w i).val⁻¹ * (k.val * t₂) = (k_adj⁻¹ * (k_norm⁻¹ * k₀)).val := by
    rw [hkt_b, ← hi, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rfl
  rw [heq]
  exact (k_adj⁻¹ * (k_norm⁻¹ * k₀)).property

/-- Exact eigenvalue of `T₂ = diag(1, ϖ, ϖ², ϖ)`:
`α₂ β² + q α₁ β² + q³ α₁ α₂² β² + q⁴ α₁² α₂ β² + (q² - 1) α₁ α₂ β²`
across its `1 + q + q³ + q⁴ + (q² - 1)` right cosets. -/
theorem localHecke_two_eigen (α₁ α₂ β : ℂˣ) [Fintype (Sheets (localK w) (localHecke w 2))] :
    (∑ s : Sheets (localK w) (localHecke w 2), phi w α₁ α₂ β ((Quotient.out s).val * localHecke w 2)) =
      (α₂ : ℂ) * (β : ℂ) ^ 2 + (qNorm w : ℂ) * α₁ * (β : ℂ) ^ 2 +
      (qNorm w : ℂ) ^ 3 * α₁ * (α₂ : ℂ) ^ 2 * (β : ℂ) ^ 2 +
      (qNorm w : ℂ) ^ 4 * (α₁ : ℂ) ^ 2 * α₂ * (β : ℂ) ^ 2 +
      ((qNorm w : ℂ) ^ 2 - 1) * (α₁ * α₂ * (β : ℂ) ^ 2) := by
  rw [hecke_sum_of_reps w α₁ α₂ β (localHecke w 2) (t2Rep w) (t2_mem w) (t2_inj w) (t2_surj w)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  have ord_sq : ord w ((localPi w).val ^ 2) = 2 := by
    rw [pow_two, ord_mul w (localPi w).ne_zero (localPi w).ne_zero, ord_localPi]; norm_num
  have hc01 : borelChar w α₁ α₂ β (t2Rep w (.inl ())) = (α₂ : ℂ) * (β : ℂ) ^ 2 := by
    simp [t2Rep, borelChar_borelOf, ord_one, ord_localPi, ord_sq, Units.val_pow_eq_pow_val]
  have hc10 : ∀ a, borelChar w α₁ α₂ β (t2Rep w (.inr (.inl a))) = (α₁ : ℂ) * (β : ℂ) ^ 2 := by
    intro a; simp [t2Rep, borelChar_borelOf, ord_one, ord_localPi, ord_sq, Units.val_pow_eq_pow_val]
  have hc12 : ∀ b c₀ c₁,
      borelChar w α₁ α₂ β (t2Rep w (.inr (.inr (.inl (b, c₀, c₁))))) =
        (α₁ : ℂ) * (α₂ : ℂ) ^ 2 * (β : ℂ) ^ 2 := by
    intro b c₀ c₁
    simp [t2Rep, borelChar_borelOf, ord_localPi, ord_sq, Units.val_pow_eq_pow_val]
  have hc21 : ∀ a b c₀ c₁,
      borelChar w α₁ α₂ β (t2Rep w (.inr (.inr (.inr (.inl (a, b, c₀, c₁)))))) =
        (α₁ : ℂ) ^ 2 * α₂ * (β : ℂ) ^ 2 := by
    intro a b c₀ c₁
    simp [t2Rep, borelChar_borelOf, ord_localPi, ord_sq, Units.val_pow_eq_pow_val]
  have hc11A : ∀ z,
      borelChar w α₁ α₂ β (t2Rep w (.inr (.inr (.inr (.inr (.inl z)))))) =
        (α₁ : ℂ) * α₂ * (β : ℂ) ^ 2 := by
    intro z; simp [t2Rep, borelChar_borelOf, ord_localPi, ord_sq, Units.val_pow_eq_pow_val]
  have hc11B : ∀ x y,
      borelChar w α₁ α₂ β (t2Rep w (.inr (.inr (.inr (.inr (.inr (x, y))))))) =
        (α₁ : ℂ) * α₂ * (β : ℂ) ^ 2 := by
    intro x y; simp [t2Rep, borelChar_borelOf, ord_localPi, ord_sq, Units.val_pow_eq_pow_val]
  simp only [hc01, hc10, hc12, hc21, hc11A, hc11B, Finset.sum_const, Finset.card_univ,
    Fintype.card_units, card_resField, nsmul_eq_mul]
  have hcard : ((qNorm w - 1 : ℕ) : ℂ) = (qNorm w : ℂ) - 1 := by
    rw [Nat.cast_sub (qNorm_pos w), Nat.cast_one]
  rw [hcard]
  ring

end
end Foundations.NumberTheory.AbelianSurfaces.LocalHecke
