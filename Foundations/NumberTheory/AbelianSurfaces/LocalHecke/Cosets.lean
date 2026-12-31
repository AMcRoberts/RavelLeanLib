import Foundations.NumberTheory.AbelianSurfaces.LocalHecke.Hecke

/-! General spherical Hecke double-coset decompositions and eigenvalues:
- Group-agnostic coset-sum criterion (`iwasawa_hecke_sum_of_reps`);
- Arbitrary-rank `GL_n(ℚ_w) / GL_n(ℤ_w)` Grassmannian/HNF coset decomposition and exact
  Satake eigenvalues for all `t_j = diag(ϖ^j, 1^{n-j})` (`glHecke_eigen`, `glHecke_eigen_of_poly`);
- Symplectic specialization `GSp₄(ℚ_w) / GSp₄(ℤ_w)` (`localHecke_zero_eigen`,
  `localHecke_one_eigen`, `localHecke_two_eigen`).

Pure DVR linear algebra, zero Galois, zero Faltings, zero analytics. -/
namespace Foundations.NumberTheory.AbelianSurfaces.LocalHecke

open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG
open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped NumberField.AdeleRing RestrictedProduct Classical

noncomputable section

/-! ### 0. Group-Agnostic Coset-Sum Criterion -/

/-- **General Coset-Sum Criterion**:
For ANY group `G` with Iwasawa decomposition `G = B · K`, character `χ : B →* ℂ` trivial on
`B ∩ K`, and ANY complete irredundant set `rep : I → B` of `K`-coset representatives inside
`K t K`, the Hecke eigenvalue of `iwasawaPhi` on `t` equals `∑ i : I, χ (rep i)`. -/
theorem iwasawa_hecke_sum_of_reps {G I : Type} [Group G] [Fintype I]
    (B K : Subgroup G) (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (hχK : ∀ b : B, b.val ∈ K → χ b = 1)
    (t : G) [Fintype (Sheets K t)] (rep : I → B)
    (hmem : ∀ i, ∃ k₁ k₂ : K, (rep i).val = k₁.val * t * k₂.val)
    (hinj : ∀ i₁ i₂, (rep i₁).val⁻¹ * (rep i₂).val ∈ K → i₁ = i₂)
    (hsurj : ∀ k : K, ∃ i, (rep i).val⁻¹ * (k.val * t) ∈ K) :
    (∑ s : Sheets K t, iwasawaPhi B K hiw χ ((Quotient.out s).val * t)) =
      ∑ i : I, χ (rep i) := by
  choose k₁ k₂ hk using hmem
  let toSheet (i : I) : Sheets K t := QuotientGroup.mk (k₁ i)
  have hbij : Function.Bijective toSheet := by
    constructor
    · intro i₁ i₂ h
      have hrel : (k₁ i₁)⁻¹ * (k₁ i₂) ∈ overlap K t := QuotientGroup.eq.mp h
      rw [mem_overlap] at hrel
      apply hinj
      have heq : (rep i₁).val⁻¹ * (rep i₂).val =
          (k₂ i₁).val⁻¹ * (t⁻¹ * ((k₁ i₁)⁻¹.val * (k₁ i₂).val) * t) * (k₂ i₂).val := by
        rw [hk i₁, hk i₂]
        simp [mul_assoc]
      rw [heq]
      exact K.mul_mem (K.mul_mem (K.inv_mem (k₂ i₁).property) hrel) (k₂ i₂).property
    · intro s
      obtain ⟨i, hi⟩ := hsurj (Quotient.out s)
      refine ⟨i, ?_⟩
      change QuotientGroup.mk (k₁ i) = s
      rw [← Quotient.out_eq' s, QuotientGroup.eq, mem_overlap]
      change t⁻¹ * ((k₁ i)⁻¹.val * (Quotient.out s).val) * t ∈ K
      have heq : t⁻¹ * ((k₁ i)⁻¹.val * (Quotient.out s).val) * t =
          (k₂ i).val * ((rep i).val⁻¹ * ((Quotient.out s).val * t)) := by
        rw [hk i]
        simp [mul_assoc]
      rw [heq]
      exact K.mul_mem (k₂ i).property hi
  let e : I ≃ Sheets K t := Equiv.ofBijective toSheet hbij
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrel : (Quotient.out (e i))⁻¹ * (k₁ i) ∈ overlap K t :=
    QuotientGroup.eq.mp (Quotient.out_eq' (e i))
  rw [mem_overlap] at hrel
  let k' : K := ⟨t⁻¹ * ((Quotient.out (e i))⁻¹.val * (k₁ i).val) * t, hrel⟩
  have heq : (Quotient.out (e i)).val * t = (rep i).val * ((k₂ i)⁻¹ * k'⁻¹).val := by
    change (Quotient.out (e i)).val * t = (rep i).val * ((k₂ i).val⁻¹ * k'.val⁻¹)
    rw [hk i]
    dsimp only [k']
    simp [mul_assoc]
  rw [heq, iwasawaPhi_eq_of_decomp B K hiw χ hχK]

variable (w : Prime)

/-! ### 1. Local Standard Hecke Elements & `GSp₄` Specialization -/

/-- The three standard local Hecke elements at a finite place `w`. -/
def localHecke (j : Fin 3) : GSp (LocalField w) :=
  let ϖ := localPi w
  ![diagonalSimilitude (fun _ => ϖ) (ϖ ^ 2) (fun _ => by simp [pow_two]),
    diagonalSimilitude (Sum.elim (fun _ => 1) (fun _ => ϖ)) ϖ (fun _ => by simp),
    diagonalSimilitude (Sum.elim ![1, ϖ] ![ϖ ^ 2, ϖ]) (ϖ ^ 2)
      (by intro k; fin_cases k <;> simp [pow_two])] j

/-- Specialization of `iwasawa_hecke_sum_of_reps` to `GSp₄(ℚ_w)`. -/
theorem hecke_sum_of_reps {I : Type} [Fintype I] (α₁ α₂ β : ℂˣ)
    (t : GSp (LocalField w)) [Fintype (Sheets (localK w) t)]
    (rep : I → localB w)
    (hmem : ∀ i, ∃ k₁ k₂ : localK w, (rep i).val = k₁.val * t * k₂.val)
    (hinj : ∀ i₁ i₂, (rep i₁).val⁻¹ * (rep i₂).val ∈ localK w → i₁ = i₂)
    (hsurj : ∀ k : localK w, ∃ i, (rep i).val⁻¹ * (k.val * t) ∈ localK w) :
    (∑ s : Sheets (localK w) t, phi w α₁ α₂ β ((Quotient.out s).val * t)) =
      ∑ i : I, borelChar w α₁ α₂ β (rep i) :=
  iwasawa_hecke_sum_of_reps (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β)
    (borelChar_eq_one_of_mem_localK w α₁ α₂ β) t rep hmem hinj hsurj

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

/-! ### 6. General-Rank `GL_n(ℚ_w)` Grassmannian/HNF Cosets and Exact Satake Eigenvalues -/

section GeneralRankCosets

/-- Diagonal matrix in `GL_n(ℚ_w)` with entries `d : Fin n → (LocalField w)ˣ`. -/
def glDiag {n : ℕ} (d : Fin n → (LocalField w)ˣ) : GL (Fin n) (LocalField w) where
  val := Matrix.diagonal fun i => (d i).val
  inv := Matrix.diagonal fun i => (d i).inv
  val_inv := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal, Matrix.one_apply]
    · simp [Matrix.diagonal, Matrix.one_apply, h]
  inv_val := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal, Matrix.one_apply]
    · simp [Matrix.diagonal, Matrix.one_apply, h]

/-- The `j`-th fundamental spherical Hecke element `t_j = diag(ϖ, ..., ϖ, 1, ..., 1)` in
`GL_n(ℚ_w)` (`j` copies of `ϖ`, `n - j` copies of `1`). -/
def glHecke (n j : ℕ) : GL (Fin n) (LocalField w) :=
  glDiag w (fun i => if i.val < j then localPi w else 1)

/-- Cardinality-`j` subsets of `Fin n`. -/
abbrev SubsetCard (n j : ℕ) := {I : Finset (Fin n) // I.card = j}

/-- Strictly upper off-diagonal Schubert slots `(r, s)` with `r < s`, `r ∈ I`, `s ∉ I`. -/
abbrev UpperSlot {n : ℕ} (I : Finset (Fin n)) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I}

/-- Explicit upper-triangular HNF coset representative `b(I, u) = (I + N(u)) D_I ∈ B_n(ℚ_w)`.
Because `N(u)` is supported only on `I × Iᶜ`, `N(u)² = 0` identically. -/
def hnfRep {n j : ℕ} (I : SubsetCard n j) (u : UpperSlot I.val → ResField w) : glB w n :=
  let ϖ := (localPi w).val
  let ϖi := (localPi w).inv
  let M : Matrix (Fin n) (Fin n) (LocalField w) :=
    Matrix.of fun r s =>
      if r = s then (if r ∈ I.val then ϖ else 1)
      else if h : r < s ∧ r ∈ I.val ∧ s ∉ I.val then (resLift w (u ⟨(r, s), h⟩)).val
      else 0
  let Minv : Matrix (Fin n) (Fin n) (LocalField w) :=
    Matrix.of fun r s =>
      if r = s then (if r ∈ I.val then ϖi else 1)
      else if h : r < s ∧ r ∈ I.val ∧ s ∉ I.val then -(ϖi * (resLift w (u ⟨(r, s), h⟩)).val)
      else 0
  have hMM : M * Minv = 1 := by
    apply Matrix.ext; intro r s
    rw [Matrix.mul_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Finset.sum_eq_single r]
      · dsimp [M, Minv]
        by_cases hr : r ∈ I.val
        · simp [hr, ϖ, ϖi, Matrix.one_apply, mul_inv_cancel₀ (localPi w).ne_zero]
        · simp [hr, Matrix.one_apply]
      · intro k _ hkr
        dsimp [M, Minv]
        by_cases h1 : r < k ∧ r ∈ I.val ∧ k ∉ I.val
        · have h2 : ¬(k < r ∧ k ∈ I.val ∧ r ∉ I.val) := fun h => lt_asymm h1.1 h.1
          simp [hkr.symm, hkr, h1, h2]
        · simp [hkr.symm, h1]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    · rw [Matrix.one_apply_ne hrs]
      have hterm : ∀ k : Fin n, M r k * Minv k s =
          (if k = r then M r r * Minv r s else 0) +
          (if k = s then M r s * Minv s s else 0) := fun k => by
        by_cases hkr : k = r
        · subst hkr; simp [hrs]
        · by_cases hks : k = s
          · subst hks; simp [Ne.symm hrs]
          · simp only [hkr, hks, ↓reduceIte, add_zero]
            dsimp [M, Minv]
            simp only [Ne.symm hkr, hks, ↓reduceIte]
            split_ifs with h1 h2
            · exact absurd h2.2.1 h1.2.2
            · ring
            · ring
            · ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ r), if_pos (Finset.mem_univ s)]
      by_cases h : r < s ∧ r ∈ I.val ∧ s ∉ I.val
      · have hr := h.2.1; have hs := h.2.2
        dsimp [M, Minv]
        simp only [↓reduceIte, hrs, dif_pos h]
        simp only [hr, hs, ↓reduceIte, mul_one]
        have : ϖ * -(ϖi * (resLift w (u ⟨(r, s), h⟩)).val) = -(ϖ * ϖi) * (resLift w (u ⟨(r, s), h⟩)).val := by ring
        rw [this]
        have h1 : ϖ * ϖi = 1 := (localPi w).val_inv
        rw [h1]; ring
      · dsimp [M, Minv]; simp [hrs, h]
  have hMinvM : Minv * M = 1 := by
    apply Matrix.ext; intro r s
    rw [Matrix.mul_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Finset.sum_eq_single r]
      · dsimp [M, Minv]
        by_cases hr : r ∈ I.val
        · simp [hr, ϖ, ϖi, Matrix.one_apply, inv_mul_cancel₀ (localPi w).ne_zero]
        · simp [hr, Matrix.one_apply]
      · intro k _ hkr
        dsimp [M, Minv]
        by_cases h1 : r < k ∧ r ∈ I.val ∧ k ∉ I.val
        · have h2 : ¬(k < r ∧ k ∈ I.val ∧ r ∉ I.val) := fun h => lt_asymm h1.1 h.1
          simp [hkr.symm, hkr, h1, h2]
        · simp [hkr.symm, h1]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    · rw [Matrix.one_apply_ne hrs]
      have hterm : ∀ k : Fin n, Minv r k * M k s =
          (if k = r then Minv r r * M r s else 0) +
          (if k = s then Minv r s * M s s else 0) := fun k => by
        by_cases hkr : k = r
        · subst hkr; simp [hrs]
        · by_cases hks : k = s
          · subst hks; simp [Ne.symm hrs]
          · simp only [hkr, hks, ↓reduceIte, add_zero]
            dsimp [M, Minv]
            simp only [Ne.symm hkr, hks, ↓reduceIte]
            split_ifs with h1 h2
            · exact absurd h2.2.1 h1.2.2
            · ring
            · ring
            · ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ r), if_pos (Finset.mem_univ s)]
      by_cases h : r < s ∧ r ∈ I.val ∧ s ∉ I.val
      · have hr := h.2.1; have hs := h.2.2
        dsimp [M, Minv]
        simp only [↓reduceIte, hrs, dif_pos h]
        simp only [hr, hs, ↓reduceIte, mul_one]
        ring
      · dsimp [M, Minv]; simp [hrs, h]
  ⟨⟨M, Minv, hMM, hMinvM⟩, fun i k hki => by
    dsimp [M]
    have hne : i ≠ k := ne_of_gt hki
    have hnot : ¬(i < k ∧ i ∈ I.val ∧ k ∉ I.val) := fun h => lt_asymm hki h.1
    simp [hne, hnot]⟩

private theorem hnfRep_val_apply {n j : ℕ} (I : SubsetCard n j)
    (u : UpperSlot I.val → ResField w) (r s : Fin n) :
    (hnfRep w I u).val.val r s =
      if r = s then (if r ∈ I.val then (localPi w).val else 1)
      else if h : r < s ∧ r ∈ I.val ∧ s ∉ I.val then (resLift w (u ⟨(r, s), h⟩)).val
      else 0 := rfl

private theorem hnfRep_inv_apply {n j : ℕ} (I : SubsetCard n j)
    (u : UpperSlot I.val → ResField w) (r s : Fin n) :
    (hnfRep w I u).val.inv r s =
      if r = s then (if r ∈ I.val then (localPi w).inv else 1)
      else if h : r < s ∧ r ∈ I.val ∧ s ∉ I.val then -((localPi w).inv * (resLift w (u ⟨(r, s), h⟩)).val)
      else 0 := rfl

theorem hnfRep_mem {n j : ℕ} (hj : j ≤ n) (I : SubsetCard n j)
    (u : UpperSlot I.val → ResField w) :
    ∃ k₁ k₂ : glK w n, (hnfRep w I u).val = k₁.val * glHecke w n j * k₂.val := by
  -- Factor `hnfRep w I u = U * D_I` with `U ∈ glK w n` unipotent and `D_I = P_σ * t_j * P_σ⁻¹`.
  let Umat : Matrix (Fin n) (Fin n) (LocalField w) :=
    Matrix.of fun r s =>
      if r = s then 1
      else if h : r < s ∧ r ∈ I.val ∧ s ∉ I.val then (resLift w (u ⟨(r, s), h⟩)).val
      else 0
  let Uinv : Matrix (Fin n) (Fin n) (LocalField w) :=
    Matrix.of fun r s =>
      if r = s then 1
      else if h : r < s ∧ r ∈ I.val ∧ s ∉ I.val then -(resLift w (u ⟨(r, s), h⟩)).val
      else 0
  have hUU : Umat * Uinv = 1 := by
    ext r s; rw [Matrix.mul_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Finset.sum_eq_single r]
      · simp [Umat, Uinv, Matrix.one_apply]
      · intro k _ hkr
        dsimp [Umat, Uinv]
        by_cases h1 : r < k ∧ r ∈ I.val ∧ k ∉ I.val
        · have h2 : ¬(k < r ∧ k ∈ I.val ∧ r ∉ I.val) := fun h => lt_asymm h1.1 h.1
          simp [hkr.symm, hkr, h1, h2]
        · simp [hkr.symm, h1]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    · rw [Matrix.one_apply_ne hrs]
      have hterm : ∀ k : Fin n, Umat r k * Uinv k s =
          (if k = r then Umat r r * Uinv r s else 0) +
          (if k = s then Umat r s * Uinv s s else 0) := fun k => by
        by_cases hkr : k = r
        · subst hkr; simp [hrs]
        · by_cases hks : k = s
          · subst hks; simp [Ne.symm hrs]
          · simp only [hkr, hks, ↓reduceIte, add_zero]
            dsimp [Umat, Uinv]; simp only [Ne.symm hkr, hks, ↓reduceIte]
            split_ifs with h1 h2
            · exact absurd h2.2.1 h1.2.2
            · ring
            · ring
            · ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ r), if_pos (Finset.mem_univ s)]
      by_cases h : r < s ∧ r ∈ I.val ∧ s ∉ I.val <;> simp [Umat, Uinv, hrs, h]
  have hUinvU : Uinv * Umat = 1 := by
    ext r s; rw [Matrix.mul_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Finset.sum_eq_single r]
      · simp [Umat, Uinv, Matrix.one_apply]
      · intro k _ hkr
        dsimp [Umat, Uinv]
        by_cases h1 : r < k ∧ r ∈ I.val ∧ k ∉ I.val
        · have h2 : ¬(k < r ∧ k ∈ I.val ∧ r ∉ I.val) := fun h => lt_asymm h1.1 h.1
          simp [hkr.symm, hkr, h1, h2]
        · simp [hkr.symm, h1]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    · rw [Matrix.one_apply_ne hrs]
      have hterm : ∀ k : Fin n, Uinv r k * Umat k s =
          (if k = r then Uinv r r * Umat r s else 0) +
          (if k = s then Uinv r s * Umat s s else 0) := fun k => by
        by_cases hkr : k = r
        · subst hkr; simp [hrs]
        · by_cases hks : k = s
          · subst hks; simp [Ne.symm hrs]
          · simp only [hkr, hks, ↓reduceIte, add_zero]
            dsimp [Umat, Uinv]; simp only [Ne.symm hkr, hks, ↓reduceIte]
            split_ifs with h1 h2
            · exact absurd h2.2.1 h1.2.2
            · ring
            · ring
            · ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ r), if_pos (Finset.mem_univ s)]
      by_cases h : r < s ∧ r ∈ I.val ∧ s ∉ I.val <;> simp [Umat, Uinv, hrs, h]
  let U : glK w n := ⟨⟨Umat, Uinv, hUU, hUinvU⟩, by
    refine ⟨fun r s => ?_, fun r s => ?_⟩
    · dsimp [Umat]; split_ifs with h1 h2
      · exact (LocalInt w).one_mem
      · exact (resLift w _).property
      · exact (LocalInt w).zero_mem
    · dsimp [Uinv]; split_ifs with h1 h2
      · exact (LocalInt w).one_mem
      · exact neg_mem (resLift w _).property
      · exact (LocalInt w).zero_mem⟩
  -- Build a permutation `σ : Equiv.Perm (Fin n)` with `(σ i).val < j ↔ i ∈ I.val`.
  let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < j
  have hJ_card : J.card = j := by
    let f : Fin j → Fin n := fun m => ⟨m.val, lt_of_lt_of_le m.isLt hj⟩
    have heq : J = Finset.image f Finset.univ := by
      ext i; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [heq, Finset.card_image_of_injective (f := f) Finset.univ
        (fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard1 : Fintype.card {x : Fin n // x ∈ I.val} = Fintype.card {x : Fin n // x ∈ J} := by
    simp [I.property, hJ_card]
  have hcard2 : Fintype.card {x : Fin n // x ∉ I.val} = Fintype.card {x : Fin n // x ∉ J} := by
    have h1 : Fintype.card {x : Fin n // x ∉ I.val} = n - I.val.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have h2 : Fintype.card {x : Fin n // x ∉ J} = n - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [h1, h2, I.property, hJ_card]
  let e1 : {x : Fin n // x ∈ I.val} ≃ {x : Fin n // x ∈ J} := Fintype.equivOfCardEq hcard1
  let e2 : {x : Fin n // x ∉ I.val} ≃ {x : Fin n // x ∉ J} := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ I.val)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ J)))
  have hσ_mem : ∀ i : Fin n, (σ i).val < j ↔ i ∈ I.val := by
    intro i
    have hmemJ : σ i ∈ J ↔ i ∈ I.val := by
      dsimp [σ]
      by_cases hi : i ∈ I.val
      · simp [hi, (e1 ⟨i, hi⟩).property]
      · simp [hi, (e2 ⟨i, hi⟩).property]
    simpa [J] using hmemJ
  let P : glK w n := glPerm w σ
  refine ⟨U * P, P⁻¹, ?_⟩
  apply Units.ext; apply Matrix.ext; intro r s
  change (hnfRep w I u).val.val r s = ((U.val.val * P.val.val) * (glHecke w n j).val * P.val.inv) r s
  have hconj : (P.val.val * (glHecke w n j).val * P.val.inv) =
      (glDiag w (fun i => if i ∈ I.val then localPi w else 1)).val := by
    apply Matrix.ext; intro a b
    rw [Matrix.mul_apply]
    have hmid : ∀ k : Fin n, (P.val.val * (glHecke w n j).val) a k =
        if σ a = k then (if (σ a).val < j then (localPi w).val else 1) else 0 := by
      intro k
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
      · by_cases hk : σ a = k
        · subst hk; simp [P, glPerm, glHecke, glDiag, Matrix.diagonal]; split_ifs <;> rfl
        · simp [P, glPerm, glHecke, glDiag, Matrix.diagonal, hk]
      · intro m _ hm; simp [P, glPerm, Ne.symm hm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hmid]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases hab : a = b
      · subst hab
        simp [P, glPerm, glDiag, Matrix.diagonal, hσ_mem a]; split_ifs <;> rfl
      · have hne : σ.symm (σ a) ≠ b := by simpa using hab
        simp [P, glPerm, glDiag, Matrix.diagonal, hab, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P.val.val, hconj]
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · dsimp [hnfRep, U, Umat, glDiag]
    by_cases hrs : r = s
    · subst hrs; by_cases hr : r ∈ I.val <;> simp [hr, Matrix.diagonal]
    · by_cases h : r < s ∧ r ∈ I.val ∧ s ∉ I.val
      · simp [hrs, h, h.2.2, Matrix.diagonal]
      · simp [hrs, h, Matrix.diagonal]
  · intro k _ hks; simp [glDiag, Matrix.diagonal, hks]
  · intro hmem; exact (hmem (Finset.mem_univ s)).elim

theorem hnfRep_inj {n j : ℕ} (p₁ p₂ : Σ I : SubsetCard n j, UpperSlot I.val → ResField w)
    (hrel : (hnfRep w p₁.1 p₁.2).val⁻¹ * (hnfRep w p₂.1 p₂.2).val ∈ glK w n) :
    p₁ = p₂ := by
  rcases p₁ with ⟨I₁, u₁⟩
  rcases p₂ with ⟨I₂, u₂⟩
  have hI : I₁ = I₂ := by
    apply Subtype.ext; ext i
    have hdiag : ((hnfRep w I₁ u₁).val⁻¹ * (hnfRep w I₂ u₂).val).val i i =
        (hnfRep w I₁ u₁).val.inv i i * (hnfRep w I₂ u₂).val.val i i :=
      glB_mul_diag w (hnfRep w I₁ u₁)⁻¹ (hnfRep w I₂ u₂) i
    have hinv_diag : ((hnfRep w I₁ u₁).val⁻¹ * (hnfRep w I₂ u₂).val).inv i i =
        (hnfRep w I₂ u₂).val.inv i i * (hnfRep w I₁ u₁).val.val i i :=
      glB_mul_diag w (hnfRep w I₂ u₂)⁻¹ (hnfRep w I₁ u₁) i
    have h1 : (hnfRep w I₁ u₁).val.inv i i * (hnfRep w I₂ u₂).val.val i i ∈ LocalInt w :=
      hdiag ▸ hrel.1 i i
    have h2 : (hnfRep w I₂ u₂).val.inv i i * (hnfRep w I₁ u₁).val.val i i ∈ LocalInt w :=
      hinv_diag ▸ hrel.2 i i
    rw [hnfRep_inv_apply, hnfRep_val_apply] at h1 h2
    simp only [↓reduceIte] at h1 h2
    constructor
    · intro hi1
      by_contra hi2
      simp only [hi1, hi2, ↓reduceIte, mul_one] at h1
      exact not_localPi_inv_mem w h1
    · intro hi2
      by_contra hi1
      simp only [hi1, hi2, ↓reduceIte, mul_one] at h2
      exact not_localPi_inv_mem w h2
  subst hI
  have hu : u₁ = u₂ := by
    funext ⟨⟨r, s⟩, h⟩
    have hrs : r ≠ s := ne_of_lt h.1
    have hentry := hrel.1 r s
    change ((hnfRep w I₁ u₁).val.inv * (hnfRep w I₁ u₂).val.val) r s ∈ LocalInt w at hentry
    rw [Matrix.mul_apply] at hentry
    have hterm : ∀ k : Fin n, (hnfRep w I₁ u₁).val.inv r k * (hnfRep w I₁ u₂).val.val k s =
        (if k = r then (hnfRep w I₁ u₁).val.inv r r * (hnfRep w I₁ u₂).val.val r s else 0) +
        (if k = s then (hnfRep w I₁ u₁).val.inv r s * (hnfRep w I₁ u₂).val.val s s else 0) := fun k => by
      by_cases hkr : k = r
      · subst hkr; simp [hrs]
      · by_cases hks : k = s
        · subst hks; simp [Ne.symm hrs]
        · simp only [hkr, hks, ↓reduceIte, add_zero]
          rw [hnfRep_inv_apply, hnfRep_val_apply]
          simp only [Ne.symm hkr, hks, ↓reduceIte]
          split_ifs with h1 h2
          · exact absurd h2.2.1 h1.2.2
          · ring
          · ring
          · ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ r), if_pos (Finset.mem_univ s)] at hentry
    rw [hnfRep_inv_apply, hnfRep_val_apply, hnfRep_inv_apply, hnfRep_val_apply] at hentry
    simp only [↓reduceIte, hrs, h, h.2.1, h.2.2, mul_one] at hentry
    have hsub : ((resLift w (u₂ ⟨(r, s), h⟩)).val - (resLift w (u₁ ⟨(r, s), h⟩)).val) /
        (localPi w).val ∈ LocalInt w := by
      have heq : ((resLift w (u₂ ⟨(r, s), h⟩)).val - (resLift w (u₁ ⟨(r, s), h⟩)).val) /
          (localPi w).val =
          (localPi w).inv * (resLift w (u₂ ⟨(r, s), h⟩)).val +
            -((localPi w).inv * (resLift w (u₁ ⟨(r, s), h⟩)).val) := by
        rw [div_eq_mul_inv, show (localPi w).val⁻¹ = (localPi w).inv from rfl]; ring
      rw [heq]; exact hentry
    have hmk := (resMk_eq_iff w (resLift w (u₂ ⟨(r, s), h⟩)) (resLift w (u₁ ⟨(r, s), h⟩))).mpr hsub
    rw [resMk_resLift, resMk_resLift] at hmk
    exact hmk.symm
  subst hu; rfl

/-- An upper-triangular matrix over `LocalInt w` with `1`s on the diagonal lies in `glK w n`. -/
private theorem unipotent_mem_glK {n : ℕ} (M : glB w n)
    (hdiag : ∀ i : Fin n, M.val.val i i = 1) (hint : ∀ i j, M.val.val i j ∈ LocalInt w) :
    M.val ∈ glK w n := by
  refine ⟨hint, fun i j => ?_⟩
  by_cases hji : j < i
  · have h0 : M.val.inv i j = 0 := ((glB w n).inv_mem M.property) i j hji
    rw [h0]; exact (LocalInt w).zero_mem
  · have hij : i ≤ j := not_lt.mp hji
    -- Strong induction on `j.val - i.val`.
    have haux : ∀ d (a b : Fin n), a ≤ b → b.val - a.val = d → M.val.inv a b ∈ LocalInt w := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a b hab hd
        by_cases hEq : a = b
        · subst hEq
          have h1 := glB_mul_diag w M M⁻¹ a
          rw [mul_inv_cancel] at h1
          have hinv1 : M.val.inv a a = 1 := by
            have := h1.symm
            rw [hdiag a, one_mul] at this
            simpa using this
          rw [hinv1]; exact (LocalInt w).one_mem
        · have halt : a < b := lt_of_le_of_ne hab hEq
          have h0 := congrFun (congrFun M.val.val_inv a) b
          rw [Matrix.one_apply_ne hEq, Matrix.mul_apply] at h0
          have hsplit : M.val.inv a b =
              -(∑ k ∈ Finset.univ.erase a, M.val.val a k * M.val.inv k b) := by
            have := Finset.add_sum_erase Finset.univ (fun k => M.val.val a k * M.val.inv k b)
              (Finset.mem_univ a)
            rw [hdiag a, one_mul, h0] at this
            exact eq_neg_of_add_eq_zero_left this
          rw [hsplit]
          apply (LocalInt w).neg_mem
          apply (LocalInt w).sum_mem
          intro k hk
          have hka : k ≠ a := (Finset.mem_erase.mp hk).1
          by_cases hlt : k < a
          · rw [M.property a k hlt, zero_mul]; exact (LocalInt w).zero_mem
          · have hak : a < k := lt_of_le_of_ne (not_lt.mp hlt) hka.symm
            by_cases hkb : b < k
            · have hz : M.val.inv k b = 0 := ((glB w n).inv_mem M.property) k b hkb
              rw [hz, mul_zero]; exact (LocalInt w).zero_mem
            · have hle : k ≤ b := not_lt.mp hkb
              have hdist : b.val - k.val < d := by omega
              exact mul_mem (hint a k) (ih (b.val - k.val) hdist k b hle rfl)
    exact haux (j.val - i.val) i j hij rfl

theorem hnfRep_surj {n j : ℕ} (hj : j ≤ n) (k : glK w n) :
    ∃ p : Σ I : SubsetCard n j, UpperSlot I.val → ResField w,
      (hnfRep w p.1 p.2).val⁻¹ * (k.val * glHecke w n j) ∈ glK w n := by
  -- Step 1: Iwasawa decompose `k * t_j = b₀ * k₀`.
  obtain ⟨b₀, k₀, hkt⟩ := iwasawaGL w n (k.val * glHecke w n j)
  -- `b₀` and `ϖ • b₀⁻¹` both have entries in `LocalInt w`.
  have hb₀_int : ∀ r s, b₀.val.val r s ∈ LocalInt w := by
    have heq : b₀.val = k.val * glHecke w n j * k₀.val⁻¹ := by
      rw [hkt]; simp [mul_assoc]
    intro r s
    have hkt_int : ∀ a b, (k.val.val * (glHecke w n j).val) a b ∈ LocalInt w := fun a b => by
      rw [Matrix.mul_apply]
      exact (LocalInt w).sum_mem fun m _ => mul_mem (k.property.1 a m) (by
        by_cases hmb : m = b
        · subst hmb
          simp only [glHecke, glDiag, Matrix.diagonal_apply_eq]
          split_ifs
          · exact localPi_mem_int w
          · exact (LocalInt w).one_mem
        · simp only [glHecke, glDiag, Matrix.diagonal_apply_ne _ hmb]
          exact (LocalInt w).zero_mem)
    rw [heq]
    change ((k.val.val * (glHecke w n j).val) * k₀.val.inv) r s ∈ LocalInt w
    rw [Matrix.mul_apply]
    exact (LocalInt w).sum_mem fun m _ => mul_mem (hkt_int r m) (k₀.property.2 m s)
  have hpi_b₀_inv_int : ∀ r s, (localPi w).val * b₀.val.inv r s ∈ LocalInt w := by
    have heq : b₀.val⁻¹ = k₀.val * (glHecke w n j)⁻¹ * k.val⁻¹ := by
      have h1 : b₀.val = k.val * glHecke w n j * k₀.val⁻¹ := by rw [hkt]; simp [mul_assoc]
      rw [h1]; simp [mul_assoc]
    have hpi_tinv : ∀ a b, (localPi w).val * (glHecke w n j).inv a b ∈ LocalInt w := fun a b => by
      by_cases hab : a = b
      · subst hab
        simp only [glHecke, glDiag, Matrix.diagonal_apply_eq]
        split_ifs
        · change (localPi w).val * (localPi w).inv ∈ LocalInt w
          rw [(localPi w).val_inv]; exact (LocalInt w).one_mem
        · simp [localPi_mem_int w]
      · simp only [glHecke, glDiag, Matrix.diagonal_apply_ne _ hab, mul_zero]
        exact (LocalInt w).zero_mem
    intro r s
    have hinv_eq : b₀.val.inv = k₀.val.val * (glHecke w n j).inv * k.val.inv :=
      congrArg Units.val heq
    rw [hinv_eq, Matrix.mul_apply, Finset.mul_sum]
    apply (LocalInt w).sum_mem; intro m _
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    apply (LocalInt w).sum_mem; intro l _
    have hassoc : (localPi w).val * (k₀.val.val r l * (glHecke w n j).inv l m * k.val.inv m s) =
        k₀.val.val r l * ((localPi w).val * (glHecke w n j).inv l m) * k.val.inv m s := by ring
    rw [hassoc]
    exact mul_mem (mul_mem (k₀.property.1 r l) (hpi_tinv l m)) (k.property.2 m s)
  -- Step 2: Every diagonal entry of `b₀` has `ord ∈ {0, 1}`, and the sum of orders is `j`.
  have hord_bounds : ∀ i : Fin n, ord w (b₀.val.val i i) = 0 ∨ ord w (b₀.val.val i i) = 1 := by
    intro i
    have hne := glB_diag_ne_zero w b₀ i
    have ho0 : 0 ≤ ord w (b₀.val.val i i) := (mem_int_iff_ord_nonneg w hne).mp (hb₀_int i i)
    have hprod : b₀.val.val i i * b₀.val.inv i i = 1 := by
      have h := glB_mul_diag w b₀ b₀⁻¹ i; rw [mul_inv_cancel] at h; simpa using h.symm
    have hinv_eq : b₀.val.inv i i = (b₀.val.val i i)⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hpi_mem := hpi_b₀_inv_int i i
    rw [hinv_eq] at hpi_mem
    have hne2 : (localPi w).val * (b₀.val.val i i)⁻¹ ≠ 0 := mul_ne_zero (localPi w).ne_zero (inv_ne_zero hne)
    have ho1 : 0 ≤ ord w ((localPi w).val * (b₀.val.val i i)⁻¹) := (mem_int_iff_ord_nonneg w hne2).mp hpi_mem
    rw [ord_mul w (localPi w).ne_zero (inv_ne_zero hne), ord_localPi, ord_inv w hne] at ho1
    omega
  have hdet_ord : ∑ i : Fin n, ord w (b₀.val.val i i) = (j : ℤ) := by
    have hdet_b₀ : b₀.val.val.det = ∏ i : Fin n, b₀.val.val i i :=
      Matrix.det_of_upperTriangular fun i l hli => b₀.property i l hli
    have hdet_eq : b₀.val.val.det = k.val.val.det * (glHecke w n j).val.det * k₀.val.inv.det := by
      have h1 : b₀.val = k.val * glHecke w n j * k₀.val⁻¹ := by rw [hkt]; simp [mul_assoc]
      have h2 : b₀.val.val = k.val.val * (glHecke w n j).val * k₀.val.inv := congrArg Units.val h1
      rw [h2, Matrix.det_mul, Matrix.det_mul]
    have hdet_k_ord : ∀ u : glK w n, ord w u.val.val.det = 0 := fun u => by
      have h1 : u.val.val.det ∈ LocalInt w :=
        Matrix.det_apply' u.val.val ▸ (LocalInt w).sum_mem fun σ _ =>
          mul_mem (by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              simp [h, (LocalInt w).one_mem, (LocalInt w).neg_mem])
            ((LocalInt w).prod_mem fun i _ => u.property.1 (σ i) i)
      have h2 : u.val.inv.det ∈ LocalInt w :=
        Matrix.det_apply' u.val.inv ▸ (LocalInt w).sum_mem fun σ _ =>
          mul_mem (by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              simp [h, (LocalInt w).one_mem, (LocalInt w).neg_mem])
            ((LocalInt w).prod_mem fun i _ => u.property.2 (σ i) i)
      have hprod : u.val.val.det * u.val.inv.det = 1 := by
        rw [← Matrix.det_mul, u.val.val_inv, Matrix.det_one]
      have hne : u.val.val.det ≠ 0 := left_ne_zero_of_mul_eq_one hprod
      have hinv : u.val.inv.det = u.val.val.det⁻¹ := eq_inv_of_mul_eq_one_right hprod
      have ho1 : 0 ≤ ord w u.val.val.det := (mem_int_iff_ord_nonneg w hne).mp h1
      have ho2 : 0 ≤ ord w u.val.val.det⁻¹ := (mem_int_iff_ord_nonneg w (inv_ne_zero hne)).mp (hinv ▸ h2)
      rw [ord_inv w hne] at ho2; omega
    have hdet_t : (glHecke w n j).val.det = (localPi w).val ^ j := by
      dsimp [glHecke, glDiag]
      rw [Matrix.det_diagonal]
      have hcard : (Finset.univ.filter fun i : Fin n => i.val < j).card = j := by
        let f : Fin j → Fin n := fun m => ⟨m.val, lt_of_lt_of_le m.isLt hj⟩
        have heq : Finset.univ.filter (fun i : Fin n => i.val < j) =
            Finset.image f Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.isLt⟩
        rw [heq, Finset.card_image_of_injective (f := f) Finset.univ
            (fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)),
          Finset.card_univ, Fintype.card_fin]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.val < j)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j),
          (if i.val < j then localPi w else (1 : (LocalField w)ˣ)).val) = (localPi w).val ^ j := by
        have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j),
            (if i.val < j then localPi w else (1 : (LocalField w)ˣ)).val) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), (localPi w).val :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        rw [hcongr, Finset.prod_const, hcard]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < j),
          (if i.val < j then localPi w else (1 : (LocalField w)ˣ)).val) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    have hord_prod : ord w (∏ i : Fin n, b₀.val.val i i) = ∑ i : Fin n, ord w (b₀.val.val i i) := by
      have haux : ∀ s : Finset (Fin n), ord w (∏ i ∈ s, b₀.val.val i i) = ∑ i ∈ s, ord w (b₀.val.val i i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [ord_one]
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            ord_mul w (glB_diag_ne_zero w b₀ a)
              (Finset.prod_ne_zero_iff.mpr fun i _ => glB_diag_ne_zero w b₀ i), ih]
      exact haux Finset.univ
    have hne_k : k.val.val.det ≠ 0 := by
      intro h0; have := Matrix.det_mul k.val.val k.val.inv
      rw [k.val.val_inv, Matrix.det_one, h0, zero_mul] at this; exact one_ne_zero this
    have hne_k0 : k₀.val.inv.det ≠ 0 := by
      intro h0; have := Matrix.det_mul k₀.val.inv k₀.val.val
      rw [k₀.val.inv_val, Matrix.det_one, h0, zero_mul] at this; exact one_ne_zero this
    have hne_t : (glHecke w n j).val.det ≠ 0 := by rw [hdet_t]; exact pow_ne_zero j (localPi w).ne_zero
    rw [← hord_prod, ← hdet_b₀, hdet_eq, ord_mul w (mul_ne_zero hne_k hne_t) hne_k0,
      ord_mul w hne_k hne_t, hdet_k_ord k,
      show k₀.val.inv.det = (k₀⁻¹).val.val.det from rfl, hdet_k_ord k₀⁻¹,
      hdet_t, ← zpow_natCast, ord_zpow]
    omega
  let Ifin : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ord w (b₀.val.val i i) = 1
  have hIfin_card : Ifin.card = j := by
    have hsum : ∑ i : Fin n, ord w (b₀.val.val i i) = (Ifin.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => ord w (b₀.val.val i i) = 1)]
      have h1 : ∑ i ∈ Ifin, ord w (b₀.val.val i i) = (Ifin.card : ℤ) := by
        have hcongr : ∑ i ∈ Ifin, ord w (b₀.val.val i i) = ∑ _i ∈ Ifin, (1 : ℤ) :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ord w (b₀.val.val i i) = 1),
          ord w (b₀.val.val i i) = 0 :=
        Finset.sum_eq_zero fun i hi => (hord_bounds i).resolve_right (Finset.mem_filter.mp hi).2
      rw [h1, h2, add_zero]
    omega
  let I : SubsetCard n j := ⟨Ifin, hIfin_card⟩
  -- Step 3: Normalize diagonal of `b₀` to `ϖ` on `I` and `1` on `Iᶜ` via right multiplication by `k_d ∈ glK w n`.
  let d_unit : Fin n → (LocalField w)ˣ := fun i =>
    let x := b₀.val.val i i * (localPi w).val ^ (-ord w (b₀.val.val i i))
    Units.mk0 x (mul_ne_zero (glB_diag_ne_zero w b₀ i) (zpow_ne_zero _ (localPi w).ne_zero))
  have hd_mem : glDiag w d_unit ∈ glK w n := by
    refine ⟨fun r s => ?_, fun r s => ?_⟩
    · dsimp [glDiag]; by_cases h : r = s
      · subst h; simp only [Matrix.diagonal_apply_eq]
        exact (mul_localPi_zpow_unit w (glB_diag_ne_zero w b₀ r)).1
      · simp [Matrix.diagonal_apply_ne _ h, (LocalInt w).zero_mem]
    · dsimp [glDiag]; by_cases h : r = s
      · subst h; simp only [Matrix.diagonal_apply_eq]
        change ((d_unit r).val)⁻¹ ∈ LocalInt w
        exact (mul_localPi_zpow_unit w (glB_diag_ne_zero w b₀ r)).2
      · simp [Matrix.diagonal_apply_ne _ h, (LocalInt w).zero_mem]
  let k_d : glK w n := ⟨glDiag w d_unit, hd_mem⟩
  have hk_d_B : k_d.val ∈ glB w n := fun r s hsr => by
    dsimp [k_d, glDiag]; simp [Matrix.diagonal_apply_ne _ (ne_of_gt hsr)]
  let b : glB w n := b₀ * ⟨k_d.val, hk_d_B⟩⁻¹
  have hb_diag : ∀ i : Fin n, b.val.val i i = if i ∈ I.val then (localPi w).val else 1 := by
    intro i
    have h1 := glB_mul_diag w b₀ ⟨k_d.val, hk_d_B⟩⁻¹ i
    change b.val.val i i = b₀.val.val i i * k_d.val.inv i i at h1
    rw [h1]
    have hkd : k_d.val.inv i i = (b₀.val.val i i)⁻¹ * (localPi w).val ^ (ord w (b₀.val.val i i)) := by
      have hdi : k_d.val.inv i i = ((d_unit i).val)⁻¹ := by
        simp [k_d, glDiag]
      rw [hdi]
      dsimp [d_unit]
      rw [mul_inv, ← _root_.zpow_neg, neg_neg]
    rw [hkd, ← mul_assoc, mul_inv_cancel₀ (glB_diag_ne_zero w b₀ i), one_mul]
    by_cases hi : i ∈ I.val
    · have ho : ord w (b₀.val.val i i) = 1 := (Finset.mem_filter.mp hi).2
      simp [hi, ho]
    · have ho : ord w (b₀.val.val i i) = 0 := (hord_bounds i).resolve_right (by simpa [I, Ifin] using hi)
      simp [hi, ho]
  have hb_int : ∀ r s, b.val.val r s ∈ LocalInt w := fun r s => by
    change (b₀.val.val * k_d.val.inv) r s ∈ LocalInt w
    rw [Matrix.mul_apply]
    exact (LocalInt w).sum_mem fun m _ => mul_mem (hb₀_int r m) (k_d.property.2 m s)
  have hpi_b_inv_int : ∀ r s, (localPi w).val * b.val.inv r s ∈ LocalInt w := fun r s => by
    change (localPi w).val * (k_d.val.val * b₀.val.inv) r s ∈ LocalInt w
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact (LocalInt w).sum_mem fun m _ => by
      have : (localPi w).val * (k_d.val.val r m * b₀.val.inv m s) =
          k_d.val.val r m * ((localPi w).val * b₀.val.inv m s) := by ring
      rw [this]
      exact mul_mem (k_d.property.1 r m) (hpi_b₀_inv_int m s)
  -- Step 4: Define `u(r, s)` recursively on `s.val` for each fixed `r ∈ I.val`.
  let uFn (r : Fin n) : ℕ → ResField w :=
    WellFounded.fix Nat.lt_wfRel.wf fun sv ih =>
      if hsv : sv < n then
        let s : Fin n := ⟨sv, hsv⟩
        let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n => r < m ∧ m < s ∧ m ∉ I.val
        let sumVal : LocalField w :=
          ∑ m ∈ S.attach, (resLift w (ih m.val.val (Finset.mem_filter.mp m.property).2.2.1)).val *
            b.val.val m.val s
        have hsumInt : sumVal ∈ LocalInt w :=
          (LocalInt w).sum_mem fun m _ => mul_mem (resLift w _).property (hb_int m.val s)
        resMk w ⟨b.val.val r s - sumVal, (LocalInt w).sub_mem (hb_int r s) hsumInt⟩
      else 0
  have huFn_eq : ∀ (r s : Fin n),
      uFn r s.val = resMk w ⟨b.val.val r s -
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => r < m ∧ m < s ∧ m ∉ I.val),
          (resLift w (uFn r m.val)).val * b.val.val m s,
        (LocalInt w).sub_mem (hb_int r s) ((LocalInt w).sum_mem fun m _ =>
          mul_mem (resLift w _).property (hb_int m s))⟩ := by
    intro r s
    dsimp only [uFn]
    rw [WellFounded.fix_eq]
    rw [dif_pos s.isLt]
    congr 1; apply Subtype.ext; dsimp
    congr 1
    rw [← Finset.sum_attach (Finset.univ.filter fun m : Fin n => r < m ∧ m < s ∧ m ∉ I.val)]
  let u : UpperSlot I.val → ResField w := fun p => uFn p.val.1 p.val.2.val
  -- Step 5: Show `M := (hnfRep w I u)⁻¹ * b ∈ glK w n`.
  let M : glB w n := (hnfRep w I u)⁻¹ * b
  have hM_diag : ∀ i : Fin n, M.val.val i i = 1 := by
    intro i
    have h1 := glB_mul_diag w (hnfRep w I u)⁻¹ b i
    change M.val.val i i = (hnfRep w I u).val.inv i i * b.val.val i i at h1
    rw [h1, hb_diag i, hnfRep_inv_apply]
    by_cases hi : i ∈ I.val
    · simp [hi, (localPi w).inv_val]
    · simp [hi]
  -- Formula for `M.val.val r s` when `r ∈ I.val`.
  have hM_formula_notI : ∀ r s : Fin n, r ∉ I.val → M.val.val r s = b.val.val r s := by
    intro r s hr
    change ((hnfRep w I u).val.inv * b.val.val) r s = _
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [hnfRep_inv_apply]; simp [hr]
    · intro k _ hkr
      rw [hnfRep_inv_apply]
      have hnot : ¬(r < k ∧ r ∈ I.val ∧ k ∉ I.val) := fun h => hr h.2.1
      simp [Ne.symm hkr, hnot]
    · intro hmem; exact (hmem (Finset.mem_univ r)).elim
  have hM_formula_inI : ∀ r s : Fin n, r ∈ I.val →
      M.val.val r s = (localPi w).inv * (b.val.val r s -
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => r < m ∧ m ≤ s ∧ m ∉ I.val),
          (resLift w (uFn r m.val)).val * b.val.val m s) := by
    intro r s hr
    change ((hnfRep w I u).val.inv * b.val.val) r s = _
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hhead : (hnfRep w I u).val.inv r r * b.val.val r s = (localPi w).inv * b.val.val r s := by
      rw [hnfRep_inv_apply]; simp [hr]
    rw [hhead, mul_sub, sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    symm
    refine (Finset.sum_congr rfl fun m hm => ?_).trans
      (Finset.sum_subset (fun m hm => Finset.mem_erase.mpr
        ⟨ne_of_gt (Finset.mem_filter.mp hm).2.1, Finset.mem_univ m⟩) ?_)
    · have hmf := Finset.mem_filter.mp hm
      have hcond : r < m ∧ r ∈ I.val ∧ m ∉ I.val := ⟨hmf.2.1, hr, hmf.2.2.2⟩
      have hmr : r ≠ m := ne_of_lt hmf.2.1
      rw [hnfRep_inv_apply]
      dsimp only [u]
      simp only [hmr, ↓reduceIte, dif_pos hcond]
      ring
    · intro m hm hnot
      have hmr : m ≠ r := (Finset.mem_erase.mp hm).1
      rw [hnfRep_inv_apply]
      simp only [Ne.symm hmr, ↓reduceIte]
      split_ifs with h
      · have hms : s < m := by
          by_contra hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h.1, not_lt.mp hle, h.2.2⟩)
        rw [b.property m s hms, mul_zero]
      · simp
  -- Also `M * (ϖ • b⁻¹) = ϖ • (hnfRep w I u)⁻¹` has all entries in `LocalInt w`!
  have hM_pi_binv_int : ∀ r s : Fin n,
      (∑ m : Fin n, M.val.val r m * ((localPi w).val * b.val.inv m s)) ∈ LocalInt w := by
    intro r s
    have hsum : (∑ m : Fin n, M.val.val r m * ((localPi w).val * b.val.inv m s)) =
        (localPi w).val * (hnfRep w I u).val.inv r s := by
      have h1 : (∑ m : Fin n, M.val.val r m * ((localPi w).val * b.val.inv m s)) =
          (localPi w).val * (M.val.val * b.val.inv) r s := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hMb : M.val.val * b.val.inv = (hnfRep w I u).val.inv := by
        change ((hnfRep w I u).val.inv * b.val.val) * b.val.inv = _
        rw [Matrix.mul_assoc, b.val.val_inv, Matrix.mul_one]
      rw [h1, hMb]
    rw [hsum, hnfRep_inv_apply]
    split_ifs with h1 h2 h3
    · rw [(localPi w).val_inv]; exact (LocalInt w).one_mem
    · rw [mul_one]; exact localPi_mem_int w
    · have : (localPi w).val * -((localPi w).inv * (resLift w (u ⟨(r, s), h3⟩)).val) =
          -(resLift w (u ⟨(r, s), h3⟩)).val := by
        have hv : (localPi w).val * (localPi w).inv = 1 := (localPi w).val_inv
        calc (localPi w).val * -((localPi w).inv * (resLift w (u ⟨(r, s), h3⟩)).val)
            = -(((localPi w).val * (localPi w).inv) * (resLift w (u ⟨(r, s), h3⟩)).val) := by ring
          _ = -(resLift w (u ⟨(r, s), h3⟩)).val := by rw [hv, one_mul]
      rw [this]; exact neg_mem (resLift w _).property
    · rw [mul_zero]; exact (LocalInt w).zero_mem
  -- Prove `M.val.val r s ∈ LocalInt w` for all `r, s` by strong induction on `s.val`.
  have hM_int : ∀ r s : Fin n, M.val.val r s ∈ LocalInt w := by
    intro r
    have haux : ∀ sv (s : Fin n), s.val = sv → M.val.val r s ∈ LocalInt w := by
      intro sv
      induction sv using Nat.strong_induction_on with
      | _ sv ih =>
        intro s hs
        by_cases hr : r ∉ I.val
        · rw [hM_formula_notI r s hr]; exact hb_int r s
        · push_neg at hr
          by_cases hsr : s < r
          · rw [M.property r s hsr]; exact (LocalInt w).zero_mem
          · by_cases heq : r = s
            · subst heq; rw [hM_diag r]; exact (LocalInt w).one_mem
            · have hrs : r < s := lt_of_le_of_ne (not_lt.mp hsr) heq
              by_cases hsI : s ∉ I.val
              · -- Case `s ∉ I`: `uFn r s.val` cancels the numerator mod `ϖ`!
                rw [hM_formula_inI r s hr]
                let Slt := Finset.univ.filter (fun m : Fin n => r < m ∧ m < s ∧ m ∉ I.val)
                let Sle := Finset.univ.filter (fun m : Fin n => r < m ∧ m ≤ s ∧ m ∉ I.val)
                have hSle_eq : Sle = insert s Slt := by
                  ext m; simp only [Sle, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  constructor
                  · rintro ⟨h1, h2, h3⟩
                    rcases lt_or_eq_of_le h2 with hlt | rfl
                    · exact Or.inr ⟨h1, hlt, h3⟩
                    · exact Or.inl rfl
                  · rintro (rfl | ⟨h1, h2, h3⟩)
                    · exact ⟨hrs, le_rfl, hsI⟩
                    · exact ⟨h1, h2.le, h3⟩
                have hs_not_Slt : s ∉ Slt := by simp [Slt]
                have hsum_split : ∑ m ∈ Sle, (resLift w (uFn r m.val)).val * b.val.val m s =
                    (resLift w (uFn r s.val)).val +
                    ∑ m ∈ Slt, (resLift w (uFn r m.val)).val * b.val.val m s := by
                  rw [hSle_eq, Finset.sum_insert hs_not_Slt, hb_diag s, if_neg hsI, mul_one]
                change (localPi w).inv * (b.val.val r s - ∑ m ∈ Sle, _) ∈ LocalInt w
                rw [hsum_split]
                let numInt : LocalInt w :=
                  ⟨b.val.val r s - ∑ m ∈ Slt, (resLift w (uFn r m.val)).val * b.val.val m s,
                    (LocalInt w).sub_mem (hb_int r s) ((LocalInt w).sum_mem fun m _ =>
                      mul_mem (resLift w _).property (hb_int m s))⟩
                have hmk : resMk w numInt = resMk w (resLift w (uFn r s.val)) := by
                  rw [resMk_resLift, huFn_eq r s]
                have hdiv := (resMk_eq_iff w numInt (resLift w (uFn r s.val))).mp hmk
                have hrew : (localPi w).inv * (b.val.val r s - ((resLift w (uFn r s.val)).val +
                    ∑ m ∈ Slt, (resLift w (uFn r m.val)).val * b.val.val m s)) =
                    (numInt.val - (resLift w (uFn r s.val)).val) / (localPi w).val := by
                  dsimp [numInt]
                  rw [div_eq_mul_inv, show (localPi w).val⁻¹ = (localPi w).inv from rfl]
                  simp only [Units.inv_eq_val_inv]
                  ring
                rw [hrew]; exact hdiv
              · -- Case `s ∈ I`: use `M * (ϖ • b⁻¹) ∈ M_n(O_w)` and `(ϖ • b⁻¹)_{s,s} = 1`!
                push_neg at hsI
                have hbinv_diag : (localPi w).val * b.val.inv s s = 1 := by
                  have h1 := glB_mul_diag w b b⁻¹ s; rw [mul_inv_cancel] at h1
                  have h2 : (localPi w).val * b.val.inv s s = 1 := by
                    rw [hb_diag s, if_pos hsI] at h1; simpa using h1.symm
                  exact h2
                have htot := hM_pi_binv_int r s
                have hsplit := Finset.add_sum_erase Finset.univ
                  (fun m : Fin n => M.val.val r m * ((localPi w).val * b.val.inv m s))
                  (Finset.mem_univ s)
                rw [hbinv_diag, mul_one] at hsplit
                have heqM : M.val.val r s =
                    (∑ m : Fin n, M.val.val r m * ((localPi w).val * b.val.inv m s)) -
                    (∑ m ∈ Finset.univ.erase s, M.val.val r m * ((localPi w).val * b.val.inv m s)) :=
                  eq_sub_of_add_eq hsplit
                rw [heqM]
                refine (LocalInt w).sub_mem htot ((LocalInt w).sum_mem fun m hm => ?_)
                have hms_ne : m ≠ s := (Finset.mem_erase.mp hm).1
                by_cases hms : s < m
                · have hz : b.val.inv m s = 0 := ((glB w n).inv_mem b.property) m s hms
                  rw [hz, mul_zero, mul_zero]
                  exact (LocalInt w).zero_mem
                · have hmlt : m.val < sv := by
                    have hlt : m < s := lt_of_le_of_ne (not_lt.mp hms) hms_ne
                    exact hs ▸ hlt
                  exact mul_mem (ih m.val hmlt m rfl) (hpi_b_inv_int m s)
    exact fun s => haux s.val s rfl
  have hM_K : M.val ∈ glK w n := unipotent_mem_glK w M hM_diag hM_int
  refine ⟨⟨I, u⟩, ?_⟩
  have hfinal : (hnfRep w I u).val⁻¹ * (k.val * glHecke w n j) = M.val * (k_d.val * k₀.val) := by
    rw [hkt]
    change (hnfRep w I u).val⁻¹ * (b₀.val * k₀.val) = ((hnfRep w I u).val⁻¹ * (b₀.val * k_d.val⁻¹)) * (k_d.val * k₀.val)
    simp [mul_assoc]
  rw [hfinal]
  exact (glK w n).mul_mem hM_K ((glK w n).mul_mem k_d.property k₀.property)

/-- Exact inversion count identity for `UpperSlot I`:
`#{(r, s) : r < s, r ∈ I, s ∉ I} + C(j, 2) = ∑ r ∈ I, (n - 1 - r)`. -/
theorem card_upperSlot_add_choose {n : ℕ} (I : Finset (Fin n)) :
    Fintype.card (UpperSlot I) + Nat.choose I.card 2 = ∑ r ∈ I, (n - 1 - r.val) := by
  have hpart : ∀ r ∈ I,
      (Finset.univ.filter fun s : Fin n => r < s ∧ s ∉ I).card +
      (Finset.univ.filter fun s : Fin n => r < s ∧ s ∈ I).card = n - 1 - r.val := by
    intro r _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2)]
    have hunion : (Finset.univ.filter fun s : Fin n => r < s ∧ s ∉ I) ∪
        (Finset.univ.filter fun s : Fin n => r < s ∧ s ∈ I) =
        Finset.univ.filter fun s : Fin n => r < s := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hunion]
    have hbij : (Finset.univ.filter fun s : Fin n => r < s) =
        Finset.image (fun t : Fin (n - 1 - r.val) => (⟨r.val + 1 + t.val, by omega⟩ : Fin n)) Finset.univ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        refine ⟨⟨s.val - (r.val + 1), by omega⟩, Fin.ext ?_⟩
        dsimp; omega
      · rintro ⟨t, rfl⟩; change r.val < r.val + 1 + t.val; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.sum_congr rfl hpart
  rw [Finset.sum_add_distrib] at hsum
  have hcard1 : Fintype.card (UpperSlot I) =
      ∑ r ∈ I, (Finset.univ.filter fun s : Fin n => r < s ∧ s ∉ I).card := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I) =
        I.biUnion fun r => (Finset.univ.filter fun s : Fin n => r < s ∧ s ∉ I).map
          ⟨fun s => (r, s), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨r, s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨r, h2, s, ⟨h1, h3⟩, rfl⟩
      · rintro ⟨r', hr', s', ⟨h1, h3⟩, hEq⟩
        cases hEq
        exact ⟨h1, hr', h3⟩
    rw [hfilt, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => by rw [Finset.card_map]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hcard2 : Nat.choose I.card 2 =
      ∑ r ∈ I, (Finset.univ.filter fun s : Fin n => r < s ∧ s ∈ I).card := by
    let P_lt := I.offDiag.filter fun p : Fin n × Fin n => p.1 < p.2
    let P_gt := I.offDiag.filter fun p : Fin n × Fin n => p.2 < p.1
    have hdisj : Disjoint P_lt P_gt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hunion : P_lt ∪ P_gt = I.offDiag := by
      ext ⟨a, b⟩
      simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨⟨ha, hb, hne⟩, h⟩
        · exact Or.inr ⟨⟨ha, hb, hne⟩, h⟩
    have hswap : P_gt.card = P_lt.card := by
      refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p₁ _ p₂ _ h => Prod.swap_injective h) (fun p hp => ?_)
      · simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    have h2card : 2 * P_lt.card = I.card * (I.card - 1) := by
      have h1 : P_lt.card + P_gt.card = I.offDiag.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hswap, Finset.offDiag_card] at h1
      have hsub : I.card * I.card - I.card = I.card * (I.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hchoose : 2 * Nat.choose I.card 2 = I.card * (I.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self I.card).two_dvd
    have hPlt_eq : P_lt.card = ∑ r ∈ I, (Finset.univ.filter fun s : Fin n => r < s ∧ s ∈ I).card := by
      have hfilt : P_lt = I.biUnion fun r => (Finset.univ.filter fun s : Fin n => r < s ∧ s ∈ I).map
          ⟨fun s => (r, s), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨r, s⟩
        simp only [P_lt, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hr, hs, _⟩, hlt⟩; exact ⟨r, hr, s, ⟨hlt, hs⟩, rfl⟩
        · rintro ⟨r', hr', s', ⟨hlt, hs'⟩, hEq⟩
          cases hEq
          exact ⟨⟨hr', hs', ne_of_lt hlt⟩, hlt⟩
      rw [hfilt, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => by rw [Finset.card_map]
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    omega
  rw [hcard1, hcard2]
  exact hsum

/-- **Exact General-Rank `GL_n(ℚ_w)` Spherical Hecke Eigenvalue Theorem**:
For every `n : ℕ`, every `j ≤ n`, and any Satake parameters `α : Fin n → ℂˣ`, the Hecke
operator `t_j = diag(ϖ, ..., ϖ, 1, ..., 1)` acts on `phiGL w α` with exact eigenvalue
`q_w^{-C(j, 2)} · e_j(q_w^{n-1} α_0, ..., q_w^0 α_{n-1})`. -/
theorem glHecke_eigen (n j : ℕ) (hj : j ≤ n) (α : Fin n → ℂˣ)
    [Fintype (Sheets (glK w n) (glHecke w n j))] :
    (∑ s : Sheets (glK w n) (glHecke w n j),
        phiGL w α ((Quotient.out s).val * glHecke w n j)) =
      ((qNorm w : ℂ) ^ (Nat.choose j 2))⁻¹ *
        ∑ I : SubsetCard n j, ∏ r ∈ I.val, ((qNorm w : ℂ) ^ (n - 1 - r.val) * (α r : ℂ)) := by
  let rep : (Σ I : SubsetCard n j, UpperSlot I.val → ResField w) → glB w n :=
    fun p => hnfRep w p.1 p.2
  unfold phiGL
  rw [iwasawa_hecke_sum_of_reps (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α)
    (borelCharGL_eq_one_of_mem_K w α) (glHecke w n j) rep
    (fun p => hnfRep_mem w hj p.1 p.2) (hnfRep_inj w) (hnfRep_surj w hj)]
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hchar : ∀ u : UpperSlot I.val → ResField w,
      borelCharGL w α (hnfRep w I u) = ∏ r ∈ I.val, (α r : ℂ) := by
    intro u
    change (∏ r : Fin n, (α r : ℂ) ^ ord w ((hnfRep w I u).val.val r r)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I.val)]
    have h1 : (∏ r ∈ Finset.univ.filter (· ∈ I.val),
        (α r : ℂ) ^ ord w ((hnfRep w I u).val.val r r)) = ∏ r ∈ I.val, (α r : ℂ) := by
      have hfilt : Finset.univ.filter (· ∈ I.val) = I.val := by ext r; simp
      rw [hfilt]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [hnfRep_val_apply]; simp [hr, ord_localPi]
    have h2 : (∏ r ∈ Finset.univ.filter (· ∉ I.val),
        (α r : ℂ) ^ ord w ((hnfRep w I u).val.val r r)) = 1 :=
      Finset.prod_eq_one fun r hr => by
        have hnot : r ∉ I.val := (Finset.mem_filter.mp hr).2
        rw [hnfRep_val_apply]; simp [hnot, ord_one]
    rw [h1, h2, mul_one]
  simp_rw [rep, hchar]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_resField, nsmul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hq : (qNorm w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos w).ne'
  have hinv := card_upperSlot_add_choose I.val
  rw [I.property] at hinv
  have hpow : ((qNorm w : ℂ) ^ (Nat.choose j 2))⁻¹ * (qNorm w : ℂ) ^ (∑ r ∈ I.val, (n - 1 - r.val)) =
      (qNorm w : ℂ) ^ (Fintype.card (UpperSlot I.val)) := by
    rw [← hinv, pow_add, mul_comm ((qNorm w : ℂ) ^ Fintype.card (UpperSlot I.val)),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
  rw [← mul_assoc, hpow, Nat.cast_pow]

/-- Vieta's formula: the `(n - j)`-th coefficient of `∏ i : Fin n, (X - C (r i))` equals
`(-1)^j * ∑_{|I| = j} ∏_{i ∈ I} r i`. -/
theorem vieta_prod_X_sub_C {n : ℕ} (r : Fin n → ℂ) (j : ℕ) (hj : j ≤ n) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))).coeff (n - j) =
      (-1 : ℂ) ^ j * ∑ I : SubsetCard n j, ∏ i ∈ I.val, r i := by
  -- Prove for any `s : Finset (Fin n)` and `k ≤ s.card` by `Finset.induction_on`.
  have hgen : ∀ (s : Finset (Fin n)) (k : ℕ), k ≤ s.card →
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (s.card - k) =
        (-1 : ℂ) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, r i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; simp
    | @insert a s ha ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem ha] at hk
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hmul : ((Polynomial.X - Polynomial.C (r a)) * ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff
            (s.card + 1 - k) =
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (s.card + 1 - k - 1) *
            (if s.card + 1 - k = 0 then 0 else 1) -
          r a * (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (s.card + 1 - k) := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        congr 1
        cases hm : s.card + 1 - k with
        | zero => simp
        | succ m => simp [Polynomial.coeff_X_mul]
      cases k with
      | zero =>
        simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one,
          Nat.add_sub_cancel, pow_zero, one_mul] at hmul ⊢
        have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree ≤ s.card := by
          calc (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree
              ≤ ∑ i ∈ s, (Polynomial.X - Polynomial.C (r i)).natDegree := Polynomial.natDegree_prod_le _ _
            _ = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_sub_C _
            _ = s.card := by simp
        have hzero : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_succ_self _))
        rw [hmul, hzero, mul_zero, sub_zero]
        have h0 := ih 0 (Nat.zero_le _)
        simpa using h0
      | succ k =>
        rw [Finset.powersetCard_succ_insert ha]
        have hk_le : k ≤ s.card := by omega
        by_cases hfull : k + 1 = s.card + 1
        · have hks : k = s.card := by omega
          subst hks
          rw [Nat.sub_self, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
            Polynomial.coeff_C_mul, zero_sub]
          have hih := ih s.card le_rfl
          rw [Nat.sub_self] at hih
          rw [hih]
          have hempty : s.powersetCard (s.card + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self _)
          rw [hempty, Finset.empty_union, Finset.sum_image (by
            intro A hA B hB hEq
            have haA : a ∉ A := fun h => ha ((Finset.mem_powersetCard.mp hA).1 h)
            have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
            have := congrArg (fun t => t.erase a) hEq
            rwa [Finset.erase_insert haA, Finset.erase_insert haB] at this)]
          have hsum_ins : ∑ I ∈ s.powersetCard s.card, ∏ i ∈ insert a I, r i =
              r a * ∑ I ∈ s.powersetCard s.card, ∏ i ∈ I, r i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I hI => ?_
            exact Finset.prod_insert fun h => ha ((Finset.mem_powersetCard.mp hI).1 h)
          rw [hsum_ins, pow_succ]; ring
        · have hks : k + 1 ≤ s.card := by omega
          have hne0 : s.card + 1 - (k + 1) ≠ 0 := by omega
          have hsub1 : s.card + 1 - (k + 1) - 1 = s.card - (k + 1) := by omega
          have hsub2 : s.card + 1 - (k + 1) = s.card - k := by omega
          rw [hmul, if_neg hne0, mul_one, hsub1, hsub2, ih (k + 1) hks, ih k hk_le]
          have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
            rw [Finset.disjoint_left]
            intro A hA1 hA2
            rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
            exact ha ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self a B))
          rw [Finset.sum_union hdisj, Finset.sum_image (by
            intro A hA B hB hEq
            have haA : a ∉ A := fun h => ha ((Finset.mem_powersetCard.mp hA).1 h)
            have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
            have := congrArg (fun t => t.erase a) hEq
            rwa [Finset.erase_insert haA, Finset.erase_insert haB] at this)]
          have hsum_ins : ∑ I ∈ s.powersetCard k, ∏ i ∈ insert a I, r i =
              r a * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, r i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I hI => ?_
            exact Finset.prod_insert fun h => ha ((Finset.mem_powersetCard.mp hI).1 h)
          rw [hsum_ins, pow_succ]; ring
  have h := hgen Finset.univ j (by simpa using hj)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  congr 1
  let e : SubsetCard n j ≃ {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard j} :=
    { toFun := fun I => ⟨I.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.property⟩⟩
      invFun := fun I => ⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard j)]
  exact (Equiv.sum_comp e fun I => ∏ i ∈ I.val, r i).symm

/-- **Exact Simultaneous General-Rank Local Hecke Matching**:
Given ANY monic degree-`n` polynomial `P : Polynomial ℂ` with `P.eval 0 ≠ 0`, there exist
Satake parameters `α : Fin n → ℂˣ` such that `phiGL w α` is a simultaneous Hecke eigenfunction
for ALL `n + 1` fundamental Grassmannian operators `t_0, ..., t_n` with exact eigenvalues
`q_w^{-C(j, 2)} · (-1)^j · P.coeff (n - j)`. -/
theorem exists_glHecke_eigen_of_poly (n : ℕ) (P : Polynomial ℂ)
    (hmon : P.Monic) (hdeg : P.natDegree = n) (h0 : P.eval 0 ≠ 0) :
    ∃ α : Fin n → ℂˣ,
      (∀ (j : ℕ) (_hj : j ≤ n) [Fintype (Sheets (glK w n) (glHecke w n j))] (g : GL (Fin n) (LocalField w)),
        (∑ s : Sheets (glK w n) (glHecke w n j),
            phiGL w α (g * (Quotient.out s).val * glHecke w n j)) =
          (((qNorm w : ℂ) ^ (Nat.choose j 2))⁻¹ * ((-1 : ℂ) ^ j * P.coeff (n - j))) *
            phiGL w α g) ∧
      (∏ i : Fin n, (Polynomial.X - Polynomial.C ((qNorm w : ℂ) ^ (n - 1 - i.val) * (α i : ℂ)))) = P := by
  have hq : (qNorm w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos w).ne'
  obtain ⟨α, hα⟩ := exists_satake_params_gl n (qNorm w : ℂ) hq P hmon hdeg h0
  refine ⟨α, fun j hj _ g => ?_, hα⟩
  rw [phiGL_hecke_eigen w α (glHecke w n j) g, glHecke_eigen w n j hj α]
  congr 2
  have hv := vieta_prod_X_sub_C (fun i : Fin n => (qNorm w : ℂ) ^ (n - 1 - i.val) * (α i : ℂ)) j hj
  rw [hα] at hv
  rw [hv, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow, one_mul]

end GeneralRankCosets

end
end Foundations.NumberTheory.AbelianSurfaces.LocalHecke
