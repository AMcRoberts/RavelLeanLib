import Mathlib

/-!
# Stein certificate for "at most one eigenvalue outside the unit disk"

Certificate: real matrices `L, Lq` and diagonals `D, Dq` with
`P = Lᵀ diag D L`, `Q = P - Aᵀ P A = Lqᵀ diag Dq Lq`, `Dq > 0`, `Lq` injective,
and at most one negative entry of `D`.

* `form_eig`: an eigenvector `A w = z w` has `⟪w⟫_Q = (1 - |z|²) ⟪w⟫_P`.
* `form_neg_of_pair`: two independent eigenvectors with `|z₁|, |z₂| > 1` make the form of `P`
  negative on every nonzero combination (backward iteration: `⟪·⟫_P` strictly increases
  along `A⁻ᵏ w → 0`).
* `stein_no_two`: with one negative pivot, no two distinct eigenvalues lie outside the open
  unit disk, and none lies on the unit circle.
-/

open Matrix Complex Filter Topology

namespace PisotSpec

variable {n : ℕ}

/-- Quadratic form `w ↦ Re (w* M w)` of a real matrix on `ℂⁿ`. -/
noncomputable def form (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) : ℝ :=
  (star w ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ w)).re

lemma form_sub (M N : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    form (M - N) w = form M w - form N w := by
  simp [form, Matrix.map_sub, Matrix.sub_mulVec, dotProduct_sub]

lemma form_smul (M : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) (w : Fin n → ℂ) :
    form M (z • w) = Complex.normSq z * form M w := by
  simp only [form, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc]
  have hz : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  rw [hz, Complex.re_ofReal_mul]

lemma form_mulVec (M A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    form M ((A.map (algebraMap ℝ ℂ)) *ᵥ w) = form (Aᵀ * M * A) w := by
  simp only [form]
  congr 1
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 2
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 2
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma form_eig (P A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) (z : ℂ)
    (hw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    form (P - Aᵀ * P * A) w = (1 - Complex.normSq z) * form P w := by
  rw [form_sub, ← form_mulVec, hw, form_smul]; ring

lemma form_continuous (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (form M) := by
  unfold form
  apply Complex.continuous_re.comp
  apply Continuous.dotProduct
  · exact continuous_star
  · exact (Matrix.mulVecLin (M.map (algebraMap ℝ ℂ))).continuous_of_finiteDimensional

lemma form_zero (M : Matrix (Fin n) (Fin n) ℝ) : form M 0 = 0 := by simp [form]

/-- **Backward iteration.** Two eigenvectors with eigenvalues of modulus `> 1`, and `Q`
positive on nonzero vectors: every nonzero combination has negative `P`-form. -/
theorem form_neg_of_pair (P A : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u : Fin n → ℂ, u ≠ 0 → 0 < form (P - Aᵀ * P * A) u)
    (w₁ w₂ : Fin n → ℂ) (z₁ z₂ : ℂ) (h₁ : 1 < ‖z₁‖) (h₂ : 1 < ‖z₂‖)
    (hw₁ : (A.map (algebraMap ℝ ℂ)) *ᵥ w₁ = z₁ • w₁) (hw₂ : (A.map (algebraMap ℝ ℂ)) *ᵥ w₂ = z₂ • w₂)
    (hind : ∀ a b : ℂ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    form P (a • w₁ + b • w₂) < 0 := by
  have hz₁ : z₁ ≠ 0 := by intro h; rw [h, norm_zero] at h₁; linarith
  have hz₂ : z₂ ≠ 0 := by intro h; rw [h, norm_zero] at h₂; linarith
  -- backward iterates
  set u : ℕ → (Fin n → ℂ) := fun k => (a * z₁⁻¹ ^ k) • w₁ + (b * z₂⁻¹ ^ k) • w₂ with hu
  have hstep : ∀ k, (A.map (algebraMap ℝ ℂ)) *ᵥ u (k + 1) = u k := by
    intro k
    simp only [hu, Matrix.mulVec_add, Matrix.mulVec_smul, hw₁, hw₂, smul_smul]
    congr 2
    · rw [pow_succ]; field_simp
    · rw [pow_succ]; field_simp
  have hne : ∀ k, u k ≠ 0 := by
    intro k h0
    have := hind _ _ h0
    rcases hab with ha | hb
    · exact ha (by simpa [hz₁] using this.1)
    · exact hb (by simpa [hz₂] using this.2)
  have hinc : ∀ k, form P (u k) < form P (u (k + 1)) := by
    intro k
    have h := hQ (u (k + 1)) (hne (k + 1))
    rw [form_sub, ← form_mulVec, hstep] at h
    linarith
  have hlim : Tendsto (fun k => form P (u k)) atTop (𝓝 0) := by
    have hc₁ : Tendsto (fun k : ℕ => z₁⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h₁)
    have hc₂ : Tendsto (fun k : ℕ => z₂⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h₂)
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have := ((hc₁.const_mul a).smul_const w₁).add ((hc₂.const_mul b).smul_const w₂)
      simpa [hu] using this
    have := ((form_continuous P).tendsto 0).comp hu0
    rwa [form_zero] at this
  have hmono : Monotone fun k => form P (u k) :=
    monotone_nat_of_le_succ fun k => (hinc k).le
  have h1 := hmono.ge_of_tendsto hlim 1
  have h0 := hinc 0
  have : u 0 = a • w₁ + b • w₂ := by simp [hu]
  rw [this] at h0
  linarith

lemma form_diag (D : Fin n → ℝ) (v : Fin n → ℂ) :
    form (Matrix.diagonal D) v = ∑ i, D i * Complex.normSq (v i) := by
  unfold form
  rw [Matrix.diagonal_map (map_zero _), dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  have h2 : (Complex.normSq (v i) : ℂ) = star (v i) * v i := by
    rw [← Complex.mul_conj, mul_comm]; rfl
  have : star (v i) * ((algebraMap ℝ ℂ) (D i) * v i) = ((D i * Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, h2]; simp; ring
  rw [this, Complex.ofReal_re]

lemma form_LDL (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (w : Fin n → ℂ) :
    form (Lᵀ * Matrix.diagonal D * L) w =
      ∑ i, D i * Complex.normSq (((L.map (algebraMap ℝ ℂ)) *ᵥ w) i) := by
  rw [← form_mulVec, form_diag]

/-- **Stein certificate soundness.** If `P = Lᵀ diag D L` has at most one negative pivot `i₀`
and `Q = P - Aᵀ P A` is positive on nonzero vectors, then two eigenvectors with distinct
eigenvalues cannot both have `|z| ≥ 1`. -/
theorem stein_no_two (A L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (i₀ : Fin n)
    (hD : ∀ i, i ≠ i₀ → 0 ≤ D i)
    (hQ : ∀ u : Fin n → ℂ, u ≠ 0 → 0 < form (Lᵀ * Matrix.diagonal D * L - Aᵀ * (Lᵀ * Matrix.diagonal D * L) * A) u)
    (w₁ w₂ : Fin n → ℂ) (z₁ z₂ : ℂ) (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hz : z₁ ≠ z₂)
    (hw₁ : (A.map (algebraMap ℝ ℂ)) *ᵥ w₁ = z₁ • w₁) (hw₂ : (A.map (algebraMap ℝ ℂ)) *ᵥ w₂ = z₂ • w₂)
    (h₁ : 1 ≤ ‖z₁‖) (h₂ : 1 ≤ ‖z₂‖) : False := by
  set P := Lᵀ * Matrix.diagonal D * L
  set AC := A.map (algebraMap ℝ ℂ)
  -- no eigenvalue on the unit circle
  have hgt : ∀ (w : Fin n → ℂ) (z : ℂ), w ≠ 0 → AC *ᵥ w = z • w → 1 ≤ ‖z‖ → 1 < ‖z‖ := by
    intro w z hw0 hw hz1
    rcases hz1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hq := hQ w hw0
      rw [form_eig P A w z hw, Complex.normSq_eq_norm_sq, ← h] at hq
      norm_num at hq
  have g₁ := hgt w₁ z₁ hw₁0 hw₁ h₁
  have g₂ := hgt w₂ z₂ hw₂0 hw₂ h₂
  -- independence
  have hind : ∀ a b : ℂ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have hA : AC *ᵥ (a • w₁ + b • w₂) = 0 := by rw [h, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw₁, hw₂, smul_smul, smul_smul] at hA
    have hb : (b * (z₂ - z₁)) • w₂ = 0 := by
      have e : (b * (z₂ - z₁)) • w₂ = ((a * z₁) • w₁ + (b * z₂) • w₂) - z₁ • (a • w₁ + b • w₂) := by
        ext i; simp [smul_smul]; ring
      rw [e, hA, h, smul_zero, sub_zero]
    rcases smul_eq_zero.1 hb with hb | hb
    · rcases mul_eq_zero.1 hb with hb | hb
      · subst hb
        simp only [zero_smul, add_zero] at h
        rcases smul_eq_zero.1 h with ha | ha
        · exact ⟨ha, rfl⟩
        · exact absurd ha hw₁0
      · exact absurd (sub_eq_zero.1 hb).symm hz
    · exact absurd hb hw₂0
  -- a combination killing the negative pivot
  set LC := L.map (algebraMap ℝ ℂ)
  set c₁ := (LC *ᵥ w₁) i₀
  set c₂ := (LC *ᵥ w₂) i₀
  obtain ⟨a, b, hab, hkill⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * c₁ + b * c₂ = 0 := by
    by_cases hc : c₁ = 0 ∧ c₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hc.1, hc.2]; ring⟩
    · refine ⟨c₂, -c₁, ?_, by ring⟩
      by_contra hn; push Not at hn
      exact hc ⟨neg_eq_zero.1 hn.2, hn.1⟩
  have hneg := form_neg_of_pair P A hQ w₁ w₂ z₁ z₂ g₁ g₂ hw₁ hw₂ hind a b hab
  have hnonneg : 0 ≤ form P (a • w₁ + b • w₂) := by
    rw [form_LDL]
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i = i₀
    · rw [hi]
      have : (LC *ᵥ (a • w₁ + b • w₂)) i₀ = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hkill
      rw [this, map_zero, mul_zero]
    · exact mul_nonneg (hD i hi) (Complex.normSq_nonneg _)
  linarith

end PisotSpec
