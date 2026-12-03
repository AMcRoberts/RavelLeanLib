import Foundations.Substitutions.Dynamics.TwoLetterStrip

/-!
# Trimming and the growth contradiction

* `larea_replace`: replacing a sublist `E` by the single vector `Σ E` changes the Lévy area by exactly
  `larea E`. So trimming the short end pieces off an image loop (closing it with chords) costs `larea` of the
  pieces, bounded by `larea_le_norm`: `|larea E| ≤ (Σ |vᵢ|₁)²`.
* `larea_rotate`: the area of a closed loop is invariant under rotation.
* `growth_contradiction`: an integer sequence with `|Λ_{k+1} − d Λ_k| ≤ C` cannot satisfy `|Λ_k| ≥ c βᵏ` when
  `|d| < β`, `β > 1`, `c > 0`.
-/

namespace PisotSpec

namespace TwoLetter

/-- **Replacement.** -/
theorem larea_replace (A E B : List (ℤ × ℤ)) :
    larea (A ++ E ++ B) = larea (A ++ [vsum E] ++ B) + larea E := by
  simp only [larea_append, vsum_append, larea_single, vsum, add_zero]
  ring

/-- **Rotation of a closed loop.** -/
theorem larea_rotate (X Y : List (ℤ × ℤ)) (h : vsum X + vsum Y = 0) :
    larea (X ++ Y) = larea (Y ++ X) := by
  have hY : vsum Y = -vsum X := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  simp only [larea_append, hY, cross_neg_right, cross_neg_left]
  simp [cross]; ring

def norm1 (v : ℤ × ℤ) : ℤ := |v.1| + |v.2|

def lnorm : List (ℤ × ℤ) → ℤ
  | [] => 0
  | v :: vs => norm1 v + lnorm vs

theorem norm1_nonneg (v : ℤ × ℤ) : 0 ≤ norm1 v := by unfold norm1; positivity

theorem lnorm_nonneg (u : List (ℤ × ℤ)) : 0 ≤ lnorm u := by
  induction u with
  | nil => simp [lnorm]
  | cons v u ih => simp only [lnorm]; linarith [norm1_nonneg v]

theorem norm1_vsum_le (u : List (ℤ × ℤ)) : norm1 (vsum u) ≤ lnorm u := by
  induction u with
  | nil => simp [vsum, lnorm, norm1]
  | cons v u ih =>
    simp only [vsum, lnorm, norm1, Prod.fst_add, Prod.snd_add] at *
    have h1 := abs_add_le v.1 (vsum u).1
    have h2 := abs_add_le v.2 (vsum u).2
    linarith

theorem abs_cross_le (u v : ℤ × ℤ) : |cross u v| ≤ norm1 u * norm1 v := by
  unfold cross norm1
  have h1 := abs_sub (u.1 * v.2) (u.2 * v.1)
  rw [abs_mul, abs_mul] at h1
  nlinarith [abs_nonneg u.1, abs_nonneg u.2, abs_nonneg v.1, abs_nonneg v.2]

/-- **Area bound by length.** -/
theorem larea_le_norm (u : List (ℤ × ℤ)) : |larea u| ≤ lnorm u ^ 2 := by
  induction u with
  | nil => simp [larea, lnorm]
  | cons v u ih =>
    simp only [larea, lnorm]
    have h1 := abs_cross_le v (vsum u)
    have h2 := norm1_vsum_le u
    have h3 := norm1_nonneg v
    have h4 := lnorm_nonneg u
    calc |cross v (vsum u) + larea u| ≤ |cross v (vsum u)| + |larea u| := abs_add_le _ _
      _ ≤ norm1 v * lnorm u + lnorm u ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h2 h3]
      _ ≤ (norm1 v + lnorm u) ^ 2 := by nlinarith

/-- **Growth contradiction.** -/
theorem growth_contradiction (Λ : ℕ → ℤ) (d : ℤ) (C : ℤ) (β c : ℝ) (hβ : 1 < β) (hd : (|d| : ℝ) < β)
    (hc : 0 < c) (hstep : ∀ k, |Λ (k + 1) - d * Λ k| ≤ C) (hlow : ∀ k, c * β ^ k ≤ |(Λ k : ℝ)|) : False := by
  set D : ℝ := max 1 (|d| : ℝ)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hdD : (|d| : ℝ) ≤ D := le_max_right _ _
  have hC0 : (0 : ℝ) ≤ C := by
    have := hstep 0
    exact_mod_cast (abs_nonneg _).trans this
  -- upper bound |Λ k| ≤ Dᵏ (|Λ 0| + C k)
  have hup : ∀ k : ℕ, |(Λ k : ℝ)| ≤ D ^ k * (|(Λ 0 : ℝ)| + C * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : |(Λ (k + 1) : ℝ) - d * Λ k| ≤ C := by exact_mod_cast hstep k
      have hDk : 1 ≤ D ^ k := one_le_pow₀ hD1
      have hA : 0 ≤ |(Λ 0 : ℝ)| + C * k := by positivity
      calc |(Λ (k + 1) : ℝ)| ≤ |(d : ℝ) * Λ k| + C := by
            have := abs_sub_abs_le_abs_sub (Λ (k + 1) : ℝ) (d * Λ k); linarith
        _ = |(d : ℝ)| * |(Λ k : ℝ)| + C := by rw [abs_mul]
        _ ≤ D * (D ^ k * (|(Λ 0 : ℝ)| + C * k)) + C := by
            have : |(d : ℝ)| = (|d| : ℝ) := by push_cast; rfl
            rw [this]
            nlinarith [abs_nonneg (Λ k : ℝ), abs_nonneg (d : ℝ)]
        _ ≤ D ^ (k + 1) * (|(Λ 0 : ℝ)| + C * ((k + 1 : ℕ) : ℝ)) := by
            rw [pow_succ]; push_cast
            nlinarith [mul_le_mul_of_nonneg_left hDk hC0, pow_pos (by linarith : (0 : ℝ) < D) k]
  -- r = β / D > 1
  have hDpos : 0 < D := by linarith
  set r := β / D
  have hr : 1 < r := by
    rw [lt_div_iff₀ hDpos, one_mul]
    rcases le_total 1 (|d| : ℝ) with h | h
    · have : D = (|d| : ℝ) := max_eq_right h
      rw [this]; exact hd
    · have : D = 1 := max_eq_left h
      rw [this]; exact hβ
  -- c rᵏ ≤ |Λ 0| + C k ≤ A (k + 1)
  set A := |(Λ 0 : ℝ)| + C + 1
  have hApos : 0 < A := by positivity
  have hkey : ∀ k : ℕ, c / A ≤ ((k : ℝ) + 1) / r ^ k := by
    intro k
    have h1 := hlow k
    have h2 := hup k
    have hrk : 0 < r ^ k := pow_pos (by linarith) k
    have hDk : 0 < D ^ k := pow_pos hDpos k
    have hβk : β ^ k = r ^ k * D ^ k := by
      simp only [r]; rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hDk)]
    rw [div_le_div_iff₀ hApos hrk]
    have : c * r ^ k * D ^ k ≤ D ^ k * (|(Λ 0 : ℝ)| + C * k) := by
      rw [mul_assoc, ← hβk]; linarith
    have h3 : c * r ^ k ≤ |(Λ 0 : ℝ)| + C * k := by
      have := (mul_le_mul_iff_of_pos_right hDk).1 (by linarith [this] : c * r ^ k * D ^ k ≤ (|(Λ 0 : ℝ)| + C * k) * D ^ k)
      exact this
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith [abs_nonneg (Λ 0 : ℝ)]
  -- but (k + 1) / rᵏ → 0
  have ht : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) / r ^ k) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    have h2 : Filter.Tendsto (fun k : ℕ => 1 / r ^ k) Filter.atTop (nhds 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ r⁻¹) (inv_lt_one_of_one_lt₀ hr)
      simpa [inv_pow] using this
    have := h1.add h2
    simpa [add_div] using this
  have hpos : 0 < c / A := div_pos hc hApos
  have := ht.eventually (gt_mem_nhds hpos)
  obtain ⟨k, hk⟩ := this.exists
  linarith [hkey k]

end TwoLetter

end PisotSpec
