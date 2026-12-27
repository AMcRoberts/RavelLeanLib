import Mathlib

/-!
# Existence of a real Stein matrix

`real_stein_exists`: let `A` be a real matrix with `ℓ` a left and `r` a right eigenvector for
`β > 1`, `ℓ · r ≠ 0`, and `Aᴷ z → 0` whenever `ℓ · z = 0`. Then some real symmetric `P` has
`vᵀ (P - Aᵀ P A) v ≥ (v · v) / 2` for all `v`.

Construction: `P = Σ_{k<K} (Aᵏ)ᵀ Aᵏ - c ℓ ℓᵀ`. Then `vᵀ(P - AᵀPA)v = |v|² - |Aᴷ v|² + c(β²-1)(ℓ·v)²`.
-/

open Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

/-- `vᵀ X v`. -/
def qf (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ (X *ᵥ v)

lemma qf_add (X Y : Matrix (Fin n) (Fin n) ℝ) (v) : qf (X + Y) v = qf X v + qf Y v := by
  simp [qf, add_mulVec, dotProduct_add]

lemma qf_sub (X Y : Matrix (Fin n) (Fin n) ℝ) (v) : qf (X - Y) v = qf X v - qf Y v := by
  simp [qf, sub_mulVec, dotProduct_sub]

lemma qf_smul (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (v) : qf (c • X) v = c * qf X v := by
  simp [qf, smul_mulVec, dotProduct_smul]

lemma qf_sum (s : Finset ℕ) (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (v) :
    qf (∑ k ∈ s, X k) v = ∑ k ∈ s, qf (X k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add, ih]

lemma qf_conj (X A : Matrix (Fin n) (Fin n) ℝ) (v) : qf (Aᵀ * X * A) v = qf X (A *ᵥ v) := by
  simp only [qf, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma qf_one (v : Fin n → ℝ) : qf 1 v = v ⬝ᵥ v := by simp [qf]

lemma qf_vecMulVec (ℓ v : Fin n → ℝ) : qf (vecMulVec ℓ ℓ) v = (ℓ ⬝ᵥ v) ^ 2 := by
  unfold qf
  simp only [mulVec, dotProduct, vecMulVec_apply]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sq_le_card_norm (x : Fin n → ℝ) : x ⬝ᵥ x ≤ n * ‖x‖ ^ 2 := by
  have : ∀ i, x i * x i ≤ ‖x‖ ^ 2 := fun i => by
    have h := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h
    rw [← abs_mul_abs_self, sq]; exact mul_self_le_mul_self (abs_nonneg _) h
  calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = n * ‖x‖ ^ 2 := by simp

lemma norm_sq_le_dot (x : Fin n → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Subsingleton.elim x 0]
  · obtain ⟨i, hi⟩ : ∃ i, ‖x‖ = ‖x i‖ := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
      refine ⟨i, le_antisymm ?_ (norm_le_pi_norm x i)⟩
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j)
    rw [hi, Real.norm_eq_abs, sq_abs]
    calc x i ^ 2 = x i * x i := by ring
      _ ≤ ∑ j, x j * x j := Finset.single_le_sum (f := fun j => x j * x j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem real_stein_exists (A : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (hβ : 1 < β)
    (ℓ r : Fin n → ℝ) (hℓ : ∀ w, ℓ ⬝ᵥ (A *ᵥ w) = β * (ℓ ⬝ᵥ w)) (hr : A *ᵥ r = β • r)
    (hℓr : ℓ ⬝ᵥ r ≠ 0)
    (hdecay : ∀ z, ℓ ⬝ᵥ z = 0 → Tendsto (fun K : ℕ => (A ^ K) *ᵥ z) atTop (𝓝 0)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ ∀ v, (v ⬝ᵥ v) / 2 ≤ qf (P - Aᵀ * P * A) v := by
  set g := ℓ ⬝ᵥ r
  -- uniform decay on ker ℓ through the vectors e_i - (ℓ_i / g) r
  set w : Fin n → (Fin n → ℝ) := fun i => Pi.single i 1 - (ℓ i / g) • r
  have hw : ∀ i, ℓ ⬝ᵥ w i = 0 := by
    intro i; simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
    field_simp; ring
  set ε : ℝ := 1 / (2 * (n + 1))
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ K in atTop, ∑ i, ‖(A ^ K) *ᵥ w i‖ < ε := by
    have : Tendsto (fun K : ℕ => ∑ i, ‖(A ^ K) *ᵥ w i‖) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) by simp]
      exact tendsto_finset_sum _ fun i _ => by simpa using (hdecay (w i) (hw i)).norm
    exact this.eventually (gt_mem_nhds hεpos)
  obtain ⟨K, hK⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hunif : ∀ s, ℓ ⬝ᵥ s = 0 → ‖(A ^ K) *ᵥ s‖ ≤ ε * ‖s‖ := by
    intro s hs
    have h2 : ∑ i, s i • w i = s - ((ℓ ⬝ᵥ s) / g) • r := by
      ext j
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, dotProduct]
      rw [Finset.sum_div, Finset.sum_mul]
      congr 1
      all_goals first
        | simp [Finset.sum_ite_eq]
        | exact Finset.sum_congr rfl fun i _ => by ring
    have hdec : s = ∑ i, s i • w i := by rw [h2, hs, zero_div, zero_smul, sub_zero]
    calc ‖(A ^ K) *ᵥ s‖ = ‖∑ i, s i • ((A ^ K) *ᵥ w i)‖ := by
          conv_lhs => rw [hdec]
          rw [mulVec_sum]; simp [mulVec_smul]
      _ ≤ ∑ i, ‖s i • ((A ^ K) *ᵥ w i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖s‖ * ‖(A ^ K) *ᵥ w i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm s i) (norm_nonneg _)
      _ = ‖s‖ * ∑ i, ‖(A ^ K) *ᵥ w i‖ := by rw [Finset.mul_sum]
      _ ≤ ‖s‖ * ε := mul_le_mul_of_nonneg_left hK.1.le (norm_nonneg _)
      _ = ε * ‖s‖ := mul_comm _ _
  have hpowr : ∀ k : ℕ, (A ^ k) *ᵥ r = β ^ k • r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hr, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hrK := hpowr K
  -- constants
  set C1 : ℝ := (ε + β ^ K) * ‖r‖
  set Cc : ℝ := 2 * n * C1 ^ 2
  set c : ℝ := (Cc + 1) / ((β ^ 2 - 1) * g ^ 2)
  have hβ2 : 0 < β ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hβ two_ne_zero)
  have hg2 : 0 < g ^ 2 := by positivity
  set P : Matrix (Fin n) (Fin n) ℝ := (∑ k ∈ Finset.range K, (A ^ k)ᵀ * A ^ k) - c • vecMulVec ℓ ℓ
  refine ⟨P, ?_, fun v => ?_⟩
  · simp only [P, IsSymm, transpose_sub, transpose_smul, transpose_sum, transpose_mul,
      transpose_transpose]
    congr 1
    ext i j; simp [vecMulVec_apply, mul_comm]
  -- the quadratic form
  have hAv : ∀ u, ℓ ⬝ᵥ (A *ᵥ u) = β * (ℓ ⬝ᵥ u) := hℓ
  have hform : qf (P - Aᵀ * P * A) v = v ⬝ᵥ v - ((A ^ K) *ᵥ v) ⬝ᵥ ((A ^ K) *ᵥ v)
      + c * (β ^ 2 - 1) * (ℓ ⬝ᵥ v) ^ 2 := by
    rw [qf_sub, qf_conj]
    simp only [P, qf_sub, qf_smul, qf_vecMulVec, qf_sum, qf_conj, hAv]
    have htel : ∑ k ∈ Finset.range K, qf 1 ((A ^ k) *ᵥ v) - ∑ k ∈ Finset.range K, qf 1 ((A ^ k) *ᵥ (A *ᵥ v))
        = v ⬝ᵥ v - ((A ^ K) *ᵥ v) ⬝ᵥ ((A ^ K) *ᵥ v) := by
      have : ∀ k, (A ^ k) *ᵥ (A *ᵥ v) = (A ^ (k + 1)) *ᵥ v := fun k => by
        rw [mulVec_mulVec, ← pow_succ]
      simp only [this, qf_one]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k => ((A ^ k) *ᵥ v) ⬝ᵥ ((A ^ k) *ᵥ v)) K]
      simp
    have hq1 : ∀ (k : ℕ) (u : Fin n → ℝ), qf ((A ^ k)ᵀ * A ^ k) u = qf 1 ((A ^ k) *ᵥ u) := fun k u => by
      rw [show (A ^ k)ᵀ * A ^ k = (A ^ k)ᵀ * 1 * A ^ k by rw [Matrix.mul_one], qf_conj]
    simp only [hq1]
    rw [show ∀ a b x y : ℝ, (a - c * x) - (b - c * y) = (a - b) + c * (y - x) by intros; ring, htel]
    ring
  -- split v = s + t r
  set t := (ℓ ⬝ᵥ v) / g
  set s := v - t • r
  have hs : ℓ ⬝ᵥ s = 0 := by
    simp only [s, dotProduct_sub, dotProduct_smul, smul_eq_mul, t]; field_simp; ring
  have hAKv : (A ^ K) *ᵥ v = (A ^ K) *ᵥ s + (t * β ^ K) • r := by
    rw [show v = s + t • r by simp [s], mulVec_add, mulVec_smul, hrK, smul_smul]
  have hsn : ‖s‖ ≤ ‖v‖ + |t| * ‖r‖ := by
    calc ‖s‖ ≤ ‖v‖ + ‖t • r‖ := norm_sub_le _ _
      _ = ‖v‖ + |t| * ‖r‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hnormAK : ‖(A ^ K) *ᵥ v‖ ≤ ε * ‖v‖ + |t| * C1 := by
    rw [hAKv]
    calc ‖(A ^ K) *ᵥ s + (t * β ^ K) • r‖ ≤ ‖(A ^ K) *ᵥ s‖ + ‖(t * β ^ K) • r‖ := norm_add_le _ _
      _ ≤ ε * (‖v‖ + |t| * ‖r‖) + |t| * β ^ K * ‖r‖ := by
          gcongr
          · exact (hunif s hs).trans (mul_le_mul_of_nonneg_left hsn hεpos.le)
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β ^ K)]
      _ = ε * ‖v‖ + |t| * C1 := by simp only [C1]; ring
  have hsqAK : ((A ^ K) *ᵥ v) ⬝ᵥ ((A ^ K) *ᵥ v) ≤ (v ⬝ᵥ v) / 2 + Cc * t ^ 2 := by
    have h1 := sq_le_card_norm ((A ^ K) *ᵥ v)
    have h2 : ‖(A ^ K) *ᵥ v‖ ^ 2 ≤ 2 * ε ^ 2 * ‖v‖ ^ 2 + 2 * C1 ^ 2 * t ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hnormAK 2
      linarith [sq_nonneg (ε * ‖v‖ - |t| * C1), congrArg (fun x => x * C1 ^ 2) (sq_abs t)]
    have h3 := norm_sq_le_dot v
    have hn : (n : ℝ) * (2 * ε ^ 2) ≤ 1 / 2 := by
      simp only [ε]
      have : (0 : ℝ) ≤ n := by positivity
      have e : (n:ℝ) * (2 * (1 / (2 * ((n:ℝ) + 1))) ^ 2) = 1/2 - ((n:ℝ)^2 + n + 1) / (2 * ((n:ℝ)+1)^2) := by
        field_simp; ring
      rw [e]; exact sub_le_self _ (by positivity)
    calc ((A ^ K) *ᵥ v) ⬝ᵥ ((A ^ K) *ᵥ v) ≤ n * ‖(A ^ K) *ᵥ v‖ ^ 2 := h1
      _ ≤ n * (2 * ε ^ 2 * ‖v‖ ^ 2 + 2 * C1 ^ 2 * t ^ 2) := by gcongr
      _ = (n * (2 * ε ^ 2)) * ‖v‖ ^ 2 + Cc * t ^ 2 := by simp only [Cc]; ring
      _ ≤ (1 / 2) * (v ⬝ᵥ v) + Cc * t ^ 2 := by
          gcongr
      _ = (v ⬝ᵥ v) / 2 + Cc * t ^ 2 := by ring
  have hct : c * (β ^ 2 - 1) * (ℓ ⬝ᵥ v) ^ 2 = (Cc + 1) * t ^ 2 := by
    simp only [c, t]; field_simp
  have hCc : 0 ≤ Cc := by positivity
  rw [hform, hct]
  linarith [sq_nonneg t]

end PisotSpec
