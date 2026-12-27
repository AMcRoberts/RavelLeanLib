import Foundations.Substitutions.Dynamics.PisotSteinExist
import Foundations.Substitutions.Dynamics.PisotDiag

/-!
# From a real Stein matrix to a rational Stein certificate

`rat_stein_cert`: given a real Stein matrix with margin for `A = M` (integer `M`), a real
left eigenvector `ℓ` and decay on `ker ℓ`, there are rational `L, D, Lq, Dq, i₀` with
`P = Lᵀ diag D L`, at most one negative pivot (`D i ≥ 0` for `i ≠ i₀`),
`P - Mᵀ P M = Lqᵀ diag Dq Lq`, `Dq > 0`, `det Lq ≠ 0` — exactly the Stein part of `Valid`.
-/

open Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

lemma qf_abs_le (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    |qf X v| ≤ (∑ i, ∑ j, |X i j|) * (v ⬝ᵥ v) := by
  have hvv : ∀ i j, |v i * v j| ≤ v ⬝ᵥ v := by
    intro i j
    have hi : v i * v i ≤ v ⬝ᵥ v := Finset.single_le_sum (f := fun k => v k * v k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hj : v j * v j ≤ v ⬝ᵥ v := Finset.single_le_sum (f := fun k => v k * v k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [abs_mul]
    linear_combination (hi + hj + sq_nonneg (|v i| - |v j|) + abs_mul_abs_self (v i) + abs_mul_abs_self (v j)) / 2
  unfold qf
  have e : v ⬝ᵥ (X *ᵥ v) = ∑ i, ∑ j, X i j * (v i * v j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc |∑ i, ∑ j, X i j * (v i * v j)| ≤ ∑ i, ∑ j, |X i j| * |v i * v j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
    _ ≤ ∑ i, ∑ j, |X i j| * (v ⬝ᵥ v) := by
        gcongr with i _ j _; exact hvv i j
    _ = (∑ i, ∑ j, |X i j|) * (v ⬝ᵥ v) := by simp only [Finset.sum_mul]

lemma sum_abs_conj_le (E A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hE : ∀ i j, |E i j| ≤ δ) :
    ∑ i, ∑ j, |(Aᵀ * E * A) i j| ≤ δ * (∑ i, ∑ j, |A i j|) ^ 2 := by
  have h1 : ∀ i j, |(Aᵀ * E * A) i j| ≤ δ * ((∑ k, |A k i|) * (∑ l, |A l j|)) := by
    intro i j
    have e : (Aᵀ * E * A) i j = ∑ l, ∑ k, A k i * E k l * A l j := by
      simp only [mul_apply, transpose_apply, Finset.sum_mul]
    rw [e]
    calc |∑ l, ∑ k, A k i * E k l * A l j| ≤ ∑ l, ∑ k, δ * (|A k i| * |A l j|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_mul]
          calc |A k i| * |E k l| * |A l j| ≤ |A k i| * δ * |A l j| := by gcongr; exact hE k l
            _ = δ * (|A k i| * |A l j|) := by ring
      _ = δ * ((∑ k, |A k i|) * (∑ l, |A l j|)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.mul_sum]
  have hs : (∑ i, ∑ k, |A k i|) = ∑ i, ∑ j, |A i j| := Finset.sum_comm
  calc ∑ i, ∑ j, |(Aᵀ * E * A) i j| ≤ ∑ i, ∑ j, δ * ((∑ k, |A k i|) * (∑ l, |A l j|)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = δ * ((∑ i, ∑ k, |A k i|) * (∑ j, ∑ l, |A l j|)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ = δ * (∑ i, ∑ j, |A i j|) ^ 2 := by rw [hs, sq]

lemma exists_rat_approx (x : ℝ) (δ : ℝ) (hδ : 0 < δ) : ∃ q : ℚ, |(q : ℝ) - x| ≤ δ := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma exists_rat_symm_approx (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℚ, Q.IsSymm ∧ ∀ i j, |((Q i j : ℚ) : ℝ) - P i j| ≤ δ := by
  choose q hq using fun i j => exists_rat_approx (P i j) δ hδ
  refine ⟨Matrix.of fun i j => (q i j + q j i) / 2, ?_, fun i j => ?_⟩
  · ext i j; simp [transpose_apply, Matrix.of_apply, add_comm]
  · have hPji : P j i = P i j := by
      have := congrFun (congrFun hP i) j; simpa [transpose_apply] using this
    have a := hq i j; have b := hq j i
    rw [hPji] at b
    simp only [Matrix.of_apply]
    push_cast
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma qf_diag_LDL (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (z : Fin n → ℝ) :
    qf (Lᵀ * diagonal D * L) z = ∑ k, D k * ((L *ᵥ z) k) ^ 2 := by
  rw [qf_conj]
  simp only [qf, mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma qf_continuous (X : Matrix (Fin n) (Fin n) ℝ) : Continuous (qf X) := by
  unfold qf
  exact Continuous.dotProduct continuous_id ((Matrix.mulVecLin X).continuous_of_finiteDimensional)

/-- Positivity of the Stein form on the decaying subspace (telescoping). -/
lemma stable_pos (A P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (hQ : ∀ v, 0 ≤ qf (P - Aᵀ * P * A) v) (hz : 0 < qf (P - Aᵀ * P * A) z)
    (hdec : Tendsto (fun K : ℕ => (A ^ K) *ᵥ z) atTop (𝓝 0)) : 0 < qf P z := by
  have htel : ∀ K, qf P z - qf P ((A ^ (K + 1)) *ᵥ z) =
      ∑ k ∈ Finset.range (K + 1), qf (P - Aᵀ * P * A) ((A ^ k) *ᵥ z) := by
    intro K
    have : ∀ k, qf (P - Aᵀ * P * A) ((A ^ k) *ᵥ z) = qf P ((A ^ k) *ᵥ z) - qf P ((A ^ (k + 1)) *ᵥ z) := by
      intro k; rw [qf_sub, qf_conj, mulVec_mulVec, ← pow_succ']
    simp only [this]
    rw [Finset.sum_range_sub' (fun k => qf P ((A ^ k) *ᵥ z))]
    simp
  have hge : ∀ K, qf P z ≥ qf (P - Aᵀ * P * A) z + qf P ((A ^ (K + 1)) *ᵥ z) := by
    intro K
    have h := htel K
    have : qf (P - Aᵀ * P * A) z ≤ ∑ k ∈ Finset.range (K + 1), qf (P - Aᵀ * P * A) ((A ^ k) *ᵥ z) := by
      have := Finset.single_le_sum (f := fun k => qf (P - Aᵀ * P * A) ((A ^ k) *ᵥ z))
        (fun k _ => hQ _) (Finset.mem_range.2 (Nat.succ_pos K))
      simpa using this
    linarith
  have hlim : Tendsto (fun K : ℕ => qf P ((A ^ (K + 1)) *ᵥ z)) atTop (𝓝 0) := by
    have h0 : qf P 0 = 0 := by simp [qf]
    have := ((qf_continuous P).tendsto 0).comp (hdec.comp (tendsto_add_atTop_nat 1))
    rw [h0] at this; exact this
  obtain ⟨K, hK⟩ := (hlim.eventually (lt_mem_nhds (show -(qf (P - Aᵀ * P * A) z) < 0 by linarith))).exists
  linarith [hge K]

/-- **Rational Stein certificate from a real Stein matrix with margin.** -/
theorem rat_stein_cert (M : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n)
    (ℓ : Fin n → ℝ)
    (hdecay : ∀ z, ℓ ⬝ᵥ z = 0 → Tendsto (fun K : ℕ => ((M.map (Int.castRingHom ℝ)) ^ K) *ᵥ z) atTop (𝓝 0))
    (P0 : Matrix (Fin n) (Fin n) ℝ) (hP0 : P0.IsSymm)
    (hmargin : ∀ v, (v ⬝ᵥ v) / 2 ≤
      qf (P0 - (M.map (Int.castRingHom ℝ))ᵀ * P0 * M.map (Int.castRingHom ℝ)) v) :
    ∃ (L Lq : Matrix (Fin n) (Fin n) ℚ) (D Dq : Fin n → ℚ) (i₀ : Fin n),
      (∀ i, i ≠ i₀ → 0 ≤ D i) ∧ (∀ i, 0 < Dq i) ∧ Lq.det ≠ 0 ∧
      Lᵀ * diagonal D * L - (M.map (Int.castRingHom ℚ))ᵀ * (Lᵀ * diagonal D * L) * M.map (Int.castRingHom ℚ)
        = Lqᵀ * diagonal Dq * Lq := by
  set A := M.map (Int.castRingHom ℝ)
  set MQ := M.map (Int.castRingHom ℚ)
  set R : ℚ →+* ℝ := Rat.castHom ℝ
  have hAR : MQ.map R = A := by ext i j; simp [MQ, A, R]
  set a := ∑ i, ∑ j, |A i j|
  set δ : ℝ := 1 / (4 * ((n : ℝ) ^ 2 + a ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Pq, hPqs, hPq⟩ := exists_rat_symm_approx P0 hP0 δ hδ
  set PR := Pq.map R
  set E := PR - P0
  have hE : ∀ i j, |E i j| ≤ δ := fun i j => by simpa [E, PR, R] using hPq i j
  set Q := Pq - MQᵀ * Pq * MQ
  have hQR : Q.map R = PR - Aᵀ * PR * A := by
    simp only [Q, PR]
    rw [show Q.map R = R.mapMatrix Q from rfl]
    simp [Q, map_sub, map_mul, RingHom.mapMatrix_apply, transpose_map, ← hAR]
  -- margin for the rational Stein form
  have hQpos : ∀ v, (v ⬝ᵥ v) / 4 ≤ qf (Q.map R) v := by
    intro v
    have hsplit : qf (Q.map R) v = qf (P0 - Aᵀ * P0 * A) v + (qf E v - qf (Aᵀ * E * A) v) := by
      rw [hQR]
      simp only [E, qf_sub, qf_conj]
      ring
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 := qf_abs_le E v
    have h2 := qf_abs_le (Aᵀ * E * A) v
    have hEsum : ∑ i, ∑ j, |E i j| ≤ n ^ 2 * δ := by
      calc ∑ i, ∑ j, |E i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hE i j
        _ = n ^ 2 * δ := by simp; ring
    have hAsum := sum_abs_conj_le E A δ hδ.le hE
    have hsmall : (n ^ 2 * δ + δ * a ^ 2) ≤ 1 / 4 := by
      have hd : (n : ℝ) ^ 2 * δ + δ * a ^ 2 = ((n : ℝ) ^ 2 + a ^ 2) / (4 * ((n : ℝ) ^ 2 + a ^ 2 + 1)) := by
        simp only [δ]; field_simp
      rw [hd, div_le_div_iff₀ (by positivity) (by norm_num)]
      linear_combination 4 * (zero_lt_one : (0:ℝ) < 1)
    have hm := hmargin v
    have hb1 : |qf E v| ≤ n ^ 2 * δ * (v ⬝ᵥ v) := h1.trans (mul_le_mul_of_nonneg_right hEsum hvv)
    have hb2 : |qf (Aᵀ * E * A) v| ≤ δ * a ^ 2 * (v ⬝ᵥ v) :=
      h2.trans (mul_le_mul_of_nonneg_right hAsum hvv)
    rw [hsplit]
    obtain ⟨e1, -⟩ := abs_le.1 hb1; obtain ⟨-, f2⟩ := abs_le.1 hb2
    linear_combination hm + e1 + f2 + mul_le_mul_of_nonneg_right hsmall hvv
  have hQsymm : Q.IsSymm := by
    simp only [Q, IsSymm, transpose_sub, transpose_mul, transpose_transpose]
    rw [hPqs.eq, Matrix.mul_assoc]
  obtain ⟨Lq, Dq, hLq, hQeq⟩ := exists_LDL Q hQsymm
  -- positive pivots of Q
  have hDq : ∀ i, 0 < Dq i := by
    intro i
    have hunit : IsUnit Lq.det := isUnit_iff_ne_zero.2 hLq
    set u : Fin n → ℚ := Lq⁻¹ *ᵥ Pi.single i 1
    have hLu : Lq *ᵥ u = Pi.single i 1 := by
      simp only [u, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
    have hu0 : u ≠ 0 := by
      intro h; rw [h, mulVec_zero] at hLu
      have := congrFun hLu i; simp at this
    have hval : u ⬝ᵥ (Q *ᵥ u) = Dq i := by
      rw [hQeq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hLu]
      simp [dotProduct, mulVec_diagonal, Pi.single_apply]
    have hcast : ((u ⬝ᵥ (Q *ᵥ u) : ℚ) : ℝ) = qf (Q.map R) (fun k => (u k : ℝ)) := by
      simp [qf, dotProduct, mulVec, R]
    have huR : (fun k => (u k : ℝ)) ≠ 0 := by
      intro h; apply hu0; funext k; have := congrFun h k; simpa using this
    have hpos : 0 < qf (Q.map R) (fun k => (u k : ℝ)) := by
      have h4 := hQpos (fun k => (u k : ℝ))
      have : 0 < (fun k => (u k : ℝ)) ⬝ᵥ (fun k => (u k : ℝ)) := by
        obtain ⟨k, hk⟩ := Function.ne_iff.1 huR
        exact lt_of_lt_of_le (by simpa using mul_self_pos.2 hk)
          (Finset.single_le_sum (f := fun j => (u j : ℝ) * (u j : ℝ)) (fun j _ => mul_self_nonneg _)
            (Finset.mem_univ k))
      linarith
    rw [← hcast, hval] at hpos
    exact_mod_cast hpos
  -- diagonalise P and count negative pivots
  obtain ⟨L, D, hL, hPeq⟩ := exists_LDL Pq hPqs
  have hQR0 : ∀ v, 0 ≤ qf (PR - Aᵀ * PR * A) v := fun v => by
    rw [← hQR]; have := hQpos v
    have : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  have hstab : ∀ z : Fin n → ℝ, z ≠ 0 → ℓ ⬝ᵥ z = 0 → 0 < qf PR z := by
    intro z hz0 hzl
    refine stable_pos A PR z hQR0 ?_ (hdecay z hzl)
    rw [← hQR]
    have h4 := hQpos z
    have : 0 < z ⬝ᵥ z := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hz0
      exact lt_of_lt_of_le (mul_self_pos.2 hk)
        (Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ k))
    linarith
  have hPR : PR = (L.map R)ᵀ * diagonal (fun k => (D k : ℝ)) * L.map R := by
    simp only [PR, hPeq]
    rw [show (Lᵀ * diagonal D * L).map R = R.mapMatrix (Lᵀ * diagonal D * L) from rfl]
    simp [map_mul, RingHom.mapMatrix_apply, transpose_map, diagonal_map, R]
  have hone : ∀ i j, i ≠ j → D i < 0 → D j < 0 → False := by
    intro i j hij hi hj
    have hunit : IsUnit L.det := isUnit_iff_ne_zero.2 hL
    set LR := L.map R
    have hLRunit : IsUnit LR.det := by
      rw [show LR.det = R L.det from (RingHom.map_det R L).symm]; exact hunit.map R
    set x : Fin n → ℝ := LR⁻¹ *ᵥ Pi.single i 1
    set y : Fin n → ℝ := LR⁻¹ *ᵥ Pi.single j 1
    have hLx : LR *ᵥ x = Pi.single i 1 := by
      simp only [x, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLRunit, one_mulVec]
    have hLy : LR *ᵥ y = Pi.single j 1 := by
      simp only [y, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLRunit, one_mulVec]
    obtain ⟨a, b, hab, hkill⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * (ℓ ⬝ᵥ x) + b * (ℓ ⬝ᵥ y) = 0 := by
      by_cases hc : ℓ ⬝ᵥ x = 0 ∧ ℓ ⬝ᵥ y = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hc.1, hc.2]; ring⟩
      · refine ⟨ℓ ⬝ᵥ y, -(ℓ ⬝ᵥ x), ?_, by ring⟩
        by_contra hn'; push Not at hn'
        exact hc ⟨neg_eq_zero.1 hn'.2, hn'.1⟩
    set z := a • x + b • y
    have hLz : LR *ᵥ z = a • Pi.single i 1 + b • Pi.single j 1 := by
      simp only [z, mulVec_add, mulVec_smul, hLx, hLy]
    have hz0 : z ≠ 0 := by
      intro h; rw [h, mulVec_zero] at hLz
      rcases hab with ha | hb
      · have := congrFun hLz i; simp [Pi.single_apply, hij] at this; exact ha this.symm
      · have := congrFun hLz j; simp [Pi.single_apply, Ne.symm hij] at this; exact hb this.symm
    have hzl : ℓ ⬝ᵥ z = 0 := by
      simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul]; exact hkill
    have hneg : qf PR z < 0 := by
      rw [hPR, qf_diag_LDL, hLz]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Finset.sum_eq_single_of_mem j (by simp [Ne.symm hij])]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_pos rfl,
          if_neg hij, if_neg (Ne.symm hij), mul_one, mul_zero, add_zero, zero_add]
        simp only [ite_true, if_true, mul_one]
        have hDi : (D i : ℝ) < 0 := by exact_mod_cast hi
        have hDj : (D j : ℝ) < 0 := by exact_mod_cast hj
        rcases hab with ha | hb
        · linear_combination mul_lt_mul_of_pos_left hDi (sq_pos_of_ne_zero ha) + mul_le_mul_of_nonneg_left hDj.le (sq_nonneg b)
        · linear_combination mul_le_mul_of_nonneg_left hDi.le (sq_nonneg a) + mul_lt_mul_of_pos_left hDj (sq_pos_of_ne_zero hb)
      · intro k hk hkj
        have hki : k ≠ i := (Finset.mem_erase.1 hk).1
        simp [Pi.single_apply, hki, hkj]
    exact absurd (hstab z hz0 hzl) (not_lt.2 hneg.le)
  have hi0 : ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → 0 ≤ D i := by
    by_cases h : ∃ i, D i < 0
    · obtain ⟨i₀, hi₀⟩ := h
      exact ⟨i₀, fun i hi => not_lt.1 fun hlt => hone i i₀ hi hlt hi₀⟩
    · push Not at h
      exact ⟨⟨0, hn⟩, fun i _ => h i⟩
  obtain ⟨i₀, hD⟩ := hi0
  refine ⟨L, Lq, D, Dq, i₀, hD, hDq, hLq, ?_⟩
  rw [← hPeq, ← hQeq]

end PisotSpec
