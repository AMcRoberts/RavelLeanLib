import Mathlib

/-!
# Strong continuity of a dyadic square-root semigroup

Self-adjoint operators `A k` on a complex Hilbert space with `A (k+1) * A (k+1) = A k` and
`‖A 0‖ ≤ 1` are the dyadic powers `A k = A 0 ^ (2⁻ᵏ)` (uniqueness of nonnegative square roots), and
`A k v → v` for every `v` in the closure of the range of `A 0`.

This is the time continuity of the Wilson continuum transfer semigroup: it needs no estimate on the
measure, only the structure `T_{m+1}² = T_m`, self-adjointness and contraction. The physical space
is the closure of the range of the unit-time transfer.
-/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform smallness of `x ↦ x^s · x - x` on `[0, 1]` for dyadic `s = 2⁻ᵏ`. -/
theorem dyadic_power_unif (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x ^ ((1 / 2 : ℝ) ^ k) * x - x| ≤ ε := by
  set e := min ε (1 / 2) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : Tendsto (fun s : ℝ => e ^ s) (𝓝 0) (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := e) (b := 0) he0.ne').tendsto
    simpa using this
  have hev := (hc.comp hs).eventually (lt_mem_nhds (show 1 - e < (1 : ℝ) by linarith))
  filter_upwards [hev] with k hk x hx0 hx1
  set s := (1 / 2 : ℝ) ^ k
  have hs0 : 0 ≤ s := by positivity
  have hxs1 : x ^ s ≤ 1 := Real.rpow_le_one hx0 hx1 hs0
  have hxs0 : 0 ≤ x ^ s := Real.rpow_nonneg hx0 _
  rw [abs_of_nonpos (by nlinarith), neg_sub]
  by_cases hxe : x ≤ e
  · nlinarith [min_le_left ε (1 / 2)]
  · push Not at hxe
    have hmono : e ^ s ≤ x ^ s := Real.rpow_le_rpow he0.le hxe.le hs0
    have hk' : 1 - e < e ^ s := hk
    nlinarith [min_le_left ε (1 / 2)]

variable (A : ℕ → H →L[ℂ] H) (hsa : ∀ k, IsSelfAdjoint (A k))
  (hsq : ∀ k, A (k + 1) * A (k + 1) = A k)

include hsa hsq in
theorem dyadic_nonneg (k : ℕ) : 0 ≤ A k := by
  rw [← hsq k]
  have := star_mul_self_nonneg (A (k + 1))
  rwa [(hsa (k + 1)).star_eq] at this

include hsa hsq in
/-- **The dyadic roots are the dyadic powers.** -/
theorem dyadic_eq_cfc (k : ℕ) : A k = cfc (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ k)) (A 0) := by
  have h0 := dyadic_nonneg A hsa hsq 0
  have hspec : ∀ x ∈ spectrum ℝ (A 0), 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg h0 hx
  induction k with
  | zero =>
    simp only [pow_zero, Real.rpow_one]
    exact (cfc_id' ℝ (A 0) (ha := (hsa 0))).symm
  | succ k ih =>
    set C := cfc (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ (k + 1))) (A 0)
    have hC : 0 ≤ C := cfc_nonneg fun x hx => Real.rpow_nonneg (hspec x hx) _
    have hCC : C * C = A k := by
      rw [ih, ← cfc_mul (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ (k + 1)))
        (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ (k + 1))) (A 0)]
      refine cfc_congr fun x hx => ?_
      have hx0 := hspec x hx
      rw [← Real.rpow_add' hx0 (by positivity)]
      congr 1
      ring
    have e1 := CFC.sqrt_unique hCC hC
    have e2 := CFC.sqrt_unique (hsq k) (dyadic_nonneg A hsa hsq (k + 1))
    rw [← e2, e1]

include hsa hsq in
theorem dyadic_norm_le [Nontrivial H] (h1 : ‖A 0‖ ≤ 1) (k : ℕ) : ‖A k‖ ≤ 1 := by
  have h0 := dyadic_nonneg A hsa hsq 0
  rw [dyadic_eq_cfc A hsa hsq k]
  refine norm_cfc_le zero_le_one fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h0 hx
  have hx1 : x ≤ 1 := by
    have := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_of_nonneg hx0] at this
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_one hx0 hx1 (by positivity)

include hsa hsq in
/-- **Strong continuity of the dyadic semigroup on the physical space.** -/
theorem dyadic_strong_continuity (h1 : ‖A 0‖ ≤ 1) {v : H} (hv : v ∈ closure (Set.range (A 0))) :
    Tendsto (fun k => A k v) atTop (𝓝 v) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact tendsto_const_nhds.congr fun k => Subsingleton.elim _ _
  have h0 := dyadic_nonneg A hsa hsq 0
  have hspec : ∀ x ∈ spectrum ℝ (A 0), 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h0 hx
    have := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_of_nonneg hx0] at this
    exact ⟨hx0, by linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by positivity)
  obtain ⟨w, rfl⟩ := hu
  set δ := ε / (3 * (‖w‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := (dyadic_power_unif δ hδ).exists_forall_of_atTop
  refine ⟨K, fun k hk => ?_⟩
  -- ‖A k (A 0 w) - A 0 w‖ ≤ δ ‖w‖
  have hop : ‖A k * A 0 - A 0‖ ≤ δ := by
    have e : A k * A 0 - A 0 = cfc (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ k) * x - x) (A 0) := by
      rw [dyadic_eq_cfc A hsa hsq k, cfc_sub (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ k) * x) (fun x => x) (A 0),
        cfc_mul (fun x : ℝ => x ^ ((1 / 2 : ℝ) ^ k)) (fun x : ℝ => x) (A 0), cfc_id' ℝ (A 0)]
    rw [e]
    exact norm_cfc_le hδ.le fun x hx => by
      rw [Real.norm_eq_abs]; exact hK k hk x (hspec x hx).1 (hspec x hx).2
  have hAk := dyadic_norm_le A hsa hsq h1 k
  have t1 : ‖A k (A 0 w) - A 0 w‖ ≤ δ * ‖w‖ := by
    have : A k (A 0 w) - A 0 w = (A k * A 0 - A 0) w := by simp
    rw [this]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have t2 : ‖A k (v - A 0 w)‖ ≤ ‖v - A 0 w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by nlinarith [norm_nonneg (v - A 0 w)])
  have hdist : ‖v - A 0 w‖ < ε / 3 := by rw [← dist_eq_norm]; exact hvu
  have hδw : δ * ‖w‖ < ε / 3 := by
    have h3 : δ * (‖w‖ + 1) = ε / 3 := by simp only [δ]; field_simp
    have h4 : δ * ‖w‖ < δ * (‖w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    linarith
  rw [dist_eq_norm]
  calc ‖A k v - v‖ = ‖A k (v - A 0 w) + (A k (A 0 w) - A 0 w) + (A 0 w - v)‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖A k (v - A 0 w)‖ + ‖A k (A 0 w) - A 0 w‖ + ‖A 0 w - v‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_sub_rev (A 0 w) v]
        have := t1.trans_lt hδw
        linarith
    _ = ε := by ring

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.dyadic_strong_continuity
