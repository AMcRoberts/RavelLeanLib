import Foundations.Substitutions.WilsonTick.RavelOSTower

/-!
# Continuum time for a tower of OS systems

For a tower of OS systems `S m` linked by refinement (`OSLink`), the level-`k` vectors of the
coarsest level are `E k v`, and the physical time step `2⁻ᵏ` is `P = T_{k+1}²` (one coarse step is two
fine steps). Then for every `v` in the closure of the range of the unit-time transfer,

  `‖P (E (k+1) v) - E (k+1) v‖ → 0`  (`continuum_time_continuity`),

with the explicit rate `‖w‖ / (2ᵏ + 1)` on `v = T₀ w`. The proof is spectral:
`‖P^{N+1} - P^N‖ ≤ 1/(N+1)` for every positive contraction `P` (`pow_succ_sub_pow_le`).
-/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology

noncomputable section

/-- `x^N (1 - x) ≤ 1/(N+1)` on `[0, 1]`. -/
theorem pow_mul_one_sub_le (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ N * (1 - x) ≤ 1 / (N + 1) := by
  have hgeom : (∑ i ∈ Finset.range (N + 1), x ^ i) * (1 - x) = 1 - x ^ (N + 1) := geom_sum_mul_neg x _
  have hle : ∑ _i ∈ Finset.range (N + 1), x ^ N ≤ ∑ i ∈ Finset.range (N + 1), x ^ i :=
    Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hx0 hx1 (by simp at hi; omega)
  have h1x : 0 ≤ 1 - x := by linarith
  have hsum : (N + 1 : ℝ) * (x ^ N * (1 - x)) ≤ 1 := by
    calc (N + 1 : ℝ) * (x ^ N * (1 - x)) = (∑ _i ∈ Finset.range (N + 1), x ^ N) * (1 - x) := by
          simp [Finset.sum_const, Finset.card_range]; ring
      _ ≤ (∑ i ∈ Finset.range (N + 1), x ^ i) * (1 - x) := mul_le_mul_of_nonneg_right hle h1x
      _ = 1 - x ^ (N + 1) := hgeom
      _ ≤ 1 := by have := pow_nonneg hx0 (N + 1); linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Positive contractions are asymptotically idempotent.** -/
theorem pow_succ_sub_pow_le {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (h1 : ‖B‖ ≤ 1) (N : ℕ) :
    ‖(B * B) ^ (N + 1) - (B * B) ^ N‖ ≤ 1 / (N + 1) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : (B * B) ^ (N + 1) - (B * B) ^ N = 0 := by
      ext x; exact Subsingleton.elim _ _
    rw [this, norm_zero]; positivity
  set P := B * B
  have hP : 0 ≤ P := by
    have := star_mul_self_nonneg B
    rwa [hB.star_eq] at this
  have hPn : ‖P‖ ≤ 1 := (norm_mul_le B B).trans (by nlinarith [norm_nonneg B])
  have hsa : IsSelfAdjoint P := hP.isSelfAdjoint
  have e : P ^ (N + 1) - P ^ N = cfc (fun x : ℝ => x ^ (N + 1) - x ^ N) P := by
    rw [cfc_sub (fun x : ℝ => x ^ (N + 1)) (fun x : ℝ => x ^ N) P, cfc_pow_id P (N + 1),
      cfc_pow_id P N]
  rw [e]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hP hx
  have hx1 : x ≤ 1 := by
    have := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_of_nonneg hx0] at this
    linarith
  rw [Real.norm_eq_abs, show x ^ (N + 1) - x ^ N = -(x ^ N * (1 - x)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (by linarith))]
  exact pow_mul_one_sub_le N hx0 hx1

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : ℕ → OSSystem X) (K : ∀ m, OSLink (S m) (S (m + 1)))

theorem transferOp_selfAdjoint (m : ℕ) : IsSelfAdjoint (transferOp (S m)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact transferOp_symm (S m) x y

theorem transferOp_norm_le (m : ℕ) : ‖transferOp (S m)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact transferOp_contraction (S m) x

/-- Composite refinement embedding from the coarsest level. -/
def towerEmbed : (k : ℕ) → OSHilbertG (S 0) →L[ℂ] OSHilbertG (S k)
  | 0 => ContinuousLinearMap.id ℂ _
  | k + 1 => (embedOp (K k)).comp (towerEmbed k)

theorem towerEmbed_norm (k : ℕ) (x : OSHilbertG (S 0)) : ‖towerEmbed S K k x‖ = ‖x‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ‖embedOp (K k) (towerEmbed S K k x)‖ = ‖x‖
    rw [embedOp_norm, ih]

theorem embedOp_transfer_pow (m n : ℕ) (x : OSHilbertG (S m)) :
    embedOp (K m) ((transferOp (S m) ^ n) x) =
      ((transferOp (S (m + 1)) * transferOp (S (m + 1))) ^ n) (embedOp (K m) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, embedOp_transfer, pow_succ',
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← ih]

/-- **Intertwining**: unit coarse time is `2ᵏ` steps at level `k`. -/
theorem towerEmbed_transfer (k : ℕ) (x : OSHilbertG (S 0)) :
    towerEmbed S K k (transferOp (S 0) x) = (transferOp (S k) ^ (2 ^ k)) (towerEmbed S K k x) := by
  induction k with
  | zero => simp [towerEmbed]
  | succ k ih =>
    show embedOp (K k) (towerEmbed S K k (transferOp (S 0) x)) = _
    rw [ih, embedOp_transfer_pow, ← sq, ← pow_mul, ← pow_succ']
    rfl

/-- **Time continuity of the continuum transfer semigroup.** The physical time step `2⁻ᵏ`,
`P = T_{k+1}²` at level `k+1`, tends strongly to the identity on the physical space. -/
theorem continuum_time_continuity {v : OSHilbertG (S 0)}
    (hv : v ∈ closure (Set.range (transferOp (S 0)))) :
    Tendsto (fun k => ‖(transferOp (S (k + 1)) * transferOp (S (k + 1)))
      (towerEmbed S K (k + 1) v) - towerEmbed S K (k + 1) v‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by positivity)
  obtain ⟨w, rfl⟩ := hu
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ‖w‖ / ((2 : ℝ) ^ K₀ + 1) < ε / 3 := by
    have ht : Tendsto (fun k : ℕ => ‖w‖ / ((2 : ℝ) ^ k + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using tendsto_const_nhds.div_atTop this
    exact (ht.eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨K₀, fun k hk => ?_⟩
  rw [dist_zero_right, norm_norm]
  set T := transferOp (S (k + 1))
  set P := T * T
  set E := towerEmbed S K (k + 1)
  have hT := transferOp_selfAdjoint S (k + 1)
  have hTn := transferOp_norm_le S (k + 1)
  have hPn : ‖P‖ ≤ 1 := (norm_mul_le T T).trans (by nlinarith [norm_nonneg T])
  -- the range vector
  have hEw : E (transferOp (S 0) w) = (P ^ (2 ^ k)) (E w) := by
    rw [towerEmbed_transfer, pow_succ, pow_mul, sq]
    show _ = ((T * T) ^ 2 ^ k) (E w)
    rw [(Commute.refl T).mul_pow]
  have hrate : ‖P (E (transferOp (S 0) w)) - E (transferOp (S 0) w)‖ ≤ ‖w‖ / (2 ^ k + 1) := by
    rw [hEw, ← ContinuousLinearMap.mul_apply, ← pow_succ', ← ContinuousLinearMap.sub_apply]
    calc ‖(P ^ (2 ^ k + 1) - P ^ (2 ^ k)) (E w)‖ ≤ ‖P ^ (2 ^ k + 1) - P ^ (2 ^ k)‖ * ‖E w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / ((2 ^ k : ℕ) + 1) * ‖w‖ := by
          rw [towerEmbed_norm]
          exact mul_le_mul_of_nonneg_right (pow_succ_sub_pow_le hT hTn _) (norm_nonneg _)
      _ = ‖w‖ / (2 ^ k + 1) := by push_cast; ring
  have hmono : ‖w‖ / ((2 : ℝ) ^ k + 1) ≤ ‖w‖ / ((2 : ℝ) ^ K₀ + 1) := by
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk
    linarith
  have hd : ‖v - transferOp (S 0) w‖ < ε / 3 := by rw [← dist_eq_norm]; exact hvu
  have h1 : ‖P (E (v - transferOp (S 0) w))‖ ≤ ‖v - transferOp (S 0) w‖ := by
    calc ‖P (E (v - transferOp (S 0) w))‖ ≤ ‖P‖ * ‖E (v - transferOp (S 0) w)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v - transferOp (S 0) w‖ := by
          rw [towerEmbed_norm]; exact mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ = _ := one_mul _
  have h2 : ‖E (transferOp (S 0) w - v)‖ = ‖v - transferOp (S 0) w‖ := by
    rw [towerEmbed_norm, norm_sub_rev]
  calc ‖P (E v) - E v‖
      = ‖P (E (v - transferOp (S 0) w)) + (P (E (transferOp (S 0) w)) - E (transferOp (S 0) w))
          + E (transferOp (S 0) w - v)‖ := by
        simp only [map_sub]; congr 1; abel
    _ ≤ ‖P (E (v - transferOp (S 0) w))‖ + ‖P (E (transferOp (S 0) w)) - E (transferOp (S 0) w)‖
          + ‖E (transferOp (S 0) w - v)‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [h2]; linarith [hrate.trans hmono]
    _ = ε := by ring

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.continuum_time_continuity
