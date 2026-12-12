import Foundations.Substitutions.WilsonTick.SignedBlock

/-! The covariant signed block curvature through the actual Wilson pairing.

`SignedBlock.signed_block_actual` splits the block curvature into a linear term, the nonlinear
plaquette remainder `ρ_p` and a corner-rotation term. The last two are bounded through the link
deviations `‖q_i - 1‖`, which are gauge variant: under the gauge-invariant Wilson measure they are
`O(1)`, not `O(log β/β)`. The comparison is changed at exactly this term.

**Covariant coefficients.** At the link `e_k = flink p k` the field strength is
`F^{e_k}_p = sgn_k · g_k* (Im fq_p) g_k` (`based_Q`, `bhol_conj`), a rotation of the base-corner field
by the prefix `g_k` of the reads. Taking the plaquette coefficient at `e_k` covariantly, `g_k* B_p g_k`,
the rotation is absorbed exactly:
* `cov_block`: `Σ_e Σ_{p ∋ e} ⟨g* B_p g - B̄_e, F^e_p⟩ = -Σ_p ⟨curl^U B̄ (p), Im fq_p⟩`, with
  `curl^U B̄ (p) = Σ_k sgn_k g_k B̄_{e_k} g_k*`, the covariant curl of the star coefficient transported to
  the base corner by the actual reads. `B_p` cancels; the singlet (covariantly constant) channel
  cancels; there is no remainder.
* `imQ_sq_le`: `‖Im fq_p‖² ≤ 2 · price_p` (gauge invariant).
* `cov_block_bound`: `|Σ_p ⟨curl^U B̄, Im fq⟩| ≤ ‖curl^U B̄‖_{ℓ²} · √(2 · energy)`.
* `cov_block_mean`: under the actual Wilson measure, if `‖curl^U B̄‖²_{ℓ²} ≤ M` for all `U`, then
  `E_β|Σ_p ⟨curl^U B̄, Im fq⟩| ≤ √M · √(2 (16 N_p + N_l (log 8π + (3/2) log β)) / β)` for `β ≥ 1`,
  uniformly in the torus size.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Imaginary parts and conjugation -/

/-- The imaginary part as a quaternion. -/
def imQ (q : ℍ[ℝ]) : ℍ[ℝ] := q - (q.re : ℍ[ℝ])

lemma imQ_star (q : ℍ[ℝ]) : imQ (star q) = -imQ q := by
  unfold imQ; ext <;> simp

lemma imQ_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (q : ℍ[ℝ]) :
    imQ (star g * q * g) = star g * imQ q * g := by
  have hre : (star g * q * g).re = q.re := by
    have := conj_re (b := star g) (by rw [_root_.norm_star, hg]) q
    rwa [star_star] at this
  have hc : star g * ((q.re : ℝ) : ℍ[ℝ]) * g = (q.re : ℍ[ℝ]) := by
    rw [← Quaternion.coe_commutes, mul_assoc, star_mul_unit hg, mul_one]
  unfold imQ
  rw [hre, mul_sub, sub_mul, hc]

lemma inner_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (X Y : ℍ[ℝ]) :
    inner ℝ (star g * X * g) (star g * Y * g) = inner ℝ X Y := by
  have h' : ‖star g‖ = 1 := by rw [_root_.norm_star, hg]
  have := (conjIso (star g) h').inner_map_map X Y
  change inner ℝ (star g * X * star (star g)) (star g * Y * star (star g)) = _ at this
  rwa [star_star] at this

lemma inner_move {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (X Y : ℍ[ℝ]) :
    inner ℝ X (star g * Y * g) = inner ℝ (g * X * star g) Y := by
  have h := inner_conj hg (g * X * star g) Y
  rw [show star g * (g * X * star g) * g = (star g * g) * X * (star g * g) by noncomm_ring,
    star_mul_unit hg, one_mul, mul_one] at h
  exact h

/-! ### The field strength at a link as a rotated base-corner field -/

/-- The prefix of reads conjugating `fq` into the cyclic product starting at `j`. -/
def pre (U : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) : ℍ[ℝ] :=
  ![1, qread U p 0, qread U p 0 * qread U p 1, qread U p 0 * qread U p 1 * qread U p 2] j

lemma pre_norm (U : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) : ‖pre U p j‖ = 1 := by
  have hn : ∀ k, ‖qread U p k‖ = 1 := qread_norm U p
  fin_cases j <;> simp [pre, norm_mul, hn]

theorem cycR_conj (U : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) :
    cycR U p j = star (pre U p j) * fq U p * pre U p j := by
  have hs : ∀ k, star (qread U p k) * qread U p k = 1 := fun k => star_mul_unit (qread_norm U p k)
  fin_cases j
  · simp [cycR, fq, pre]
  · show cycR U p 1 = star (qread U p 0) * fq U p * qread U p 0
    simp only [cycR, fq]
    rw [show star (qread U p 0) * (qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3) *
      qread U p 0 = (star (qread U p 0) * qread U p 0) * qread U p 1 * qread U p 2 * qread U p 3 *
        qread U p 0 by noncomm_ring, hs, one_mul]
    rfl
  · show cycR U p 2 = star (qread U p 0 * qread U p 1) * fq U p * (qread U p 0 * qread U p 1)
    simp only [cycR, fq, star_mul]
    rw [show star (qread U p 1) * star (qread U p 0) *
      (qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3) * (qread U p 0 * qread U p 1) =
      star (qread U p 1) * (star (qread U p 0) * qread U p 0) * qread U p 1 * qread U p 2 *
        qread U p 3 * qread U p 0 * qread U p 1 by noncomm_ring, hs, mul_one, hs, one_mul]
    rfl
  · show cycR U p 3 = star (qread U p 0 * qread U p 1 * qread U p 2) * fq U p *
      (qread U p 0 * qread U p 1 * qread U p 2)
    simp only [cycR, fq, star_mul]
    rw [show star (qread U p 2) * (star (qread U p 1) * star (qread U p 0)) *
      (qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3) * (qread U p 0 * qread U p 1 * qread U p 2) =
      star (qread U p 2) * (star (qread U p 1) * ((star (qread U p 0) * qread U p 0) * qread U p 1)) *
        qread U p 2 * qread U p 3 * qread U p 0 * qread U p 1 * qread U p 2 by noncomm_ring,
      hs, one_mul, hs, mul_one, hs, one_mul]
    rfl

/-- The base-corner transport for the link at position `k`. -/
def bpre (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] :=
  if (fsteps p k).neg then pre U p (k + 1) else pre U p k

lemma bpre_norm (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ‖bpre U p k‖ = 1 := by
  unfold bpre; split_ifs <;> exact pre_norm U p _

lemma bhol_conj (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    bhol U p k = star (bpre U p k) * fq U p * bpre U p k := by
  unfold bhol bpre; split_ifs <;> exact cycR_conj U p _

/-- `U_e W_p` is the based holonomy or its inverse. -/
theorem based_Q (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    (lift (U (flink p k)) : ℍ[ℝ]) * squat U p k =
      if (fsteps p k).neg then star (bhol U p k) else bhol U p k := by
  obtain ⟨e2, e3, e4⟩ := fin4_more k
  unfold bhol
  cases h : (fsteps p k).neg
  · have hq : qread U p k = lift (U (flink p k)) := by unfold qread; rw [h]; rfl
    simp only [squat, h, Bool.false_eq_true, if_false]
    unfold cycR; rw [hq]; simp only [mul_assoc]
  · have hq : qread U p k = star (lift (U (flink p k)) : ℍ[ℝ]) := by unfold qread; rw [h]; rfl
    simp only [squat, h, if_true]
    have hx : (lift (U (flink p k)) : ℍ[ℝ]) = star (qread U p k) := by rw [hq, star_star]
    rw [hx, ← star_mul]
    unfold cycR
    rw [e2, e3, e4]

/-- **The field strength at `e_k`**: `Im(U_e W_p) = sgn_k · g_k* (Im fq) g_k`. -/
theorem F_rot (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    imQ ((lift (U (flink p k)) : ℍ[ℝ]) * squat U p k) =
      sgn p k • (star (bpre U p k) * imQ (fq U p) * bpre U p k) := by
  rw [based_Q, ← imQ_conj (bpre_norm U p k), ← bhol_conj]
  unfold sgn
  split_ifs
  · rw [imQ_star, neg_one_smul]
  · rw [one_smul]

/-! ### The covariant block identity -/

/-- The covariant curl of the star coefficients, transported to the base corner. -/
def curlU (U : Config SUtwo n) (Bb : Edge (Site n) → ℍ[ℝ]) (p : Face (Per n)) : ℍ[ℝ] :=
  ∑ k, sgn p k • (bpre U p k * Bb (flink p k) * star (bpre U p k))

/-- **Covariant signed block identity** (exact; no remainder). -/
theorem cov_block (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (B : Face (Per n) → ℍ[ℝ])
    (Bb : Edge (Site n) → ℍ[ℝ]) :
    ∑ e, ∑ p ∈ through e, inner ℝ (star (bpre U p (pos e p)) * B p * bpre U p (pos e p) - Bb e)
        (imQ ((lift (U e) : ℍ[ℝ]) * squat U p (pos e p))) =
      -∑ p, inner ℝ (curlU U Bb p) (imQ (fq U p)) := by
  have hF : ∀ e, ∀ p ∈ through e,
      inner ℝ (star (bpre U p (pos e p)) * B p * bpre U p (pos e p) - Bb e)
        (imQ ((lift (U e) : ℍ[ℝ]) * squat U p (pos e p))) =
      inner ℝ (star (bpre U p (pos e p)) * B p * bpre U p (pos e p) - Bb e)
        (sgn p (pos e p) • (star (bpre U p (pos e p)) * imQ (fq U p) * bpre U p (pos e p))) := by
    intro e p hp
    have := F_rot U p (pos e p)
    rw [pos_spec e p hp] at this
    rw [this]
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp => hF e p hp]
  rw [double_count hn (fun e p => inner ℝ (star (bpre U p (pos e p)) * B p * bpre U p (pos e p) - Bb e)
    (sgn p (pos e p) • (star (bpre U p (pos e p)) * imQ (fq U p) * bpre U p (pos e p))))]
  simp only [pos_flink hn]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : ∀ k : Fin 4, inner ℝ (star (bpre U p k) * B p * bpre U p k - Bb (flink p k))
      (sgn p k • (star (bpre U p k) * imQ (fq U p) * bpre U p k)) =
      sgn p k * inner ℝ (B p) (imQ (fq U p)) -
        sgn p k * inner ℝ (bpre U p k * Bb (flink p k) * star (bpre U p k)) (imQ (fq U p)) := by
    intro k
    rw [real_inner_smul_right, inner_sub_left, inner_conj (bpre_norm U p k),
      inner_move (bpre_norm U p k)]
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_sgn,
    zero_mul, zero_sub]
  unfold curlU
  rw [sum_inner]
  simp only [real_inner_smul_left]

/-! ### Gauge-invariant bound and the Wilson pairing -/

lemma imQ_sq_le (U : Config SUtwo n) (p : Face (Per n)) :
    ‖imQ (fq U p)‖ ^ 2 ≤ 2 * SUtwo.price (faceValue U p) := by
  have hfp := face_price U p
  have hn := fq_norm U p
  have h1 := SU2.norm_sq_eq (fq U p)
  have h2 := SU2.norm_sq_eq (imQ (fq U p))
  have hc : (imQ (fq U p)).re = 0 ∧ (imQ (fq U p)).imI = (fq U p).imI ∧
      (imQ (fq U p)).imJ = (fq U p).imJ ∧ (imQ (fq U p)).imK = (fq U p).imK := by
    unfold imQ; simp
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at h2
  rw [hn] at h1
  have h3 := norm_sub_sq_real (fq U p) 1
  rw [hn, norm_one, inner_def] at h3
  simp only [star_one, mul_one] at h3
  rw [h3] at hfp
  nlinarith [sq_nonneg (1 - (fq U p).re)]

/-- **Pointwise gauge-invariant bound**: `|Σ_p ⟨curl^U B̄, Im fq⟩| ≤ ‖curl^U B̄‖ √(2 energy)`. -/
theorem cov_block_bound (U : Config SUtwo n) (Bb : Edge (Site n) → ℍ[ℝ]) :
    |∑ p, inner ℝ (curlU U Bb p) (imQ (fq U p))| ≤
      √(∑ p, ‖curlU U Bb p‖ ^ 2) * √(2 * energy U) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ p, |inner ℝ (curlU U Bb p) (imQ (fq U p))| ≤
      √(‖curlU U Bb p‖ ^ 2) * √(‖imQ (fq U p)‖ ^ 2) := fun p => by
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  refine (sqrt_cs Finset.univ _ _ (fun p => sq_nonneg _) (fun p => sq_nonneg _)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  unfold energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => imQ_sq_le U p

/-- **Through the actual Wilson pairing at running coupling**: for `β ≥ 1` and covariant curls
bounded by `M` in `ℓ²`,
`E_β|Σ_p ⟨curl^U B̄, Im fq⟩| ≤ √M · √(2 (16 N_p + N_l (log 8π + (3/2) log β)) / β)`. -/
theorem cov_block_mean {β : ℝ} (hβ : 1 ≤ β) (Bb : Edge (Site n) → ℍ[ℝ]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ U : Config SUtwo n, ∑ p, ‖curlU U Bb p‖ ^ 2 ≤ M) :
    (∫ U, |∑ p, inner ℝ (curlU U Bb p) (imQ (fq U p))| * bare β U ∂prior SUtwo n) /
        partition SUtwo n β ≤
      √M * √(2 * ((16 * (Fintype.card (Face (Per n)) : ℝ) + (Fintype.card (Edge (Site n)) : ℝ) *
        (Real.log (8 * π) + 3 / 2 * Real.log β)) / β)) := by
  set Eb := (16 * (Fintype.card (Face (Per n)) : ℝ) + (Fintype.card (Edge (Site n)) : ℝ) *
    (Real.log (8 * π) + 3 / 2 * Real.log β)) / β
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hpt : ∀ U : Config SUtwo n, |∑ p, inner ℝ (curlU U Bb p) (imQ (fq U p))| * bare β U ≤
      √M / 2 * (√(8 * energy U) * bare β U) := fun U => by
    have hb := cov_block_bound U Bb
    have h8 : √(8 * energy U) = 2 * √(2 * energy U) := by
      rw [show 8 * energy U = 2 ^ 2 * (2 * energy U) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hs : √(∑ p, ‖curlU U Bb p‖ ^ 2) ≤ √M := Real.sqrt_le_sqrt (hM U)
    have := mul_le_mul hs (le_refl (√(2 * energy U))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [h8]
    have hbare := (bare_pos β U).le
    nlinarith [mul_le_mul_of_nonneg_right (hb.trans this) hbare]
  have hint : Integrable (fun U : Config SUtwo n => √M / 2 * (√(8 * energy U) * bare β U))
      (prior SUtwo n) :=
    ((continuous_const.mul ((continuous_const.mul energy_cont).sqrt.mul (bare_cont β)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun U => mul_nonneg (abs_nonneg _) (bare_pos β U).le) hint
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hmono
  have hE := sqrt_energy_mean (n := n) hβ
  have h82 : √(8 * Eb) = 2 * √(2 * Eb) := by
    rw [show 8 * Eb = 2 ^ 2 * (2 * Eb) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h82] at hE
  rw [div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at hE
  have hsM := Real.sqrt_nonneg M
  nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ √M / 2)]

end

end Foundations.Substitutions.WilsonTick.Orient
