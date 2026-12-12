import Foundations.Substitutions.WilsonTick.BlockProj

/-! Upper bound on the exact shared-exterior loss through the actual Wilson plaquette prices.

With `Q_B f = f - E_B f` (`E_B = blockMean β B`) and the shared-exterior coupling `Γ_B`
(`Γ_squared_loss`: `E_Γ (f U - f V)² = 2 ‖Q_B f‖²`):

* `link_move`: if `U, V` differ only on the link `e = flink p k`, then
  `‖q_k(U) - q_k(V)‖² ≤ 4 (price_p U + price_p V)` (exact plaquette identity, no staple division).
* `loss_by_price`: if `(f U - f V)² ≤ Σ_{p∈P} c_p (price_p U + price_p V)` whenever `U, V` agree off `B`,
  then `‖Q_B f‖² ≤ (Σ c_p) R(β)` under the actual Wilson law, `β ≥ 1`, uniformly in `n`.
* `link_loss`: for `f` with link-Lipschitz constant `L` at `e`, `‖Q_e f‖² ≤ 4 L² R(β)`.

Together with the one-link lower bound of `BridgeVariance` (order `1/β²` for a probe using the link
once) this pins the per-link fast loss between polynomial orders in `1/β`; it never exceeds
`4 L² R(β)`, `R(β) = (96 + 4 log 8π + 6 log β)/β → 0` along the running coupling.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-- Moving one link of a plaquette costs at most the two plaquette prices. -/
theorem link_move (hn : 2 ≤ (n : ℕ)) (p : Face (Per n)) (k : Fin 4) {U V : Cf}
    (hUV : ∀ e, e ≠ flink p k → U e = V e) :
    ‖qread U p k - qread V p k‖ ^ 2 ≤
      4 * (SUtwo.price (faceValue U p) + SUtwo.price (faceValue V p)) := by
  have hq : ∀ j, j ≠ k → qread U p j = qread V p j := fun j hj => by
    unfold qread
    rw [hUV (flink p j) fun h => hj (flink_inj hn p h)]
  have hnorm : ∀ j, ‖qread U p j‖ = 1 := fun j => qread_norm U p j
  have key : ‖fq U p - fq V p‖ = ‖qread U p k - qread V p k‖ := by
    fin_cases k
    · have e : fq U p - fq V p = (qread U p 0 - qread V p 0) * (qread U p 1 * qread U p 2 * qread U p 3) := by
        unfold fq
        rw [hq 1 (by decide), hq 2 (by decide), hq 3 (by decide)]; noncomm_ring
      rw [e, norm_mul, norm_mul, norm_mul, hnorm, hnorm, hnorm]; simp
    · have e : fq U p - fq V p = qread U p 0 * (qread U p 1 - qread V p 1) * (qread U p 2 * qread U p 3) := by
        unfold fq
        rw [hq 0 (by decide), hq 2 (by decide), hq 3 (by decide)]; noncomm_ring
      rw [e, norm_mul, norm_mul, norm_mul, hnorm, hnorm, hnorm]; simp
    · have e : fq U p - fq V p = (qread U p 0 * qread U p 1) * (qread U p 2 - qread V p 2) * qread U p 3 := by
        unfold fq
        rw [hq 0 (by decide), hq 1 (by decide), hq 3 (by decide)]; noncomm_ring
      rw [e, norm_mul, norm_mul, norm_mul, hnorm, hnorm, hnorm]; simp
    · have e : fq U p - fq V p = (qread U p 0 * qread U p 1 * qread U p 2) * (qread U p 3 - qread V p 3) := by
        unfold fq
        rw [hq 0 (by decide), hq 1 (by decide), hq 2 (by decide)]; noncomm_ring
      rw [e, norm_mul, norm_mul, norm_mul, hnorm, hnorm, hnorm]; simp
  have htri : ‖fq U p - fq V p‖ ≤ ‖fq U p - 1‖ + ‖fq V p - 1‖ := by
    have := norm_sub_le (fq U p - 1) (fq V p - 1)
    rwa [sub_sub_sub_cancel_right] at this
  have h1 := face_price U p
  have h2 := face_price V p
  rw [← key]
  nlinarith [norm_nonneg (fq U p - fq V p), norm_nonneg (fq U p - 1), norm_nonneg (fq V p - 1),
    sq_nonneg (‖fq U p - 1‖ - ‖fq V p - 1‖)]

/-- The oriented read and the link value move by the same amount. -/
lemma qread_move (p : Face (Per n)) (k : Fin 4) (U V : Cf) :
    ‖qread U p k - qread V p k‖ = ‖(lift (U (flink p k)) : ℍ[ℝ]) - lift (V (flink p k))‖ := by
  unfold qread
  split_ifs
  · rw [← star_sub, _root_.norm_star]
  · rfl

/-- **Loss bounded by plaquette prices** under the actual Wilson law. -/
theorem loss_by_price {β : ℝ} (hβ : 1 ≤ β) (B : Finset (Edge (Site n))) {f : Cf → ℝ}
    (hf : Continuous f) (P : Finset (Face (Per n))) (c : Face (Per n) → ℝ) (hc : ∀ p, 0 ≤ c p)
    (h : ∀ U V : Cf, (∀ e, e ∉ B → U e = V e) →
      (f U - f V) ^ 2 ≤ ∑ p ∈ P, c p * (SUtwo.price (faceValue U p) + SUtwo.price (faceValue V p))) :
    ∫ W, (f W - blockMean β B f W) ^ 2 ∂wmeas β ≤
      (∑ p ∈ P, c p) * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  set R := (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β
  have hloss := Γ_squared_loss β B hf
  let G : Cf × Cf → ℝ := fun z => (f z.1 - f z.2) ^ 2
  let H : Cf × Cf → ℝ := fun z =>
    ∑ p ∈ P, c p * (SUtwo.price (faceValue z.1 p) + SUtwo.price (faceValue z.2 p))
  have hG : Continuous G := ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2
  have hpc : ∀ p, Continuous fun z : Cf × Cf =>
      SUtwo.price (faceValue z.1 p) + SUtwo.price (faceValue z.2 p) := fun p =>
    ((face_cont p).comp continuous_fst).add ((face_cont p).comp continuous_snd)
  have hH : Continuous H := continuous_finset_sum _ fun p _ => continuous_const.mul (hpc p)
  have hint : ∀ {K : Cf × Cf → ℝ}, Continuous K → Integrable K (GammaB β B) := fun hK =>
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- pointwise bound on the support of the coupling
  have hae : ∀ᵐ z ∂GammaB β B, G z ≤ H z := by
    unfold GammaB
    rw [ae_map_iff (psiB_cont B).measurable.aemeasurable (isClosed_le hG hH).measurableSet]
    exact Filter.Eventually.of_forall fun w => h _ _ fun e he => Γ_shared B w e he
  have hmono : ∫ z, G z ∂GammaB β B ≤ ∫ z, H z ∂GammaB β B := integral_mono_ae (hint hG) (hint hH) hae
  have hHval : ∫ z, H z ∂GammaB β B =
      ∑ p ∈ P, c p * (2 * ∫ U, SUtwo.price (faceValue U p) ∂wmeas β) := by
    show ∫ z, (∑ p ∈ P, c p * (SUtwo.price (faceValue z.1 p) + SUtwo.price (faceValue z.2 p)))
      ∂GammaB β B = _
    rw [integral_finset_sum (f := fun p (z : Cf × Cf) => c p * (SUtwo.price (faceValue z.1 p) +
      SUtwo.price (faceValue z.2 p))) _ fun p _ => hint (continuous_const.mul (hpc p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul,
      integral_add (f := fun z : Cf × Cf => SUtwo.price (faceValue z.1 p))
        (g := fun z : Cf × Cf => SUtwo.price (faceValue z.2 p))
        (hint ((face_cont p).comp continuous_fst)) (hint ((face_cont p).comp continuous_snd)),
      Γ_marg β B (f := fun U => SUtwo.price (faceValue U p)) (face_cont p),
      Γ_marg_snd β B (f := fun U => SUtwo.price (faceValue U p)) (face_cont p)]
    ring
  have hbound : ∑ p ∈ P, c p * (2 * ∫ U, SUtwo.price (faceValue U p) ∂wmeas β) ≤
      ∑ p ∈ P, c p * (2 * R) :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (by linarith [price_wmean hβ p]) (hc p)
  have : ∑ p ∈ P, c p * (2 * R) = 2 * ((∑ p ∈ P, c p) * R) := by
    rw [← Finset.sum_mul]; ring
  change ∫ z, G z ∂GammaB β B = _ at hloss
  linarith

/-- **Per-link loss**: a link-Lipschitz observable loses at most `4 L² R(β)` in one link heat bath. -/
theorem link_loss (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) {f : Cf → ℝ} (hf : Continuous f)
    (p : Face (Per n)) (k : Fin 4) {L : ℝ}
    (hL : ∀ U V : Cf, (∀ e, e ≠ flink p k → U e = V e) →
      |f U - f V| ≤ L * ‖(lift (U (flink p k)) : ℍ[ℝ]) - lift (V (flink p k))‖) :
    ∫ W, (f W - blockMean β {flink p k} f W) ^ 2 ∂wmeas β ≤
      4 * L ^ 2 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  have h := loss_by_price hβ {flink p k} hf {p} (fun _ => 4 * L ^ 2) (fun _ => by positivity)
    (fun U V hUV => by
      have hUV' : ∀ e, e ≠ flink p k → U e = V e := fun e he =>
        hUV e (by simpa using he)
      have h1 := hL U V hUV'
      have h2 := link_move hn p k hUV'
      rw [qread_move] at h2
      have h3 : (f U - f V) ^ 2 ≤ (L * ‖(lift (U (flink p k)) : ℍ[ℝ]) - lift (V (flink p k))‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [Finset.sum_singleton]
      nlinarith [sq_nonneg L])
  simpa using h

/-- **Dirichlet form of the single-link sweep** `H = Σ_e Q_e`, bounded above under the Wilson law:
`Σ_e ‖Q_e f‖² ≤ 4 R(β) Σ_e L_e²`. Hence the sweep gap on `f` is at most `4 R(β) Σ_e L_e² / ‖f - E f‖²`. -/
theorem dirichlet_le (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) {f : Cf → ℝ} (hf : Continuous f)
    (L : Edge (Site n) → ℝ)
    (hL : ∀ e (U V : Cf), (∀ e', e' ≠ e → U e' = V e') →
      |f U - f V| ≤ L e * ‖(lift (U e) : ℍ[ℝ]) - lift (V e)‖) :
    ∑ e, ∫ W, (f W - blockMean β {e} f W) ^ 2 ∂wmeas β ≤
      4 * (∑ e, L e ^ 2) * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  obtain ⟨p, hp⟩ := through_nonempty e
  have hk := pos_spec e p hp
  have h := link_loss hn hβ hf p (pos e p) (L := L e) (fun U V hUV => by
    rw [hk] at hUV ⊢; exact hL e U V hUV)
  rw [hk] at h
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
