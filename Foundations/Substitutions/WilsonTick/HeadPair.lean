import Foundations.Substitutions.WilsonTick.CovSplit

/-! Head-based covariant coefficients: the conditional-covariance bias vanishes exactly.

`CovSplit` leaves a first-moment bias `|C| ≤ 8 L · energy` from coefficients depending on their own link.
That bias is attacked here at its source. A covariant coefficient field is based at a site; at the tail
of `e` it is either independent of `U_e` (tail-based) or the adjoint transport `U_e b_e U_e*` of a field
`b_e` based at the head (head-based). For the head-based case:

* `head_identity`: `⟨x b x*, Im(x s)⟩ = ⟨b, Im(s x)⟩` for unit `x`, imaginary `b`: the tail pairing with
  the transported coefficient is the head-based star pairing.
* `haar_head_zero`: `∫ bare_β(U with U_e = u) ⟨b, Im(s_e u)⟩ dHaar(u) = 0` for every `β` and exterior
  (`s c = ‖s‖` is real): the common-staple cancellation at the head.
* `decor_head`: orthogonality for head pairings with coefficients `b_e` independent of `U_e`.
* `second_moment_abs`: the second-moment block bound for any family of star pairings with the
  one-link cancellation and the gauge-invariant size bound.
* `head_L2`: for covariant coefficients `B̄_e = U_e b_e U_e*` (`b_e` imaginary, independent of `U_e`,
  dependency degree `Δ`), `∫ bare · (Σ_e ⟨B̄_e, S_e⟩)² ≤ 192 Δ B_max ∫ energy · bare`, with no bias term,
  although `B̄_e` depends on `U_e`; per link at running coupling `≤ 192 Δ B_max (24 + log 8π + (3/2) log β)/β`.

So the conditional covariance of head-based covariant coefficients is a mean-zero fluctuation; only a
non-covariant residual of the coefficients contributes the bias of `CovSplit`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere sphere_isometry mulLeftIso mulRightIso)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### The head identity -/

lemma inner_lmul {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (a b : ℍ[ℝ]) : inner ℝ (x * a) (x * b) = inner ℝ a b :=
  (mulLeftIso x hx).inner_map_map a b

lemma inner_rmul {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (a b : ℍ[ℝ]) : inner ℝ (a * x) (b * x) = inner ℝ a b :=
  (mulRightIso x hx).inner_map_map a b

lemma inner_coe_right (q : ℍ[ℝ]) (r : ℝ) : inner ℝ q (r : ℍ[ℝ]) = r * q.re := by
  rw [inner_def]; simp [Quaternion.star_coe, Quaternion.mul_coe_eq_smul]

lemma imQ_coe (r : ℝ) : imQ (r : ℍ[ℝ]) = 0 := by unfold imQ; simp

lemma imQ_zero : imQ (0 : ℍ[ℝ]) = 0 := by unfold imQ; simp

/-- `imQ` as a linear map. -/
def imQL : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun := imQ
  map_add' a b := by unfold imQ; ext <;> simp <;> ring
  map_smul' r a := by unfold imQ; ext <;> simp [Quaternion.re_smul]

/-- **Head identity**: `⟨x b x*, Im(x s)⟩ = ⟨b, Im(s x)⟩`. -/
theorem head_identity {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {b : ℍ[ℝ]} (hb : b.re = 0) (s : ℍ[ℝ]) :
    inner ℝ (x * b * star x) (imQ (x * s)) = inner ℝ b (imQ (s * x)) := by
  have hxs : star x * x = 1 := star_mul_unit hx
  unfold imQ
  rw [inner_sub_right, inner_sub_right, inner_coe_right, inner_coe_right, conj_re hx, hb, mul_zero,
    mul_zero, sub_zero, sub_zero]
  rw [show x * b * star x = x * (b * star x) by noncomm_ring, inner_lmul hx,
    ← inner_rmul hx (b * star x) s, mul_assoc, hxs, mul_one]

/-! ### The common-staple cancellation at the head -/

/-- **Head cancellation under the actual Wilson weight**, every `β`, every exterior. -/
theorem haar_head_zero (hn : 2 ≤ (n : ℕ)) (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n))
    (b : ℍ[ℝ]) :
    ∫ u, bare β (Function.update U e u) * inner ℝ b (imQ (sq U e * (lift u : ℍ[ℝ]))) ∂SUtwo.probHaar = 0 := by
  by_cases hs : sq U e = 0
  · simp [hs, imQ_zero]
  set s := sq U e
  have hn0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  set c : ℍ[ℝ] := ‖s‖⁻¹ • star s
  have hc : ‖c‖ = 1 := by
    simp only [c]; rw [norm_smul, norm_inv, norm_norm, _root_.norm_star, inv_mul_cancel₀ hn0.ne']
  set E0 := Real.exp (-β * (Eout U e + (through e).card))
  have hbare : ∀ x : S3, bare β (Function.update U e (Φ x)) =
      E0 * Real.exp (β * ‖s‖ * inner ℝ (x : ℍ[ℝ]) c) := fun x => by
    rw [bare_update hn β U e (Φ x), pairing_Φ x s _ (stapleSum_q U e)]
    congr 2
    simp only [c, inner_smul_right]; field_simp
  rw [haar_integral]
  simp_rw [hbare, lift_Φ]
  set h : S3 → ℝ := fun x => E0 * Real.exp (β * ‖s‖ * inner ℝ (x : ℍ[ℝ]) c) * inner ℝ b (imQ (s * x))
  have hcv := (sphere_isometry (mulLeftIso c hc)).integral_comp (lmul_emb c hc) h
  have hl : ∀ y : S3, ((lmul c hc y : S3) : ℍ[ℝ]) = c * y := fun y => rfl
  have hin : ∀ y : S3, inner ℝ (c * (y : ℍ[ℝ])) c = (y : ℍ[ℝ]).re := fun y => by
    rw [inner_def]; exact conj_re hc _
  change ∫ y, h (lmul c hc y) ∂σ = ∫ y, h y ∂σ at hcv
  rw [show (∫ x, E0 * Real.exp (β * ‖s‖ * inner ℝ (x : ℍ[ℝ]) c) * inner ℝ b (imQ (s * x)) ∂σ) =
    ∫ y, h y ∂σ from rfl, ← hcv]
  simp only [h, hl, hin]
  let L : ℍ[ℝ] →ₗ[ℝ] ℝ := (innerₛₗ ℝ b).comp (imQL.comp (LinearMap.mulLeft ℝ (s * c)))
  have hL : ∀ y : ℍ[ℝ], L y = inner ℝ b (imQ (s * (c * y))) := fun y => by
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply]; rw [mul_assoc]; rfl
  have hwl := weighted_linear (fun t => E0 * Real.exp (β * ‖s‖ * t))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) L
  simp only [hL, mul_one] at hwl
  have hsc : s * c = ((‖s‖⁻¹ * normSq s : ℝ) : ℍ[ℝ]) := by
    simp only [c]; rw [mul_smul_comm, Quaternion.self_mul_star, Quaternion.smul_coe]
  rw [hsc, imQ_coe, inner_zero_right, mul_zero] at hwl
  rw [mul_eq_zero]; right
  exact hwl

/-! ### An abstract second-moment block bound -/

/-- **Second moment for a family of star pairings** with the one-link cancellation and the size bound. -/
theorem second_moment_abs (Y : Edge (Site n) → Config SUtwo n → ℝ) (hYc : ∀ e, Continuous (Y e))
    (β : ℝ) (hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0)
    {M : ℝ} (hsq : ∀ e U, Y e U ^ 2 ≤ M * ∑ p ∈ through e, SUtwo.price (faceValue U p))
    (hn : 2 ≤ (n : ℕ))
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Y e' (Function.update U e u) = Y e' U) :
    ∫ U, bare β U * (∑ e, Y e U) ^ 2 ∂prior SUtwo n ≤ 4 * Δ * M * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  set A := fun U : Config SUtwo n => ∑ e, ∑ e', if R e e' then Y e U * Y e' U else 0
  set Nn := fun U : Config SUtwo n => ∑ e, ∑ e', if R e e' then 0 else Y e U * Y e' U
  have hsplit : ∀ U, (∑ e, Y e U) ^ 2 = A U + Nn U := fun U => by
    simp only [A, Nn]
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    split_ifs <;> ring
  have cA : Continuous A := continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun e' _ => by
    split_ifs
    · exact (hYc e).mul (hYc e')
    · exact continuous_const
  have cN : Continuous Nn := continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun e' _ => by
    split_ifs
    · exact continuous_const
    · exact (hYc e).mul (hYc e')
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcongr : ∫ U, bare β U * (∑ e, Y e U) ^ 2 ∂prior SUtwo n =
      ∫ U, (bare β U * A U + bare β U * Nn U) ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      show bare β U * (∑ e, Y e U) ^ 2 = _
      rw [hsplit U, mul_add])
  rw [hcongr, integral_add (f := fun U => bare β U * A U) (g := fun U => bare β U * Nn U)
    (int ((bare_cont β).mul cA)) (int ((bare_cont β).mul cN))]
  have hN : ∫ U, bare β U * Nn U ∂prior SUtwo n = 0 := by
    set F : Edge (Site n) → Edge (Site n) → Config SUtwo n → ℝ :=
      fun e e' U => bare β U * (if R e e' then 0 else Y e U * Y e' U) with hFdef
    have cF : ∀ e e', Continuous (F e e') := fun e e' => by
      simp only [hFdef]
      by_cases h : R e e'
      · simp only [h, if_true, mul_zero]; exact continuous_const
      · simp only [h, if_false]; exact (bare_cont β).mul ((hYc e).mul (hYc e'))
    have e1 : ∫ U, bare β U * Nn U ∂prior SUtwo n = ∫ U, ∑ e, ∑ e', F e e' U ∂prior SUtwo n :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by
        show bare β U * (∑ e, ∑ e', if R e e' then 0 else Y e U * Y e' U) = _
        simp only [hFdef, Finset.mul_sum])
    rw [e1, integral_finset_sum (f := fun e U => ∑ e', F e e' U) _
      fun e _ => int (continuous_finset_sum _ fun e' _ => cF e e')]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [integral_finset_sum (f := fun e' U => F e e' U) _ fun e' _ => int (cF e e')]
    refine Finset.sum_eq_zero fun e' _ => ?_
    simp only [hFdef]
    by_cases h : R e e'
    · simp [h]
    · simp only [h, if_false]
      exact hzero e e' (fun he => h (he ▸ hRr e)) (hind e e' h)
  rw [hN, add_zero]
  have hA : ∀ U, A U ≤ 4 * Δ * M * energy U := fun U => by
    have h1 : A U ≤ ∑ e, ∑ e', if R e e' then (Y e U ^ 2 + Y e' U ^ 2) / 2 else 0 :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => by
        split_ifs
        · nlinarith [sq_nonneg (Y e U - Y e' U)]
        · exact le_refl _
    have h2 : (∑ e, ∑ e', if R e e' then (Y e U ^ 2 + Y e' U ^ 2) / 2 else (0 : ℝ)) =
        (1 / 2) * ∑ e, ∑ e', (if R e e' then Y e U ^ 2 else 0) +
          (1 / 2) * ∑ e', ∑ e, (if R e e' then Y e' U ^ 2 else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun e' e => if R e e' then Y e' U ^ 2 else (0 : ℝ)),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> ring
    have hdeg1 : ∀ e, ∑ e', (if R e e' then Y e U ^ 2 else 0) ≤ Δ * Y e U ^ 2 := fun e => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg e) (sq_nonneg _)
    have hdeg2 : ∀ e', ∑ e, (if R e e' then Y e' U ^ 2 else 0) ≤ Δ * Y e' U ^ 2 := fun e' => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : Finset.univ.filter (fun e => R e e') ⊆ Finset.univ.filter (R e') := by
        intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, hRs _ _ he.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg e')
    have h3 : ∑ e, Y e U ^ 2 ≤ M * (4 * energy U) := by
      rw [← local_sum hn U, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => hsq e U
    calc A U ≤ _ := h1
      _ = _ := h2
      _ ≤ (1 / 2) * ∑ e, (Δ : ℝ) * Y e U ^ 2 + (1 / 2) * ∑ e', (Δ : ℝ) * Y e' U ^ 2 := by
          gcongr with e _ e' _
          · exact hdeg1 e
          · exact hdeg2 e'
      _ = Δ * ∑ e, Y e U ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ Δ * (M * (4 * energy U)) := by gcongr
      _ = 4 * Δ * M * energy U := by ring
  calc ∫ U, bare β U * A U ∂prior SUtwo n
      ≤ ∫ U, 4 * Δ * M * (energy U * bare β U) ∂prior SUtwo n :=
        integral_mono (int ((bare_cont β).mul cA))
          (int (continuous_const.mul (energy_cont.mul (bare_cont β)))) fun U => by
            have := mul_le_mul_of_nonneg_left (hA U) (bare_pos β U).le
            linarith [this]
    _ = _ := integral_const_mul _ _

/-! ### Head-based covariant coefficients -/

/-- The head pairing `⟨b_e, Im(s_e U_e)⟩`. -/
def Yhead (b : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (e : Edge (Site n)) (U : Config SUtwo n) : ℝ :=
  inner ℝ (b e U) (imQ (sq U e * (lift (U e) : ℍ[ℝ])))

lemma Yhead_eq (b : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (hb : ∀ e U, (b e U).re = 0)
    (e : Edge (Site n)) (U : Config SUtwo n) :
    Yhead b e U = inner ℝ ((lift (U e) : ℍ[ℝ]) * b e U * star (lift (U e) : ℍ[ℝ]))
      (imQ ((lift (U e) : ℍ[ℝ]) * sq U e)) :=
  (head_identity (lift_norm _) (hb e U) (sq U e)).symm

lemma Yhead_cont (b : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (hbc : ∀ e, Continuous (b e))
    (e : Edge (Site n)) : Continuous (Yhead b e) := by
  unfold Yhead imQ
  have hz : Continuous fun U : Config SUtwo n => sq U e * (lift (U e) : ℍ[ℝ]) :=
    (sq_cont e).mul (continuous_subtype_val.comp (lift_cont.comp (continuous_apply e)))
  exact (hbc e).inner (hz.sub ((Quaternion.continuous_coe).comp (Quaternion.continuous_re.comp hz)))

lemma imQ_head_sq (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) :
    ‖imQ (sq U e * (lift (U e) : ℍ[ℝ]))‖ ^ 2 ≤ 48 * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have hS := S_sq_le hn U e
  have hs24 : ‖sq U e‖ ≤ 24 := (sq_norm_le U e).trans (by exact_mod_cast card_through_le e)
  have hL : 0 ≤ ∑ p ∈ through e, SUtwo.price (faceValue U p) :=
    Finset.sum_nonneg fun p _ => (Gauge.price_range SUtwo _).1
  have hnorm : ‖imQ (sq U e * (lift (U e) : ℍ[ℝ]))‖ ^ 2 =
      ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 := by
    set x : ℍ[ℝ] := ((lift (U e) : S3) : ℍ[ℝ])
    set s := sq U e
    have h1 := SU2.norm_sq_eq (imQ (s * x))
    have h2 := SU2.norm_sq_eq (s * x)
    have h3 := SU2.norm_sq_eq (x * s)
    have hn1 : ‖s * x‖ = ‖x * s‖ := by rw [norm_mul, norm_mul, mul_comm]
    have hre : (s * x).re = (x * s).re := re_cyc s x
    have hc : (imQ (s * x)).re = 0 ∧ (imQ (s * x)).imI = (s * x).imI ∧
        (imQ (s * x)).imJ = (s * x).imJ ∧ (imQ (s * x)).imK = (s * x).imK := by unfold imQ; simp
    rw [Fin.sum_univ_three]
    show _ = (x * s).imI ^ 2 + (x * s).imJ ^ 2 + (x * s).imK ^ 2
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at h1
    rw [hn1] at h2
    have hre2 : (s * x).re ^ 2 = (x * s).re ^ 2 := by rw [hre]
    rw [show ((0 : ℝ)) ^ 2 = 0 by norm_num, zero_add] at h1
    linarith [h1, h2, h3, hre2]
  rw [hnorm]
  calc _ ≤ 2 * ‖sq U e‖ * ∑ p ∈ through e, SUtwo.price (faceValue U p) := hS
    _ ≤ 2 * 24 * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by gcongr
    _ = _ := by ring

/-- **Orthogonality for head pairings.** -/
theorem decor_head (hn : 2 ≤ (n : ℕ)) (β : ℝ) (b : Edge (Site n) → Config SUtwo n → ℍ[ℝ])
    (hbc : ∀ e, Continuous (b e)) (e : Edge (Site n)) {G : Config SUtwo n → ℝ} (hGc : Continuous G)
    (hbi : ∀ U u, b e (Function.update U e u) = b e U) (hG : ∀ U u, G (Function.update U e u) = G U) :
    ∫ U, bare β U * (Yhead b e U * G U) ∂prior SUtwo n = 0 := by
  have hcont : Continuous fun U : Config SUtwo n => bare β U * (Yhead b e U * G U) :=
    (bare_cont β).mul ((Yhead_cont b hbc e).mul hGc)
  rw [integral_split e hcont]
  have hin : ∀ U : Config SUtwo n, ∫ u, bare β (Function.update U e u) *
      (Yhead b e (Function.update U e u) * G (Function.update U e u)) ∂SUtwo.probHaar = 0 := by
    intro U
    have e3 : ∀ u, bare β (Function.update U e u) *
        (Yhead b e (Function.update U e u) * G (Function.update U e u)) =
        G U * (bare β (Function.update U e u) * inner ℝ (b e U) (imQ (sq U e * (lift u : ℍ[ℝ])))) :=
      fun u => by
        unfold Yhead
        rw [hG, hbi, Function.update_self, sq_self hn]; ring
    simp_rw [e3]
    rw [integral_const_mul, haar_head_zero hn β U e (b e U), mul_zero]
  simp_rw [hin]
  exact integral_zero _ _

/-- **Head-based covariant block bound**: no conditional-covariance bias. -/
theorem head_L2 (hn : 2 ≤ (n : ℕ)) (β : ℝ) (b : Edge (Site n) → Config SUtwo n → ℍ[ℝ])
    (hbc : ∀ e, Continuous (b e)) (hbi : ∀ e U u, b e (Function.update U e u) = b e U)
    {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hB : ∀ e U, ‖b e U‖ ^ 2 ≤ Bm)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Yhead b e' (Function.update U e u) = Yhead b e' U) :
    ∫ U, bare β U * (∑ e, Yhead b e U) ^ 2 ∂prior SUtwo n ≤
      192 * Δ * Bm * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  have hsq : ∀ e U, Yhead b e U ^ 2 ≤ (48 * Bm) * ∑ p ∈ through e, SUtwo.price (faceValue U p) :=
    fun e U => by
      unfold Yhead
      have h1 := real_inner_le_norm (b e U) (imQ (sq U e * (lift (U e) : ℍ[ℝ])))
      have h1' := abs_real_inner_le_norm (b e U) (imQ (sq U e * (lift (U e) : ℍ[ℝ])))
      have h2 := imQ_head_sq hn U e
      have hsq1 : inner ℝ (b e U) (imQ (sq U e * (lift (U e) : ℍ[ℝ]))) ^ 2 ≤
          ‖b e U‖ ^ 2 * ‖imQ (sq U e * (lift (U e) : ℍ[ℝ]))‖ ^ 2 := by
        rw [← mul_pow]; exact (sq_le_sq.mpr (h1'.trans_eq (abs_of_nonneg (by positivity)).symm))
      calc _ ≤ _ := hsq1
        _ ≤ Bm * (48 * ∑ p ∈ through e, SUtwo.price (faceValue U p)) :=
            mul_le_mul (hB e U) h2 (sq_nonneg _) hBm0
        _ = _ := by ring
  have h := second_moment_abs (Yhead b) (Yhead_cont b hbc) β
    (fun e e' _ hG => decor_head hn β b hbc e (Yhead_cont b hbc e') (hbi e) hG) hsq hn R hRr hRs hdeg hind
  calc _ ≤ 4 * Δ * (48 * Bm) * ∫ U, energy U * bare β U ∂prior SUtwo n := h
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
