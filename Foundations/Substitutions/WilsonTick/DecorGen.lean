import Foundations.Substitutions.WilsonTick.Decor

/-! Decorrelation with configuration-dependent (covariant) coefficients.

`Decor` uses deterministic star coefficients; `Σ_e ⟨B̄_e, S_e⟩` is then gauge variant. A gauge-quotiented
comparison needs coefficients that transform covariantly, hence depend on the configuration. Here the
second-moment bound is proved for coefficients `B̄_e(U)` with an arbitrary dependency relation `R`:

* `decor_gen`: if `B̄_e` and `G` do not depend on `U_e`, then `E_W[⟨B̄_e, S_e⟩ · G] = 0`.
* `second_moment_gen`: if, for `¬ R e e'`, `B̄_e` and the pairing at `e'` do not depend on `U_e`, `R` is
  symmetric with degree `≤ Δ`, and `|B̄_e|² ≤ B_max`, then
  `∫ bare · (Σ_e ⟨B̄_e(U), S_e⟩)² ≤ 192 Δ B_max ∫ energy · bare`.
  Deterministic coefficients are the case `R = adj`, `Δ = 96` (`Decor.second_moment`).

Consequence (stated, not formalized): covariant coefficients obtained by parallel transport over range `r`
have dependency degree `Δ ∼ r⁴`; the block bound becomes `√(Δ N log β/β) |B̄|`, which at `r ∼ m`, `N ∼ m⁴`
exceeds the slow-mode rate by `m²√(log β/β)`. The transport range of the covariant coefficients is the
term that degrades; coefficients must be covariant with `O(1)` range.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The star pairing with configuration-dependent coefficients. -/
def SpairG (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ) (e : Edge (Site n)) (V : Config SUtwo n) : ℝ :=
  ∑ a : Fin 3, Bb e V a * imL a ((lift (V e) : ℍ[ℝ]) * sq V e)

lemma SpairG_cont (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ)
    (hB : ∀ e a, Continuous fun U => Bb e U a) (e : Edge (Site n)) : Continuous (SpairG Bb e) := by
  unfold SpairG
  refine continuous_finset_sum _ fun a _ => (hB e a).mul ?_
  exact (imL a).continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp (lift_cont.comp (continuous_apply e))).mul (sq_cont e))

/-- **Orthogonality with configuration-dependent coefficients.** -/
theorem decor_gen (hn : 2 ≤ (n : ℕ)) (β : ℝ) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ)
    (hBc : ∀ e a, Continuous fun U => Bb e U a) (e : Edge (Site n)) {G : Config SUtwo n → ℝ}
    (hGc : Continuous G) (hB : ∀ U u, Bb e (Function.update U e u) = Bb e U)
    (hG : ∀ U u, G (Function.update U e u) = G U) :
    ∫ U, bare β U * (SpairG Bb e U * G U) ∂prior SUtwo n = 0 := by
  have hcont : Continuous fun U : Config SUtwo n => bare β U * (SpairG Bb e U * G U) :=
    (bare_cont β).mul ((SpairG_cont Bb hBc e).mul hGc)
  rw [integral_split e hcont]
  have hin : ∀ U : Config SUtwo n, ∫ u, bare β (Function.update U e u) *
      (SpairG Bb e (Function.update U e u) * G (Function.update U e u)) ∂SUtwo.probHaar = 0 := by
    intro U
    have e3 : ∀ u, bare β (Function.update U e u) *
        (SpairG Bb e (Function.update U e u) * G (Function.update U e u)) =
        ∑ a : Fin 3, (G U * Bb e U a) *
          (bare β (Function.update U e u) * imL a ((lift u : ℍ[ℝ]) * sq U e)) := fun u => by
      unfold SpairG
      rw [hG, hB, Function.update_self, sq_self hn, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [e3]
    have hc : ∀ a : Fin 3, Continuous fun u : SUtwo.El =>
        bare β (Function.update U e u) * imL a ((lift u : ℍ[ℝ]) * sq U e) := fun a =>
      ((bare_cont β).comp (continuous_const.update e continuous_id)).mul
        ((imL a).continuous_of_finiteDimensional.comp
          ((continuous_subtype_val.comp lift_cont).mul continuous_const))
    rw [integral_finset_sum _ fun a _ => ((hc a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
    exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, haar_star_zero hn β U e a, mul_zero]
  simp_rw [hin]
  exact integral_zero _ _

lemma SpairG_sq (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ) {Bm : ℝ}
    (hB : ∀ e U, ∑ a, Bb e U a ^ 2 ≤ Bm) (U : Config SUtwo n) (e : Edge (Site n)) :
    SpairG Bb e U ^ 2 ≤ 48 * Bm * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have := Spair_sq hn (fun e a => Bb e U a) (Bm := Bm) (fun e => hB e U) U e
  exact this

/-- **Second-moment block inequality with a dependency relation.** -/
theorem second_moment_gen (hn : 2 ≤ (n : ℕ)) (β : ℝ) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ)
    (hBc : ∀ e a, Continuous fun U => Bb e U a) {Bm : ℝ} (hB : ∀ e U, ∑ a, Bb e U a ^ 2 ≤ Bm)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRs : ∀ e e', R e e' → R e' e)
    {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → (∀ U u, Bb e (Function.update U e u) = Bb e U) ∧
      (∀ U u, SpairG Bb e' (Function.update U e u) = SpairG Bb e' U)) :
    ∫ U, bare β U * (∑ e, SpairG Bb e U) ^ 2 ∂prior SUtwo n ≤
      192 * Δ * Bm * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  set S := fun e U => SpairG Bb e U
  have hcont : ∀ e, Continuous (S e) := fun e => SpairG_cont Bb hBc e
  set A := fun U : Config SUtwo n => ∑ e, ∑ e', if R e e' then S e U * S e' U else 0
  set Nn := fun U : Config SUtwo n => ∑ e, ∑ e', if R e e' then 0 else S e U * S e' U
  have hsplit : ∀ U, (∑ e, S e U) ^ 2 = A U + Nn U := fun U => by
    simp only [A, Nn]
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    split_ifs <;> ring
  have cA : Continuous A := continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun e' _ => by
    split_ifs
    · exact (hcont e).mul (hcont e')
    · exact continuous_const
  have cN : Continuous Nn := continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun e' _ => by
    split_ifs
    · exact continuous_const
    · exact (hcont e).mul (hcont e')
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcongr : ∫ U, bare β U * (∑ e, SpairG Bb e U) ^ 2 ∂prior SUtwo n =
      ∫ U, (bare β U * A U + bare β U * Nn U) ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      show bare β U * (∑ e, S e U) ^ 2 = _
      rw [hsplit U, mul_add])
  rw [hcongr, integral_add (f := fun U => bare β U * A U) (g := fun U => bare β U * Nn U)
    (int ((bare_cont β).mul cA)) (int ((bare_cont β).mul cN))]
  have hN : ∫ U, bare β U * Nn U ∂prior SUtwo n = 0 := by
    set F : Edge (Site n) → Edge (Site n) → Config SUtwo n → ℝ :=
      fun e e' U => bare β U * (if R e e' then 0 else S e U * S e' U) with hFdef
    have cF : ∀ e e', Continuous (F e e') := fun e e' => by
      simp only [hFdef]
      by_cases h : R e e'
      · simp only [h, if_true, mul_zero]; exact continuous_const
      · simp only [h, if_false]; exact (bare_cont β).mul ((hcont e).mul (hcont e'))
    have e1 : ∫ U, bare β U * Nn U ∂prior SUtwo n = ∫ U, ∑ e, ∑ e', F e e' U ∂prior SUtwo n :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by
        show bare β U * (∑ e, ∑ e', if R e e' then 0 else S e U * S e' U) = _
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
      obtain ⟨h1, h2⟩ := hind e e' h
      exact decor_gen hn β Bb hBc e (hcont e') h1 h2
  rw [hN, add_zero]
  have hA : ∀ U, A U ≤ 192 * Δ * Bm * energy U := fun U => by
    have h1 : A U ≤ ∑ e, ∑ e', if R e e' then (S e U ^ 2 + S e' U ^ 2) / 2 else 0 :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => by
        split_ifs
        · nlinarith [sq_nonneg (S e U - S e' U)]
        · exact le_refl _
    have h2 : (∑ e, ∑ e', if R e e' then (S e U ^ 2 + S e' U ^ 2) / 2 else (0 : ℝ)) =
        (1 / 2) * ∑ e, ∑ e', (if R e e' then S e U ^ 2 else 0) +
          (1 / 2) * ∑ e', ∑ e, (if R e e' then S e' U ^ 2 else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun e' e => if R e e' then S e' U ^ 2 else (0 : ℝ)),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> ring
    have hdeg1 : ∀ e, ∑ e', (if R e e' then S e U ^ 2 else 0) ≤ Δ * S e U ^ 2 := fun e => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg e) (sq_nonneg _)
    have hdeg2 : ∀ e', ∑ e, (if R e e' then S e' U ^ 2 else 0) ≤ Δ * S e' U ^ 2 := fun e' => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : Finset.univ.filter (fun e => R e e') ⊆ Finset.univ.filter (R e') := by
        intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, hRs _ _ he.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg e')
    have h3 : ∑ e, S e U ^ 2 ≤ 48 * Bm * (4 * energy U) := by
      rw [← local_sum hn U, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => SpairG_sq hn Bb hB U e
    calc A U ≤ _ := h1
      _ = _ := h2
      _ ≤ (1 / 2) * ∑ e, (Δ : ℝ) * S e U ^ 2 + (1 / 2) * ∑ e', (Δ : ℝ) * S e' U ^ 2 := by
          gcongr with e _ e' _
          · exact hdeg1 e
          · exact hdeg2 e'
      _ = Δ * ∑ e, S e U ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ Δ * (48 * Bm * (4 * energy U)) := by gcongr
      _ = 192 * Δ * Bm * energy U := by ring
  calc ∫ U, bare β U * A U ∂prior SUtwo n
      ≤ ∫ U, 192 * Δ * Bm * (energy U * bare β U) ∂prior SUtwo n :=
        integral_mono (int ((bare_cont β).mul cA))
          (int (continuous_const.mul (energy_cont.mul (bare_cont β)))) fun U => by
            have := mul_le_mul_of_nonneg_left (hA U) (bare_pos β U).le
            linarith [this]
    _ = _ := integral_const_mul _ _

end

end Foundations.Substitutions.WilsonTick.Orient
