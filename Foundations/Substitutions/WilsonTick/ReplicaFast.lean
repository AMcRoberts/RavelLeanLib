import Foundations.Substitutions.WilsonTick.FastBlock

/-! The actual replica star pairing at order `β⁻²` per link (frustration-free, both replicas).

`Xrep U V = Σ_e ⟨S_e(V), S_e(U)⟩` (`RepPair`) is gauge invariant under a simultaneous gauge
transformation of the two replicas (`Xrep_gauge`). `replica_L2` charged it with the sup bound
`Σ_a BV(V)_{e,a}² ≤ 576` on the *other* replica's star coefficient, and with the local energy of `U`
(which carries the slow frustration), giving `log β / β` per link. Both charges lose: the coefficient is
itself a fast star field, `Σ_a BV(V)_{e,a}² ≤ wfast_e(V)` (`BV_fast`). With the product weight
`wfast_e(V) wfast_e(U)` (`Spair_BV_sq`):

* `replica_L2_fast`: for every `V`, `E_U Xrep(U,V)² ≤ 96 · (48 max(2K,2)/β) · Σ_e wfast_e(V)`.
* `replica_double_fast`: for independent Wilson replicas,
  `E_V E_U Xrep(U,V)² ≤ 96 |E| (48 max(2K,2)/β)²`.
* `replica_link_fast`: per link, `≤ 96 (48 max(2K,2)/β)²`, uniformly in the torus size `n`, so the
  volume limit may be taken first and the bound is `O(β(a)⁻²)` along the running coupling.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-- The other replica's coefficient is a fast star field. -/
lemma BV_fast (hn : 2 ≤ (n : ℕ)) (V : Cf) (e : Edge (Site n)) : ∑ a, BV V e a ^ 2 ≤ wfast e V := by
  have h := star_im_le hn e V
  unfold starQ at h
  unfold BV wfast
  exact h

lemma Spair_BV_sq (hn : 2 ≤ (n : ℕ)) (V : Cf) (e : Edge (Site n)) (U : Cf) :
    Spair (BV V) e U ^ 2 ≤ 1 * (wfast e V * wfast e U) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => BV V e a)
    (fun a => imL a ((lift (U e) : ℍ[ℝ]) * sq U e))
  have hU := star_im_le hn e U
  unfold starQ at hU
  have hS : 0 ≤ ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hwV := wfast_nonneg hn e V
  unfold Spair
  rw [one_mul]
  calc (∑ a, BV V e a * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)) ^ 2
      ≤ (∑ a, BV V e a ^ 2) * ∑ a, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 := hcs
    _ ≤ wfast e V * wfast e U := by
        unfold wfast at hwV ⊢
        exact mul_le_mul (BV_fast hn V e) hU hS hwV

/-- **Replica pairing, one replica integrated**, with the other replica's fast weight kept. -/
theorem replica_L2_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (V : Cf) :
    ∫ U, Xrep U V ^ 2 ∂wmeas β ≤ 96 * (48 * max (2 * K) 2 / β) * ∑ e, wfast e V := by
  classical
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hS : ∀ e, Continuous (Spair (BV V) e) := fun e => Spair_cont (BV V) e
  have hXc : Continuous fun U : Cf => Xrep U V ^ 2 := by
    have : (fun U : Cf => Xrep U V ^ 2) = fun U => (∑ e, Spair (BV V) e U) ^ 2 :=
      funext fun U => by rw [Xrep_eq]
    rw [this]; exact (continuous_finset_sum _ fun e _ => hS e).pow 2
  rw [integral_wmeas β hXc]
  simp_rw [Xrep_eq]
  have hzero : ∀ e e', ¬ (e' = e) →
      (∀ U u, Spair (BV V) e' (Function.update U e u) = Spair (BV V) e' U) →
      ∫ U, bare β U * (Spair (BV V) e U * Spair (BV V) e' U) ∂prior SUtwo n = 0 := fun e e' _ hi =>
    decor_gen hn β (fun e _ a => BV V e a) (fun _ _ => continuous_const) e (hS e') (fun _ _ => rfl) hi
  have hind : ∀ e e', ¬ adj e e' → ∀ U u,
      Spair (BV V) e' (Function.update U e u) = Spair (BV V) e' U := by
    intro e e' hna U u
    have hgeo : ∀ p ∈ through e', ∀ k, flink p k ≠ e := fun p hp k hk => hna ⟨p, hp, k, hk⟩
    have hne : e' ≠ e := fun h => hna (h ▸ adj_refl e')
    unfold Spair; rw [Function.update_of_ne hne, sq_indep U e e' u hgeo]
  have hw : ∀ e, Continuous fun U : Cf => wfast e V * wfast e U := fun e =>
    continuous_const.mul (wfast_cont e)
  have h1 := second_moment_w (Spair (BV V)) hS β hzero (fun e U => wfast e V * wfast e U) hw
    (M := 1) (Spair_BV_sq hn V) adj adj_refl (fun e e' h => adj_symm h) (Δ := 96) (fun e => deg_le e) hind
  -- the weight's mean
  have hsum : (∫ U, (∑ e, wfast e V * wfast e U) * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      (48 * max (2 * K) 2 / β) * ∑ e, wfast e V := by
    have hc : Continuous fun U : Cf => ∑ e, wfast e V * wfast e U :=
      continuous_finset_sum _ fun e _ => hw e
    rw [← integral_wmeas β hc, integral_finset_sum _ fun e _ => cf_int β (hw e), Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (wfast_mean hn hβ e) (wfast_nonneg hn e V)
  have hc : ∫ U, (∑ e, Spair (BV V) e U) ^ 2 * bare β U ∂prior SUtwo n =
      ∫ U, bare β U * (∑ e, Spair (BV V) e U) ^ 2 ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)
  rw [hc, div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at hsum
  calc ∫ U, bare β U * (∑ e, Spair (BV V) e U) ^ 2 ∂prior SUtwo n
      ≤ ((96 : ℕ) : ℝ) * 1 * ∫ U, (∑ e, wfast e V * wfast e U) * bare β U ∂prior SUtwo n := h1
    _ ≤ 96 * ((48 * max (2 * K) 2 / β * ∑ e, wfast e V) * partition SUtwo n β) := by
        push_cast; rw [mul_one]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

/-- **Independent replicas**: `E_V E_U Xrep² ≤ 96 |E| (48 max(2K,2)/β)²`. -/
theorem replica_double_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) :
    ∫ V : Cf, (∫ U : Cf, Xrep U V ^ 2 ∂wmeas β) ∂wmeas β ≤
      96 * (Fintype.card (Edge (Site n)) : ℝ) * (48 * max (2 * K) 2 / β) ^ 2 := by
  haveI := wmeas_prob (n := n) β
  have hg : Continuous fun V : Cf => 96 * (48 * max (2 * K) 2 / β) * ∑ e, wfast e V :=
    continuous_const.mul (continuous_finset_sum _ fun e _ => wfast_cont e)
  calc ∫ V, (∫ U, Xrep U V ^ 2 ∂wmeas β) ∂wmeas β
      ≤ ∫ V, 96 * (48 * max (2 * K) 2 / β) * ∑ e, wfast e V ∂wmeas β :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun V => integral_nonneg fun U => sq_nonneg _)
          (cf_int β hg) (Filter.Eventually.of_forall fun V => replica_L2_fast hn hβ V)
    _ = 96 * (48 * max (2 * K) 2 / β) * ∑ e, ∫ V, wfast e V ∂wmeas β := by
        rw [integral_const_mul, integral_finset_sum _ fun e _ => cf_int β (wfast_cont e)]
    _ ≤ 96 * (48 * max (2 * K) 2 / β) * ∑ _e : Edge (Site n), 48 * max (2 * K) 2 / β := by
        have hM : 0 ≤ 48 * max (2 * K) 2 / β :=
          div_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_two (le_max_right _ _))) hβ.le
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => wfast_mean hn hβ e) (by positivity)
    _ = _ := by simp; ring

/-- **Per link, uniformly in the volume.** -/
theorem replica_link_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) :
    (∫ V : Cf, (∫ U : Cf, Xrep U V ^ 2 ∂wmeas β) ∂wmeas β) / (Fintype.card (Edge (Site n)) : ℝ) ≤
      96 * (48 * max (2 * K) 2 / β) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card (Edge (Site n)) := by
    rw [card_edge_n]; have : 0 < (n : ℕ) := n.pos; positivity
  rw [div_le_iff₀ hN]
  have := replica_double_fast hn hβ (n := n)
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
