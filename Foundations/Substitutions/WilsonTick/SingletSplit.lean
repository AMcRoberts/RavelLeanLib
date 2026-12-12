import Foundations.Substitutions.WilsonTick.BlockFast

/-! The singlet split of the Wilson energy and the plaquette replica pairing.

The plaquette-level bounds (`corner_mean`, `XF_double`, `XF_per_plaquette`, `price_wmean`,
`dlr_block`) charge `|F_p|² ≤ 2 price_p` and use `E_β energy ≤ n⁴ R(β)` from the Gibbs-variational
`wilson_energy_mean`; the `log β` in `R` comes from the partition-function lower bound. Here the
energy is split exactly along the singlet channel of each link:

* `energy_four`: `4 · energy = Σ_e fe_e` (each plaquette has four distinct links).
* `fe_mean_split`: `E_β fe_e ≤ E_β frust_e + max(2K,2)/β`, with the slow frustration
  `frust_e = |through e| - ‖s_e‖` (exterior of `e`) and the fast radial deficit bounded log-free by
  the exact one-link conditional law (`fast_mean`, tower property).
* `energy_mean_split`: `E_β energy ≤ ¼ Σ_e E_β frust_e + |E| max(2K,2)/(4β)`.
* `XF_cond_split`, `XF_double_split`: the gauge-invariant plaquette replica pairing
  `XF U V = Σ_p ⟨F_p(V), F_p(U)⟩` with this energy mean.
* `XF_plaq_split`: per plaquette, `E_V E_U XF² / |F| ≤ 4 (Φ + max(2K,2)/β)²` where
  `Φ = (Σ_e E_β frust_e)/|E|` is the mean slow singlet frustration.

So for the plaquette pairing the only quantity not controlled at order `1/β` is the mean frustration `Φ`.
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

/-- The slow singlet frustration at `e` (a function of the exterior of `e`). -/
def frust (e : Edge (Site n)) (U : Cf) : ℝ := (through e).card - ‖sq U e‖

lemma frust_cont (e : Edge (Site n)) : Continuous (frust (n := n) e) :=
  continuous_const.sub (continuous_norm.comp (sq_cont e))

lemma frust_nonneg (e : Edge (Site n)) (U : Cf) : 0 ≤ frust e U := by
  unfold frust; linarith [sq_norm_le U e]

lemma frust_ext (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) : Ext e (frust e) := fun U u => by
  simp only [frust, sq_update hn]

lemma energy_four (hn : 2 ≤ (n : ℕ)) (U : Cf) : 4 * energy U = ∑ e, fe e U := by
  unfold fe energy
  rw [double_count hn (fun _ p => SUtwo.price (faceValue U p))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  push_cast; rfl

/-- **Singlet split of the link energy mean.** -/
theorem fe_mean_split (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) :
    ∫ U, fe e U ∂wmeas β ≤ ∫ U, frust e U ∂wmeas β + max (2 * K) 2 / β := by
  haveI := wmeas_prob (n := n) β
  rw [tower β {e} (F := fe e) (fe_cont e)]
  have hpt : ∀ W, blockMean β {e} (fe e) W ≤ frust e W + max (2 * K) 2 / β := fun W => by
    have := fast_mean hn hβ e W
    unfold frust; linarith
  calc ∫ W, blockMean β {e} (fe e) W ∂wmeas β ≤ ∫ W, (frust e W + max (2 * K) 2 / β) ∂wmeas β :=
        integral_mono (cf_int β (blockMean_cont β {e} (fe_cont e)))
          (cf_int β ((frust_cont e).add continuous_const)) hpt
    _ = _ := by
        rw [integral_add (cf_int β (frust_cont e)) (integrable_const _)]
        simp

/-- **Singlet split of the Wilson energy mean.** -/
theorem energy_mean_split (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) :
    ∫ U : Cf, energy U ∂wmeas β ≤
      (1 / 4) * ∑ e : Edge (Site n), ∫ U : Cf, frust e U ∂wmeas β +
        (Fintype.card (Edge (Site n)) : ℝ) * (max (2 * K) 2 / (4 * β)) := by
  have h4 : ∀ U : Cf, energy U = (1 / 4) * ∑ e, fe e U := fun U => by
    have := energy_four hn U; linarith
  simp_rw [h4]
  rw [integral_const_mul, integral_finset_sum _ fun e _ => cf_int β (fe_cont e)]
  have hs : ∑ e, ∫ U, fe e U ∂wmeas β ≤ ∑ e, (∫ U, frust e U ∂wmeas β + max (2 * K) 2 / β) :=
    Finset.sum_le_sum fun e _ => fe_mean_split hn hβ e
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have : (Fintype.card (Edge (Site n)) : ℝ) * (max (2 * K) 2 / (4 * β)) =
      (1 / 4) * ((Fintype.card (Edge (Site n)) : ℝ) * (max (2 * K) 2 / β)) := by
    field_simp
  rw [this]
  linarith

/-! ### The plaquette replica pairing with the split energy mean -/

lemma XF_cont (V : Cf) : Continuous fun U : Cf => XF U V :=
  continuous_finset_sum _ fun p _ => continuous_const.inner (Fp_cont p)

/-- One replica integrated, with any upper bound `Eb` on the Wilson energy mean. -/
theorem XF_cond_split (β : ℝ) {Eb : ℝ} (hE : ∫ U : Cf, energy U ∂wmeas β ≤ Eb) (V : Cf) :
    ∫ U, XF U V ^ 2 ∂wmeas β ≤ 24 * energy V * Eb / ((n : ℕ) : ℝ) ^ 4 := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  have h := corner_L2 (n := n) β (fun p => Fp V p)
  rw [integral_wmeas β (f := energy) energy_cont, div_le_iff₀ hZ] at hE
  rw [integral_wmeas β (f := fun U => XF U V ^ 2) ((XF_cont V).pow 2), le_div_iff₀ hn4, div_mul_eq_mul_div,
    div_le_iff₀ hZ]
  have hF := Fp_total V
  have hV0 : 0 ≤ energy V := energy_nonneg V
  have hI : 0 ≤ ∫ U, energy U * bare β U ∂prior SUtwo n :=
    integral_nonneg fun U => mul_nonneg (energy_nonneg U) (bare_pos β U).le
  calc (∫ U, XF U V ^ 2 * bare β U ∂prior SUtwo n) * ((n : ℕ) : ℝ) ^ 4
      = ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ p, inner ℝ (Fp V p) (Fp U p)) ^ 2 * bare β U ∂prior SUtwo n := by
        unfold XF; ring
    _ ≤ 12 * (∑ p, ‖Fp V p‖ ^ 2) * ∫ U, energy U * bare β U ∂prior SUtwo n := h
    _ ≤ 12 * (2 * energy V) * (Eb * partition SUtwo n β) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hE hI (by positivity)
    _ = 24 * energy V * Eb * partition SUtwo n β := by ring

/-- **Independent replicas**, with the energy mean bound `Eb`. -/
theorem XF_double_split (β : ℝ) {Eb : ℝ} (hE : ∫ U : Cf, energy U ∂wmeas β ≤ Eb) :
    ∫ V : Cf, (∫ U : Cf, XF U V ^ 2 ∂wmeas β) ∂wmeas β ≤ 24 * Eb ^ 2 / ((n : ℕ) : ℝ) ^ 4 := by
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  have hE0 : 0 ≤ Eb := (integral_nonneg fun U => energy_nonneg U).trans hE
  have hg : Continuous fun V : Cf => 24 * energy V * Eb / ((n : ℕ) : ℝ) ^ 4 :=
    ((continuous_const.mul energy_cont).mul continuous_const).div_const _
  calc ∫ V : Cf, (∫ U : Cf, XF U V ^ 2 ∂wmeas β) ∂wmeas β
      ≤ ∫ V : Cf, 24 * energy V * Eb / ((n : ℕ) : ℝ) ^ 4 ∂wmeas β :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun V => integral_nonneg fun U => sq_nonneg _)
          (cf_int β hg) (Filter.Eventually.of_forall fun V => XF_cond_split β hE V)
    _ = 24 * Eb / ((n : ℕ) : ℝ) ^ 4 * ∫ V, energy V ∂wmeas β := by
        rw [← integral_const_mul]; congr 1; funext V; ring
    _ ≤ 24 * Eb / ((n : ℕ) : ℝ) ^ 4 * Eb := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- **Per plaquette**: `E_V E_U XF² / |F| ≤ 4 (Φ + max(2K,2)/β)²`, with `Φ` the mean slow frustration. -/
theorem XF_plaq_split (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) :
    (∫ V : Cf, (∫ U : Cf, XF U V ^ 2 ∂wmeas β) ∂wmeas β) / (Fintype.card (Face (Per n)) : ℝ) ≤
      4 * ((∑ e : Edge (Site n), ∫ U : Cf, frust e U ∂wmeas β) / (Fintype.card (Edge (Site n)) : ℝ) +
        max (2 * K) 2 / β) ^ 2 := by
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  set Φs := ∑ e : Edge (Site n), ∫ U : Cf, frust e U ∂wmeas β
  set c := max (2 * K) 2 / β
  have hE := energy_mean_split hn hβ (n := n)
  have hEeq : (1 / 4) * Φs + (Fintype.card (Edge (Site n)) : ℝ) * (max (2 * K) 2 / (4 * β)) =
      ((n : ℕ) : ℝ) ^ 4 * (Φs / (Fintype.card (Edge (Site n)) : ℝ) + c) := by
    rw [card_edge_n]; push_cast; simp only [c]; field_simp
  rw [hEeq] at hE
  have h := XF_double_split β hE
  rw [card_face_n]; push_cast
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 24 * (((n : ℕ) : ℝ) ^ 4 * (Φs / (Fintype.card (Edge (Site n)) : ℝ) + c)) ^ 2 /
        ((n : ℕ) : ℝ) ^ 4 := h
    _ = 4 * (Φs / (Fintype.card (Edge (Site n)) : ℝ) + c) ^ 2 * (6 * ((n : ℕ) : ℝ) ^ 4) := by
        field_simp; ring

end

end Foundations.Substitutions.WilsonTick.Orient
