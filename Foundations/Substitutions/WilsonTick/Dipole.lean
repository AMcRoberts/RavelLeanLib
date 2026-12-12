import Foundations.Substitutions.WilsonTick.Cancel

/-! The star cancellation under the actual Wilson weight, and the block dipole identity.

* `qread_update`, `squat_update`: the oriented staples through `e` do not depend on `U_e`.
* `starPair`: `Σ_a B̄_a(V) Σ_{p ∋ e} Im_a(V_e W_p(V))`.
* `wilson_star_cancel`: for every exterior `U` and every coefficient `B̄` not depending on `U_e`,
  `∫ bare_β(U with U_e = u) · starPair(U with U_e = u) d(Haar u) = 0`: the exterior-conditional
  cancellation holds for the actual Wilson weight (DLR, `Update.cond_expect`), so
  `E_Wilson[B̄_e · Σ_{p ∋ e} F_p] = 0`.
* `double_count`: `Σ_e Σ_{p ∋ e} f(e, p) = Σ_p Σ_{k < 4} f(flink p k, p)` on the actual lattice.
* `dipole_sum`: for a per-plaquette field `G_p` and coefficients `B_p`, any per-link `B_e`,
  `Σ_e Σ_{p ∋ e} (B_p - B_e)·G_p = Σ_p G_p·(4 B_p - Σ_{k} B_{flink p k})`.
* `starAvg`, `plaqAvg`, `dipole_avg`: with `B_e` the star average, the block dipole is
  `4 Σ_p G_p·(B_p - (A B)_p)`, `A` the plaquette-adjacency average; `plaqAvg_const`: `A` fixes constants;
  `dipole_cs`: `|dipole| ≤ 4 ‖G‖ ‖B - A B‖`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Staples through `e` do not see `U_e` -/

lemma qread_update (U : Config SUtwo n) (e : Edge (Site n)) (u : SUtwo.El) (p : Face (Per n))
    (j : Fin 4) (hj : flink p j ≠ e) : qread (Function.update U e u) p j = qread U p j := by
  unfold qread; rw [Function.update_of_ne hj]

lemma squat_update (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (u : SUtwo.El)
    (p : Face (Per n)) (k : Fin 4) (hk : flink p k = e) :
    squat (Function.update U e u) p k = squat U p k := by
  have hne : ∀ j : Fin 4, j ≠ 0 → flink p (k + j) ≠ e := fun j hj h =>
    hj (by have := flink_inj hn p (h.trans hk.symm); simpa using this)
  unfold squat
  rw [qread_update U e u p _ (hne 1 (by decide)), qread_update U e u p _ (hne 2 (by decide)),
    qread_update U e u p _ (hne 3 (by decide))]

/-! ### Cancellation under the actual Wilson weight -/

/-- The star pairing `Σ_a B̄_a(V) Σ_{p ∋ e} Im_a(V_e W_p(V))`. -/
def starPair (Bbar : Config SUtwo n → Fin 3 → ℝ) (e : Edge (Site n)) (V : Config SUtwo n) : ℝ :=
  ∑ a : Fin 3, Bbar V a * ∑ p ∈ through e, imL a ((lift (V e) : ℍ[ℝ]) * squat V p (pos e p))

lemma starPair_resamp (hn : 2 ≤ (n : ℕ)) (Bbar : Config SUtwo n → Fin 3 → ℝ) (U : Config SUtwo n)
    (e : Edge (Site n)) (hB : ∀ u, Bbar (Function.update U e u) = Bbar U) (x : S3) :
    starPair Bbar e (resamp U e x) = ∑ a : Fin 3, Bbar U a * imL a ((x : ℍ[ℝ]) * sq U e) := by
  unfold starPair resamp
  rw [Function.update_self, lift_Φ, hB]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold sq
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [squat_update hn U e _ p _ (pos_spec e p hp)]

/-- **Exterior-conditional cancellation under the actual Wilson weight.** -/
theorem wilson_star_cancel (hn : 2 ≤ (n : ℕ)) {β : ℝ} (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hκ : 1 ≤ β * ‖sq U e‖) (Bbar : Config SUtwo n → Fin 3 → ℝ)
    (hB : ∀ u, Bbar (Function.update U e u) = Bbar U) (hm : Measurable (starPair Bbar e)) :
    ∫ u, bare β (Function.update U e u) * starPair Bbar e (Function.update U e u)
      ∂SUtwo.probHaar = 0 := by
  rw [cond_expect hn U e hs hκ _ hm]
  suffices h : ∫ V, starPair Bbar e V ∂condK β U e hs = 0 by rw [h, mul_zero]
  unfold condK
  rw [integral_map (resamp_meas U e).aemeasurable hm.aestronglyMeasurable, law_centered hκ]
  simp_rw [starPair_resamp hn Bbar U e hB, lmul_coe]
  let L : ℍ[ℝ] →ₗ[ℝ] ℝ := ∑ a : Fin 3,
    Bbar U a • ((imL a).comp ((LinearMap.mulRight ℝ (sq U e)).comp (LinearMap.mulLeft ℝ (cq e U))))
  have hL : ∀ q : ℍ[ℝ], L q = ∑ a : Fin 3, Bbar U a * imL a (cq e U * q * sq U e) := fun q => by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, smul_eq_mul]
  have h := mean_linear hκ L
  simp only [hL, mul_one, cq_mul_sq, imL_coe, mul_zero, Finset.sum_const_zero] at h
  exact h

/-! ### Block summation by parts on the actual lattice -/

/-- **Double counting**: each plaquette is counted once at each of its four links. -/
theorem double_count (hn : 2 ≤ (n : ℕ)) {M : Type*} [AddCommMonoid M]
    (f : Edge (Site n) → Face (Per n) → M) :
    ∑ e, ∑ p ∈ through e, f e p = ∑ p, ∑ k : Fin 4, f (flink p k) p := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun p => Finset.univ.image (flink p))]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_image fun i _ j _ h => flink_inj hn p h]
  · intro e p
    simp [through, eq_comm]

/-- **Block dipole identity**: `Σ_e Σ_{p ∋ e} (B_p - B_e)·G_p = Σ_p G_p·(4 B_p - Σ_k B_{flink p k})`. -/
theorem dipole_sum (hn : 2 ≤ (n : ℕ)) (B G : Face (Per n) → Fin 3 → ℝ)
    (Be : Edge (Site n) → Fin 3 → ℝ) :
    ∑ e, ∑ p ∈ through e, ∑ a : Fin 3, (B p a - Be e a) * G p a =
      ∑ p, ∑ a : Fin 3, G p a * (4 * B p a - ∑ k : Fin 4, Be (flink p k) a) := by
  rw [double_count hn (fun e p => ∑ a : Fin 3, (B p a - Be e a) * G p a)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.sum_univ_four]
  ring

/-- Star average of a plaquette field at a link. -/
def starAvg (B : Face (Per n) → Fin 3 → ℝ) (e : Edge (Site n)) (a : Fin 3) : ℝ :=
  (D e)⁻¹ * ∑ p ∈ through e, B p a

/-- Plaquette-adjacency average `(A B)_p = ¼ Σ_{k} starAvg B (flink p k)`. -/
def plaqAvg (B : Face (Per n) → Fin 3 → ℝ) (p : Face (Per n)) (a : Fin 3) : ℝ :=
  (1 / 4) * ∑ k : Fin 4, starAvg B (flink p k) a

/-- With the star average as common coefficient, the block dipole is `4 Σ_p G_p·(B_p - (A B)_p)`. -/
theorem dipole_avg (hn : 2 ≤ (n : ℕ)) (B G : Face (Per n) → Fin 3 → ℝ) :
    ∑ e, ∑ p ∈ through e, ∑ a : Fin 3, (B p a - starAvg B e a) * G p a =
      4 * ∑ p, ∑ a : Fin 3, G p a * (B p a - plaqAvg B p a) := by
  rw [dipole_sum hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold plaqAvg; ring

/-- `A` fixes constants. -/
theorem plaqAvg_const (hn : 2 ≤ (n : ℕ)) (b : Fin 3 → ℝ) (p : Face (Per n)) (a : Fin 3) :
    plaqAvg (fun _ => b) p a = b a := by
  unfold plaqAvg starAvg
  have hD : ∀ e : Edge (Site n), (D e)⁻¹ * ∑ _p ∈ through e, b a = b a := fun e => by
    rw [Finset.sum_const, nsmul_eq_mul, ← D_through hn, ← mul_assoc, inv_mul_cancel₀ (D_ne hn e),
      one_mul]
  rw [Finset.sum_congr rfl fun k _ => hD (flink p k)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Cauchy–Schwarz for the block dipole**: `|dipole|² ≤ 16 ‖G‖² ‖B - A B‖²`. -/
theorem dipole_cs (hn : 2 ≤ (n : ℕ)) (B G : Face (Per n) → Fin 3 → ℝ) :
    (∑ e, ∑ p ∈ through e, ∑ a : Fin 3, (B p a - starAvg B e a) * G p a) ^ 2 ≤
      16 * ((∑ p, ∑ a : Fin 3, G p a ^ 2) * ∑ p, ∑ a : Fin 3, (B p a - plaqAvg B p a) ^ 2) := by
  rw [dipole_avg hn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ (Finset.univ : Finset (Fin 3)))
    (fun x : Face (Per n) × Fin 3 => G x.1 x.2) (fun x => B x.1 x.2 - plaqAvg B x.1 x.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
  nlinarith [hcs]

end

end Foundations.Substitutions.WilsonTick.Orient
