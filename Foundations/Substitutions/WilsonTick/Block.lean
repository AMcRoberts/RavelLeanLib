import Foundations.Substitutions.WilsonTick.Shared

/-! The shared-noise coupling on an actual paired SU(2) block with common exterior data.

Two configurations `U, U'` (two replicas, `n ≥ 2`); at a link `e` their staple quaternions are
`s = sq U e`, `s' = sq U' e`, centers `c = s̄/‖s‖`, `c' = s̄'/‖s'‖`, strengths `κ = β‖s‖`, `κ' = β‖s'‖`.

* `center_signed`: `c - c' = ‖s‖⁻¹ (s̄ - s̄') + (‖s‖⁻¹ - ‖s'‖⁻¹) s̄'` (exact, signed);
  `center_mismatch`: `‖c - c'‖ ≤ 2 ‖s - s'‖ / ‖s‖`.
* `triple_exp`: for each face, `abc - a'b'c' = L + R` with the signed linear part
  `L = δa b'c' + a' δb c' + a'b' δc` and the nonlinear remainder
  `R = δa δb c' + δa b' δc + a' δb δc + δa δb δc`; `‖L‖ ≤ Σ ‖δ‖`, `‖R‖ ≤ Σ_{j<k} ‖δ_j‖‖δ_k‖ + Π ‖δ‖`.
* `staple_mismatch`: `‖s - s'‖ ≤ Σ_{p ∋ e} (Σ_j d_j + Σ_{j<k} d_j d_k + d₁d₂d₃)`, with
  `d_j = ‖q_j - q'_j‖` the quaternion disagreement of the three other links of `p`; `dq_shared`:
  links in the common exterior have `d = 0`.
* `defect_le_abs`: `1 - M ≤ 8 K |log(κ'/κ)|` in either order; `log_ratio`.
* `pair_coupling`: if `‖s‖, ‖s'‖ ≥ θ` there is a coupling of the two actual conditional link laws with
  `E ‖x - x'‖² ≤ 4 ‖s - s'‖² / θ² + 32 K ‖s - s'‖ / θ`.
* `dq_dlink`, `pair_coupling_block`: `d_j` is the vendor link distance over `√2`, and the coupling cost
  is bounded by `4 B² / θ² + 32 K B / θ` with `B = Σ_{p ∋ e} fbound` (linear + nonlinear terms of the
  non-exterior links).
* `flat_center`: if all faces through `e` are flat, the link equals its center; `flat_pair`: for two
  configurations flat at `e` (e.g. two commuting constant modes with different holonomy) the
  strengths agree and the shared draw costs exactly the center (= holonomy) mismatch. By
  `Toron.toron_invisible`, local gauge-invariant observables do not see that mismatch.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (A K)
open scoped Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

/-! ### Centers -/

/-- **Signed center mismatch** (exact). -/
theorem center_signed (s s' : ℍ[ℝ]) :
    ‖s‖⁻¹ • star s - ‖s'‖⁻¹ • star s' =
      ‖s‖⁻¹ • (star s - star s') + (‖s‖⁻¹ - ‖s'‖⁻¹) • star s' := by
  rw [smul_sub, sub_smul]; abel

theorem center_mismatch (s s' : ℍ[ℝ]) (hs : s ≠ 0) (hs' : s' ≠ 0) :
    ‖‖s‖⁻¹ • star s - ‖s'‖⁻¹ • star s'‖ ≤ 2 * ‖s - s'‖ / ‖s‖ := by
  have h := Radial.normalize_lip (star s) (star s') (star_ne_zero.mpr hs) (star_ne_zero.mpr hs')
  rwa [norm_star, norm_star, ← star_sub, norm_star] at h

/-! ### Signed staple expansion with the nonlinear remainder -/

/-- The signed linear part. -/
def tlin (a b c a' b' c' : ℍ[ℝ]) : ℍ[ℝ] := (a - a') * b' * c' + a' * (b - b') * c' + a' * b' * (c - c')

/-- The nonlinear remainder. -/
def trem (a b c a' b' c' : ℍ[ℝ]) : ℍ[ℝ] :=
  (a - a') * (b - b') * c' + (a - a') * b' * (c - c') + a' * (b - b') * (c - c') +
    (a - a') * (b - b') * (c - c')

theorem triple_exp (a b c a' b' c' : ℍ[ℝ]) :
    a * b * c - a' * b' * c' = tlin a b c a' b' c' + trem a b c a' b' c' := by
  unfold tlin trem; noncomm_ring

theorem tlin_norm (a b c a' b' c' : ℍ[ℝ]) (ha : ‖a'‖ = 1) (hb : ‖b'‖ = 1) (hc : ‖c'‖ = 1) :
    ‖tlin a b c a' b' c'‖ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ := by
  unfold tlin
  refine (norm_add₃_le).trans (le_of_eq ?_)
  simp only [norm_mul, ha, hb, hc, mul_one, one_mul]

theorem trem_norm (a b c a' b' c' : ℍ[ℝ]) (ha : ‖a'‖ = 1) (hb : ‖b'‖ = 1) (hc : ‖c'‖ = 1) :
    ‖trem a b c a' b' c'‖ ≤ ‖a - a'‖ * ‖b - b'‖ + ‖a - a'‖ * ‖c - c'‖ + ‖b - b'‖ * ‖c - c'‖ +
      ‖a - a'‖ * ‖b - b'‖ * ‖c - c'‖ := by
  unfold trem
  have h3 := norm_add₃_le (a := (a - a') * (b - b') * c') (b := (a - a') * b' * (c - c'))
    (c := a' * (b - b') * (c - c'))
  refine (norm_add_le _ _).trans ((add_le_add h3 le_rfl).trans (le_of_eq ?_))
  simp only [norm_mul, ha, hb, hc, mul_one, one_mul]

variable {n : Side}

/-- Quaternion disagreement of step `j` of face `p`. -/
def dq (U U' : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) : ℝ := ‖qread U p j - qread U' p j‖

/-- **Common exterior**: links where the replicas agree contribute nothing. -/
lemma dq_shared (U U' : Config SUtwo n) (p : Face (Per n)) (j : Fin 4)
    (h : U (flink p j) = U' (flink p j)) : dq U U' p j = 0 := by
  unfold dq qread; rw [h]; simp

/-- The per-face bound. -/
def fbound (U U' : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℝ :=
  let d1 := dq U U' p (k + 1); let d2 := dq U U' p (k + 2); let d3 := dq U U' p (k + 3)
  (d1 + d2 + d3) + (d1 * d2 + d1 * d3 + d2 * d3 + d1 * d2 * d3)

lemma squat_diff (U U' : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    ‖squat U p k - squat U' p k‖ ≤ fbound U U' p k := by
  have key : ‖qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3) -
      qread U' p (k + 1) * qread U' p (k + 2) * qread U' p (k + 3)‖ ≤ fbound U U' p k := by
    rw [triple_exp]
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (tlin_norm _ _ _ _ _ _ (qread_norm _ _ _) (qread_norm _ _ _) (qread_norm _ _ _))
      (trem_norm _ _ _ _ _ _ (qread_norm _ _ _) (qread_norm _ _ _) (qread_norm _ _ _))
  unfold squat
  split_ifs
  · rw [← star_sub, norm_star]; exact key
  · exact key

/-- **Staple mismatch on the actual block**. -/
theorem staple_mismatch (U U' : Config SUtwo n) (e : Edge (Site n)) :
    ‖sq U e - sq U' e‖ ≤ ∑ p ∈ through e, fbound U U' p (pos e p) := by
  unfold sq
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => squat_diff U U' p _)

/-! ### The radial comparison in either order -/

theorem defect_le_abs {κ κ' : ℝ} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') :
    1 - Mm κ κ' ≤ 8 * K * |Real.log (κ' / κ)| := by
  rcases le_total κ κ' with h | h
  · exact (defect_le hκ h).trans (mul_le_mul_of_nonneg_left (le_abs_self (Real.log (κ' / κ))) (by have := K_ge; linarith))
  · have hsym : 1 - Mm κ κ' = 1 - Mm κ' κ := by
      rw [defect_eq hκ hκ', defect_eq hκ' hκ]
      have hi : ∫ y, |fc κ' y - fc κ y| ∂σ = ∫ y, |fc κ y - fc κ' y| ∂σ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => abs_sub_comm _ _)
      rw [hi]
    rw [hsym]
    refine (defect_le hκ' h).trans ?_
    have hκ0 : 0 < κ := by linarith
    have hκ0' : 0 < κ' := by linarith
    rw [show κ / κ' = (κ' / κ)⁻¹ by field_simp, Real.log_inv]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by have := K_ge; linarith)

lemma log_ratio {a b θ : ℝ} (hθ : 0 < θ) (ha : θ ≤ a) (hb : θ ≤ b) :
    |Real.log (b / a)| ≤ |b - a| / θ := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [abs_le]; constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [show a / b = (b / a)⁻¹ by field_simp, Real.log_inv, inv_div] at h
    have : a / b - 1 ≤ |b - a| / θ := by
      rw [div_sub_one hb0.ne', div_le_div_iff₀ hb0 hθ]
      nlinarith [le_abs_self (a - b), abs_sub_comm a b, abs_nonneg (b - a)]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have : b / a - 1 ≤ |b - a| / θ := by
      rw [div_sub_one ha0.ne', div_le_div_iff₀ ha0 hθ]
      nlinarith [le_abs_self (b - a), abs_nonneg (b - a)]
    linarith

/-! ### The coupling of the two actual conditional updates -/

/-- **Paired block coupling**: with both staples at least `θ` (`β θ ≥ 1`), the two actual
conditional link laws at `e` admit a coupling with
`E ‖x - x'‖² ≤ 4 ‖s - s'‖² / θ² + 32 K ‖s - s'‖ / θ`. -/
theorem pair_coupling (U U' : Config SUtwo n) (e : Edge (Site n)) {β θ : ℝ} (hβ : 0 < β)
    (hθ : 0 < θ) (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (4 * ‖sq U e - sq U' e‖ ^ 2 / θ ^ 2 +
          32 * K * ‖sq U e - sq U' e‖ / θ) := by
  have hs0 : 0 < ‖sq U e‖ := by linarith
  have hs0' : 0 < ‖sq U' e‖ := by linarith
  have hκ : 1 ≤ β * ‖sq U e‖ := hβθ.trans (by gcongr)
  have hκ' : 1 ≤ β * ‖sq U' e‖ := hβθ.trans (by gcongr)
  refine ⟨cpl _ _ _ _ _ _, cpl_fst hκ hκ' _ _ _ _, cpl_snd hκ hκ' _ _ _ _, ?_⟩
  refine (cpl_cost hκ hκ' _ _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hM := Mm_le hκ hκ'
  have hM0 := Mm_nonneg hκ hκ'
  have hd := defect_le_abs hκ hκ'
  rw [show β * ‖sq U' e‖ / (β * ‖sq U e‖) = ‖sq U' e‖ / ‖sq U e‖ by field_simp] at hd
  have hl := log_ratio hθ hs hs'
  have hn : |‖sq U' e‖ - ‖sq U e‖| ≤ ‖sq U e - sq U' e‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  have hc := center_mismatch (sq U e) (sq U' e) (norm_pos_iff.mp hs0) (norm_pos_iff.mp hs0')
  have hc2 : ‖cq e U - cq e U'‖ ^ 2 ≤ 4 * ‖sq U e - sq U' e‖ ^ 2 / θ ^ 2 := by
    have h1 : ‖cq e U - cq e U'‖ ≤ 2 * ‖sq U e - sq U' e‖ / θ :=
      hc.trans (div_le_div_of_nonneg_left (by positivity) hθ hs)
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [div_pow, mul_pow] at this; norm_num at this ⊢; linarith
  have hlog : 1 - Mm (β * ‖sq U e‖) (β * ‖sq U' e‖) ≤ 8 * K * (‖sq U e - sq U' e‖ / θ) := by
    have hK : 0 ≤ K := by have := K_ge; linarith
    refine hd.trans (mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity))
    exact div_le_div_of_nonneg_right hn hθ.le
  have hcc : ‖cq e U - cq e U'‖ ^ 2 * Mm (β * ‖sq U e‖) (β * ‖sq U' e‖) ≤
      ‖cq e U - cq e U'‖ ^ 2 := by
    nlinarith [sq_nonneg ‖cq e U - cq e U'‖]
  have : 32 * K * ‖sq U e - sq U' e‖ / θ = 4 * (8 * K * (‖sq U e - sq U' e‖ / θ)) := by ring
  linarith

/-! ### Flat links: the link is its center -/

lemma squat_norm (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ‖squat U p k‖ = 1 := by
  unfold squat; split_ifs <;> simp [norm_mul, qread_norm]

lemma sq_norm_le (U : Config SUtwo n) (e : Edge (Site n)) : ‖sq U e‖ ≤ (through e).card := by
  unfold sq
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [squat_norm]

/-- **Flat links sit at their center**: if every face through `e` is flat and `β > 0`, then
`κ_e v_e = 0`, `‖s_e‖ = |P|` and `U_e = Ĉ_e`. -/
theorem flat_center (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (U : Config SUtwo n) (e : Edge (Site n))
    (hP : (through e).Nonempty) (hflat : ∀ p ∈ through e, SUtwo.price (faceValue U p) = 0) :
    dev β e U = 0 ∧ ‖sq U e‖ = (through e).card ∧ cdev β e U = 0 := by
  classical
  have hsum := staple_sum U e (through e) (pos e) fun p hp => pos_spec e p hp
  have h1 : ∑ p ∈ through e, (1 - SUtwo.price (faceValue U p)) = (through e).card := by
    rw [Finset.sum_congr rfl fun p hp => by rw [hflat p hp]]; simp
  rw [h1, repDim_two] at hsum
  have hdev : dev β e U = β * ‖sq U e‖ - β * (through e).card := by
    unfold dev; rw [kap_eq]
    have : (SUtwo.mat (U e) * stapleSum U e).trace.re / 2 = (through e).card := by
      unfold stapleSum; rw [← hsum]
    rw [this]
  have hle := sq_norm_le U e
  have hge := dev_nonneg hn hβ.le e U
  rw [hdev] at hge
  have hs : ‖sq U e‖ = (through e).card := by
    have : (through e).card ≤ ‖sq U e‖ := by nlinarith
    linarith
  have hd0 : dev β e U = 0 := by rw [hdev, hs]; ring
  refine ⟨hd0, hs, ?_⟩
  have hc := cdev_eq hn β e U
  rw [hd0, mul_zero, hs] at hc
  have hcard : (0 : ℝ) < (through e).card := by exact_mod_cast hP.card_pos
  rcases mul_eq_zero.mp hc with h | h
  · linarith
  · exact h

/-- **Flat pairs**: two configurations flat at `e` have equal strengths, so the shared draw is
exactly matched and costs only the center mismatch, which is the link (holonomy) mismatch. -/
theorem flat_pair (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hP : (through e).Nonempty) (hflat : ∀ p ∈ through e, SUtwo.price (faceValue U p) = 0)
    (hflat' : ∀ p ∈ through e, SUtwo.price (faceValue U' p) = 0) :
    β * ‖sq U e‖ = β * ‖sq U' e‖ ∧
      SUtwo.mat (U e) = ctr e U ∧ SUtwo.mat (U' e) = ctr e U' := by
  obtain ⟨_, h1, h2⟩ := flat_center hn hβ U e hP hflat
  obtain ⟨_, h1', h2'⟩ := flat_center hn hβ U' e hP hflat'
  refine ⟨by rw [h1, h1'], ?_, ?_⟩
  · unfold cdev at h2
    have := (mul_eq_zero.mp h2).resolve_left hβ.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
  · unfold cdev at h2'
    have := (mul_eq_zero.mp h2').resolve_left hβ.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this))

/-! ### The coupling in terms of the block's link disagreements -/

/-- The quaternion disagreement is the vendor link distance over `√2`. -/
lemma dq_dlink (U U' : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) :
    dq U U' p j = dlink U U' (flink p j) / √2 := by
  have h : dlink U U' (flink p j) =
      √2 * ‖(lift (U (flink p j)) : ℍ[ℝ]) - lift (U' (flink p j))‖ := by
    unfold dlink; rw [mat_lift, mat_lift]; exact SU2.φ_dist _ _
  rw [h, mul_div_cancel_left₀ _ (by positivity)]
  unfold dq qread
  split_ifs
  · rw [← star_sub, norm_star]
  · rfl

/-- **Coupling on the paired block with common exterior**: with `U = U'` on `Ext` and both staples at
least `θ`, the two actual conditional updates at `e` couple with
`E ‖x - x'‖² ≤ 4 B² / θ² + 32 K B / θ`, where `B = Σ_{p ∋ e} fbound` collects the signed linear and the
nonlinear terms of the three other links of each face; every link in `Ext` contributes `0` to `B`. -/
theorem pair_coupling_block (U U' : Config SUtwo n) (e : Edge (Site n)) {β θ : ℝ} (hβ : 0 < β)
    (hθ : 0 < θ) (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (4 * (∑ p ∈ through e, fbound U U' p (pos e p)) ^ 2 / θ ^ 2 +
          32 * K * (∑ p ∈ through e, fbound U U' p (pos e p)) / θ) := by
  obtain ⟨γ, h1, h2, h3⟩ := pair_coupling U U' e hβ hθ hβθ hs hs'
  refine ⟨γ, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hB := staple_mismatch U U' e
  have h0 := norm_nonneg (sq U e - sq U' e)
  have hK : 0 ≤ K := by have := K_ge; linarith
  have e1 : 4 * ‖sq U e - sq U' e‖ ^ 2 / θ ^ 2 ≤
      4 * (∑ p ∈ through e, fbound U U' p (pos e p)) ^ 2 / θ ^ 2 := by
    gcongr
  have e2 : 32 * K * ‖sq U e - sq U' e‖ / θ ≤
      32 * K * (∑ p ∈ through e, fbound U U' p (pos e p)) / θ := by
    gcongr
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
