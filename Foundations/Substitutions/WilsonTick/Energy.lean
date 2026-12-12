import Foundations.Substitutions.WilsonTick.Tree

/-! Volume-uniform energy bound for the actual periodic Wilson law.

* `gibbs_energy` (convexity of `log Z`, as Gibbs' inequality): `β ∫ energy · bare ≤ -Z log Z`.
* `price_eq`: `price g = ‖g - 1‖² / (2r)` (vendor Frobenius normalization).
* `travel_close`: if every link is within `δ` of `1`, a walk of length `k` is within `k δ`.
* `partition_ge`: restricting all links to the Haar ball `‖U_l - 1‖ ≤ δ` gives
  `Z ≥ h(δ)^{#links} · exp (-β · #faces · 8 δ² / r)`, with `h(δ)` the Haar mass of the ball.
* `energy_bound`: for `β > 0`,
  `⟨energy⟩ ≤ #links · log (1 / h δ) / β + #faces · 8 δ² / r`.
  With `δ = β^{-1/2}` this is `#links · log (1 / h(β^{-1/2})) / β + 8 #faces / (r β)`; for a group of
  dimension `D`, `h(δ) ≥ c δ^D` makes it `O(log β / β)` per face, uniformly in the volume.
* `face_mean_le`: by translation invariance, every single face has mean price at most
  `⟨energy⟩ / #sites` (the local unconditional estimate).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset MeasureTheory YM YM.Lattice YM.Wilson
open scoped Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side}

/-- **Gibbs inequality** for the Wilson weight. -/
theorem gibbs_energy (β : ℝ) :
    β * ∫ U, energy U * bare β U ∂(prior G n) ≤ -(partition G n β * Real.log (partition G n β)) := by
  set Z := partition G n β
  have hZ : 0 < Z := partition_pos β
  have hint : ∀ f : Config G n → ℝ, Continuous f → Integrable f (prior G n) := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- pointwise: `bare · (-β E - log Z) ≥ bare - Z`
  have hpt : ∀ U : Config G n,
      bare β U - Z ≤ bare β U * (-β * energy U - Real.log Z) := by
    intro U
    have hb := bare_pos β U
    have hl : Real.log (Z / bare β U) ≤ Z / bare β U - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hZ hb)
    have hlog : Real.log (bare β U) = -β * energy U := by unfold bare; rw [Real.log_exp]
    rw [Real.log_div hZ.ne' hb.ne', hlog] at hl
    have := mul_le_mul_of_nonneg_left hl hb.le
    have e : bare β U * (Z / bare β U - 1) = Z - bare β U := by field_simp
    rw [e] at this
    nlinarith
  have hmono : ∫ U, (bare β U - Z) ∂(prior G n) ≤
      ∫ U, bare β U * (-β * energy U - Real.log Z) ∂(prior G n) :=
    integral_mono (f := fun U => bare β U - Z) (g := fun U => bare β U * (-β * energy U - Real.log Z))
      (hint _ ((bare_cont β).sub continuous_const))
      (hint _ ((bare_cont β).mul ((continuous_const.mul energy_cont).sub continuous_const))) hpt
  rw [integral_sub (hint _ (bare_cont β)) (integrable_const _), integral_const, ← partition] at hmono
  simp only [probReal_univ, one_smul, sub_self] at hmono
  have e : ∫ U, bare β U * (-β * energy U - Real.log Z) ∂(prior G n) =
      -β * ∫ U, energy U * bare β U ∂(prior G n) - Z * Real.log Z := by
    have : ∀ U : Config G n, bare β U * (-β * energy U - Real.log Z) =
        -β * (energy U * bare β U) - Real.log Z * bare β U := fun U => by ring
    simp_rw [this]
    rw [integral_sub (f := fun U => -β * (energy U * bare β U)) (g := fun U => Real.log Z * bare β U)
      ((hint _ (energy_cont.mul (bare_cont β))).const_mul _) ((hint _ (bare_cont β)).const_mul _),
      integral_const_mul, integral_const_mul, ← partition]
    ring
  rw [e] at hmono
  linarith

/-- The vendor price as a squared Frobenius distance to the identity. -/
lemma price_eq (g : G.El) : G.price g = ‖G.mat g - 1‖ ^ 2 / (2 * G.repDim) := by
  have h := G.chord_price g
  unfold Gauge.chord at h
  have hr : (0 : ℝ) < G.repDim := by exact_mod_cast G.dimPos
  rw [div_pow, Real.sq_sqrt hr.le] at h
  field_simp at h ⊢
  linarith

lemma mat_mul_sub (a b : G.El) : ‖G.mat (a * b) - 1‖ ≤ ‖G.mat a - 1‖ + ‖G.mat b - 1‖ := by
  rw [G.mat_mul, show G.mat a * G.mat b - 1 = G.mat a * (G.mat b - 1) + (G.mat a - 1) by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  rw [Gauge.mul_frob_eq _ _ (G.mat_star_mul a), add_comm]

lemma mat_inv_sub (a : G.El) : ‖G.mat a⁻¹ - 1‖ = ‖G.mat a - 1‖ := by
  rw [G.mat_inv, show star (G.mat a) - 1 = star (G.mat a - 1) by simp,
    Matrix.star_eq_conjTranspose, Matrix.frobenius_norm_conjTranspose]

/-- A walk through links within `δ` of `1` stays within `length · δ` of `1`. -/
lemma travel_close (U : Config G n) {δ : ℝ} (hU : ∀ l, ‖G.mat (U l) - 1‖ ≤ δ) :
    ∀ (w : Walk) (x : Site n), ‖G.mat (travel U x w) - 1‖ ≤ w.length * δ
  | [], x => by simp [travel]
  | d :: w, x => by
    simp only [travel, List.length_cons]
    refine (mat_mul_sub _ _).trans ?_
    have h1 : ‖G.mat (d.read U x) - 1‖ ≤ δ := by
      unfold Step.read; split_ifs
      · rw [mat_inv_sub]; exact hU _
      · exact hU _
    have h2 := travel_close U hU w (x + d.vec)
    push_cast; linarith

/-- The Haar ball around the identity. -/
def hball (G : Gauge) (δ : ℝ) : Set G.El := {u | ‖G.mat u - 1‖ ≤ δ}

lemma hball_meas (δ : ℝ) : MeasurableSet (hball G δ) :=
  (isClosed_le (continuous_norm.comp (G.continuous_mat.sub continuous_const)) continuous_const).measurableSet

lemma energy_le_ball (U : Config G n) {δ : ℝ} (hU : ∀ l, U l ∈ hball G δ) :
    energy U ≤ Fintype.card (Face (Per n)) * (8 * δ ^ 2 / G.repDim) := by
  have hr : (0 : ℝ) < G.repDim := by exact_mod_cast G.dimPos
  unfold energy
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [price_eq]
  have h := travel_close U hU (square p.2.val.1 p.2.val.2) p.1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hU (Classical.arbitrary _))
  simp only [square, List.length_cons, List.length_nil] at h
  have h4 : ‖G.mat (faceValue U p) - 1‖ ≤ 4 * δ := by unfold faceValue square; push_cast at h; linarith
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [norm_nonneg (G.mat (faceValue U p) - 1), mul_le_mul h4 h4 (norm_nonneg _) (by positivity)]

/-- **Lower bound on the partition function** by the Haar ball of radius `δ`. -/
theorem partition_ge {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) :
    (G.probHaar (hball G δ)).toReal ^ Fintype.card (Edge (Site n)) *
        Real.exp (-β * (Fintype.card (Face (Per n)) * (8 * δ ^ 2 / G.repDim))) ≤ partition G n β := by
  set B : Set (Config G n) := Set.pi Set.univ fun _ => hball G δ
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => hball_meas δ
  have hPB : (prior G n B).toReal = (G.probHaar (hball G δ)).toReal ^ Fintype.card (Edge (Site n)) := by
    simp only [B, prior, Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
  rw [← hPB, partition]
  have hint : Integrable (bare β) (prior G n) := bare_integrable β
  calc (prior G n B).toReal * Real.exp (-β * (Fintype.card (Face (Per n)) * (8 * δ ^ 2 / G.repDim)))
      = ∫ _ in B, Real.exp (-β * (Fintype.card (Face (Per n)) * (8 * δ ^ 2 / G.repDim))) ∂(prior G n) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ ∫ U in B, bare β U ∂(prior G n) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hB
          fun U hU => ?_
        unfold bare
        refine Real.exp_le_exp.2 ?_
        have := energy_le_ball U (δ := δ) fun l => hU l (Set.mem_univ _)
        nlinarith
    _ ≤ ∫ U, bare β U ∂(prior G n) :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun U => (bare_pos β U).le)

/-- **Volume-uniform energy bound** for the actual Wilson law. -/
theorem energy_bound {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hh : 0 < (G.probHaar (hball G δ)).toReal) :
    (∫ U, energy U * bare β U ∂(prior G n)) / partition G n β ≤
      Fintype.card (Edge (Site n)) * Real.log (1 / (G.probHaar (hball G δ)).toReal) / β +
        Fintype.card (Face (Per n)) * (8 * δ ^ 2 / G.repDim) := by
  set Z := partition G n β
  set h := (G.probHaar (hball G δ)).toReal
  set L : ℕ := Fintype.card (Edge (Site n))
  set c := (Fintype.card (Face (Per n)) : ℝ) * (8 * δ ^ 2 / G.repDim)
  have hZ : 0 < Z := partition_pos β
  have hg := gibbs_energy (G := G) (n := n) β
  have hlow := partition_ge (G := G) (n := n) hβ.le δ
  have hlog : Real.log (h ^ L * Real.exp (-β * c)) ≤ Real.log Z :=
    Real.log_le_log (by positivity) hlow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  have h1 : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
  rw [div_le_iff₀ hZ, h1]
  -- `β ⟨E⟩ Z ≤ -Z log Z ≤ Z (L log (1/h) + β c)`
  have : β * ∫ U, energy U * bare β U ∂(prior G n) ≤ Z * (L * -Real.log h + β * c) := by
    refine hg.trans ?_
    nlinarith
  rw [div_add' _ _ _ hβ.ne', div_mul_eq_mul_div, le_div_iff₀ hβ]
  nlinarith


lemma read_translate (b : Site n) (U : Config G n) (d : Step) (x : Site n) :
    d.read (Lattice.translate b U) x = d.read U (x + b) := by
  rcases d with ⟨i, _ | _⟩ <;> simp [Step.read, Step.used, Lattice.translate, sub_add_eq_add_sub]

lemma travel_translate (b : Site n) (U : Config G n) :
    ∀ (w : Walk) (x : Site n), travel (Lattice.translate b U) x w = travel U (x + b) w
  | [], _ => rfl
  | d :: w, x => by
    simp only [travel, read_translate, travel_translate b U w]
    rw [add_right_comm]

/-- Translation invariance of one face's weighted price. -/
lemma face_translate (β : ℝ) (p : Face (Per n)) (b : Site n) :
    ∫ U, G.price (faceValue U (p.1 + b, p.2)) * bare β U ∂(prior G n) =
      ∫ U, G.price (faceValue U p) * bare β U ∂(prior G n) := by
  have hpp : MeasurePreserving (Lattice.translate b (K := G.El)) (prior G n) (prior G n) := by
    rw [show (Lattice.translate b (K := G.El)) = pull 1 b from funext fun U => (pull_one b U).symm]
    exact prior_pull 1 b
  have hm : Measurable fun U : Config G n => G.price (faceValue U p) * bare β U := by
    unfold faceValue; fun_prop
  have key : ∫ U, G.price (faceValue U p) * bare β U ∂(Measure.map (Lattice.translate b) (prior G n)) =
      ∫ U, G.price (faceValue (Lattice.translate b U) p) * bare β (Lattice.translate b U) ∂(prior G n) :=
    integral_map hpp.measurable.aemeasurable (hpp.map_eq ▸ hm.aestronglyMeasurable)
  rw [hpp.map_eq] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hb : bare β (Lattice.translate b U) = bare β U := by
    rw [show Lattice.translate b U = pull 1 b U from (pull_one b U).symm, bare_pull]
  simp only [hb, faceValue, travel_translate]

/-- **Local unconditional estimate**: every single face has weighted mean price at most the weighted
mean energy divided by the number of sites. -/
theorem face_mean_le (β : ℝ) (p : Face (Per n)) :
    ∫ U, G.price (faceValue U p) * bare β U ∂(prior G n) ≤
      (∫ U, energy U * bare β U ∂(prior G n)) / Fintype.card (Site n) := by
  have hint : ∀ q : Face (Per n), Integrable (fun U => G.price (faceValue U q) * bare β U) (prior G n) :=
    fun q => (by unfold faceValue; fun_prop : Continuous fun U : Config G n =>
      G.price (faceValue U q) * bare β U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set m : Face (Per n) → ℝ := fun q => ∫ U, G.price (faceValue U q) * bare β U ∂(prior G n)
  have hnn : ∀ q, 0 ≤ m q := fun q => integral_nonneg fun U =>
    mul_nonneg (G.price_range _).1 (bare_pos β U).le
  have htot : ∫ U, energy U * bare β U ∂(prior G n) = ∑ q, m q := by
    simp only [m, energy, Finset.sum_mul]
    exact integral_finsetSum _ fun q _ => hint q
  have hconst : ∀ x : Site n, m (x, p.2) = m p := fun x => by
    have := face_translate (G := G) β (0, p.2) x
    simp only [zero_add] at this
    have h2 := face_translate (G := G) β p (-p.1 + x)
    simp only [m]
    rw [show (x, p.2) = (p.1 + (-p.1 + x), p.2) by simp] at *
    exact h2
  have hge : (Fintype.card (Site n) : ℝ) * m p ≤ ∑ q, m q := by
    rw [Fintype.sum_prod_type]
    calc (Fintype.card (Site n) : ℝ) * m p = ∑ x : Site n, m (x, p.2) := by
          simp [hconst]
      _ = ∑ x : Site n, ∑ P ∈ ({p.2} : Finset _), m (x, P) := by simp
      _ ≤ ∑ x : Site n, ∑ P, m (x, P) := Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ => hnn _
  have hV : (0 : ℝ) < Fintype.card (Site n) := by exact_mod_cast Fintype.card_pos
  rw [htot, le_div_iff₀ hV]
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
