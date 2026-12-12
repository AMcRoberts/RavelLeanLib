import Foundations.Substitutions.WilsonTick.FullBlock

/-! Gauge randomization: plaquette field strengths at different base corners are uncorrelated.

The singlet (constant) part of the curvature coefficients pairs with the total plane flux and is not a
covariant curl, so the star cancellation does not apply to it. For coefficients fixed in a frame
(deterministic plaquette coefficients) the gauge invariance of the actual Wilson measure gives the
decorrelation instead.

* `gauge_mp`, `wilson_gauge`: the Wilson measure is invariant under every gauge transformation
  (`prior` is a product of bi-invariant Haar measures, `bare_gauge`).
* `Fp`, `Fp_gauge`, `Fp_sq`: the plaquette field `F_p = Im lift(faceValue U p)` rotates at the base corner,
  `‖F_p‖² ≤ 2 price_p`.
* `haar_conj_zero`: `∫ ⟨H, g v g*⟩ dHaar(g) = 0` for imaginary `v`.
* `corner_orth`: `E_W[⟨H, F_p⟩⟨K, F_q⟩] = 0` when `p`, `q` have different base corners (single-site gauge
  randomization, Fubini).
* `corner_L2`, `corner_mean`: `E_β[(Σ_p ⟨H_p, F_p⟩)²] ≤ 12 ‖H‖² (96 + 4 log 8π + 6 log β)/β` for any
  frame-fixed coefficients, uniform in the torus size; covers the singlet part, which is not a covariant curl.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere sphere_isometry mulRightIso)
open scoped Real ENNReal

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Gauge invariance of the Wilson measure -/

lemma conj_mp (a b : SUtwo.El) :
    MeasurePreserving (fun g : SUtwo.El => a * g * b⁻¹) SUtwo.probHaar SUtwo.probHaar :=
  (measurePreserving_mul_right SUtwo.probHaar b⁻¹).comp (measurePreserving_mul_left SUtwo.probHaar a)

theorem gauge_mp (t : Site n → SUtwo.El) :
    MeasurePreserving (YM.Lattice.gauge t : Config SUtwo n → Config SUtwo n) (prior SUtwo n) (prior SUtwo n) := by
  have hm : Measurable (YM.Lattice.gauge t : Config SUtwo n → Config SUtwo n) :=
    measurable_pi_lambda _ fun e => (conj_mp (t e.1) (t (e.1 + step e.2))).measurable.comp
      (measurable_pi_apply e)
  refine ⟨hm, ?_⟩
  unfold prior
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (YM.Lattice.gauge t : Config SUtwo n → Config SUtwo n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e => (fun g : SUtwo.El => t e.1 * g * (t (e.1 + step e.2))⁻¹) ⁻¹' s e) := by
    ext U; simp [YM.Lattice.gauge]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ =>
    (conj_mp (t e.1) (t (e.1 + step e.2))).measure_preimage (hs e).nullMeasurableSet

/-- **Gauge invariance of Wilson expectations.** -/
theorem wilson_gauge (β : ℝ) (t : Site n → SUtwo.El) {F : Config SUtwo n → ℝ} (hF : Continuous F) :
    ∫ U, F (YM.Lattice.gauge t U) * bare β U ∂prior SUtwo n = ∫ U, F U * bare β U ∂prior SUtwo n := by
  have hT := gauge_mp (n := n) t
  have hg : Continuous fun U : Config SUtwo n => F U * bare β U := hF.mul (bare_cont β)
  calc ∫ U, F (YM.Lattice.gauge t U) * bare β U ∂prior SUtwo n
      = ∫ U, (fun V => F V * bare β V) (YM.Lattice.gauge t U) ∂prior SUtwo n :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [bare_gauge])
    _ = ∫ V, F V * bare β V ∂(Measure.map (YM.Lattice.gauge t : Config SUtwo n → Config SUtwo n)
          (prior SUtwo n)) := (integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [hT.map_eq]

/-! ### The plaquette field strength -/

/-- The plaquette field strength based at the base corner. -/
def Fp (U : Config SUtwo n) (p : Face (Per n)) : ℍ[ℝ] := imQ (lift (faceValue U p) : ℍ[ℝ])

lemma Fp_cont (p : Face (Per n)) : Continuous fun U : Config SUtwo n => Fp U p := by
  unfold Fp imQ
  have h : Continuous fun U : Config SUtwo n => ((lift (faceValue U p) : S3) : ℍ[ℝ]) :=
    continuous_subtype_val.comp (lift_cont.comp (continuous_travel _ _))
  exact h.sub (Quaternion.continuous_coe.comp (Quaternion.continuous_re.comp h))

theorem Fp_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (p : Face (Per n)) :
    Fp (YM.Lattice.gauge t U) p = tq t p.1 * Fp U p * star (tq t p.1) := by
  unfold Fp
  rw [face_gauge, lift_mul, lift_mul, lift_inv]
  have h := imQ_conj (g := star (tq t p.1)) (by rw [_root_.norm_star, tq_norm]) (lift (faceValue U p) : ℍ[ℝ])
  rw [star_star] at h
  exact h

theorem Fp_sq (U : Config SUtwo n) (p : Face (Per n)) :
    ‖Fp U p‖ ^ 2 ≤ 2 * SUtwo.price (faceValue U p) := by
  set z : ℍ[ℝ] := ((lift (faceValue U p) : S3) : ℍ[ℝ])
  have hz : ‖z‖ = 1 := lift_norm _
  have hp : SUtwo.price (faceValue U p) = 1 - z.re := by
    have := price_Φ (lift (faceValue U p)); rwa [Φ_lift] at this
  have h1 := SU2.norm_sq_eq (imQ z)
  have h2 := SU2.norm_sq_eq z
  have hc : (imQ z).re = 0 ∧ (imQ z).imI = z.imI ∧ (imQ z).imJ = z.imJ ∧ (imQ z).imK = z.imK := by
    unfold imQ; simp
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at h1
  rw [hz] at h2
  unfold Fp
  rw [h1, hp]
  nlinarith [sq_nonneg (1 - z.re)]

/-! ### Haar average of a conjugated imaginary quaternion -/

lemma rmul_emb {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : MeasurableEmbedding (onSphere (mulRightIso u hu)) :=
  iso_emb _

/-- If `u v u* = -v`, the uniform average of `⟨H, y v y*⟩` vanishes. -/
lemma conj_flip (H : ℍ[ℝ]) {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) (hflip : u * v * star u = -v) :
    ∫ y, inner ℝ H ((y : ℍ[ℝ]) * v * star (y : ℍ[ℝ])) ∂σ = 0 := by
  set f : S3 → ℝ := fun y => inner ℝ H ((y : ℍ[ℝ]) * v * star (y : ℍ[ℝ]))
  have hcv := (sphere_isometry (mulRightIso u hu)).integral_comp (rmul_emb hu) f
  have hval : ∀ y : S3, ((onSphere (mulRightIso u hu) y : S3) : ℍ[ℝ]) = (y : ℍ[ℝ]) * u := fun y => rfl
  have hneg : ∀ y : S3, f (onSphere (mulRightIso u hu) y) = -f y := fun y => by
    simp only [f, hval, star_mul]
    rw [show (y : ℍ[ℝ]) * u * v * (star u * star (y : ℍ[ℝ])) =
      (y : ℍ[ℝ]) * (u * v * star u) * star (y : ℍ[ℝ]) by noncomm_ring, hflip,
      show (y : ℍ[ℝ]) * -v * star (y : ℍ[ℝ]) = -((y : ℍ[ℝ]) * v * star (y : ℍ[ℝ])) by noncomm_ring,
      inner_neg_right]
  simp_rw [hneg, integral_neg] at hcv
  linarith

/-- `∫ ⟨H, y v y*⟩ dσ = 0` for imaginary `v`. -/
theorem sphere_conj_zero (H v : ℍ[ℝ]) (hv : v.re = 0) :
    ∫ y, inner ℝ H ((y : ℍ[ℝ]) * v * star (y : ℍ[ℝ])) ∂σ = 0 := by
  have hdec : v = v.imI • mkq 0 1 0 0 + v.imJ • mkq 0 0 1 0 + v.imK • mkq 0 0 0 1 := by
    ext <;> simp [hv]
  have hI : ∫ y, inner ℝ H ((y : ℍ[ℝ]) * mkq 0 1 0 0 * star (y : ℍ[ℝ])) ∂σ = 0 :=
    conj_flip H (u := mkq 0 0 1 0) (by rw [norm_of_comps (mkq 0 0 1 0) 1 (by simp)]; simp)
      (by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])
  have hJ : ∫ y, inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 1 0 * star (y : ℍ[ℝ])) ∂σ = 0 :=
    conj_flip H (u := mkq 0 0 0 1) (by rw [norm_of_comps (mkq 0 0 0 1) 1 (by simp)]; simp)
      (by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])
  have hK : ∫ y, inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 0 1 * star (y : ℍ[ℝ])) ∂σ = 0 :=
    conj_flip H (u := mkq 0 1 0 0) (by rw [norm_of_comps (mkq 0 1 0 0) 1 (by simp)]; simp)
      (by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])
  have cw : ∀ w : ℍ[ℝ], Continuous fun y : S3 => inner ℝ H ((y : ℍ[ℝ]) * w * star (y : ℍ[ℝ])) :=
    fun w => continuous_const.inner ((continuous_subtype_val.mul continuous_const).mul
      (continuous_star.comp continuous_subtype_val))
  have e : ∀ y : S3, inner ℝ H ((y : ℍ[ℝ]) * v * star (y : ℍ[ℝ])) =
      v.imI * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 1 0 0 * star (y : ℍ[ℝ])) +
      v.imJ * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 1 0 * star (y : ℍ[ℝ])) +
      v.imK * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 0 1 * star (y : ℍ[ℝ])) := fun y => by
    conv_lhs => rw [hdec]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, inner_add_right, real_inner_smul_right]
  simp_rw [e]
  have j : ∀ (c : ℝ) (w : ℍ[ℝ]), Integrable (fun y : S3 => c * inner ℝ H ((y : ℍ[ℝ]) * w * star (y : ℍ[ℝ]))) σ :=
    fun c w => (integrable_cont (cw w)).const_mul c
  rw [integral_add (f := fun y : S3 => v.imI * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 1 0 0 * star (y : ℍ[ℝ])) +
      v.imJ * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 1 0 * star (y : ℍ[ℝ])))
      (g := fun y : S3 => v.imK * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 0 1 * star (y : ℍ[ℝ])))
      ((j _ _).add (j _ _)) (j _ _),
    integral_add (f := fun y : S3 => v.imI * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 1 0 0 * star (y : ℍ[ℝ])))
      (g := fun y : S3 => v.imJ * inner ℝ H ((y : ℍ[ℝ]) * mkq 0 0 1 0 * star (y : ℍ[ℝ])))
      (j _ _) (j _ _), integral_const_mul, integral_const_mul, integral_const_mul, hI, hJ, hK]
  ring

/-- **Haar average**: `∫ ⟨H, lift g · v · lift g*⟩ dHaar(g) = 0` for imaginary `v`. -/
theorem haar_conj_zero (H v : ℍ[ℝ]) (hv : v.re = 0) :
    ∫ g, inner ℝ H ((lift g : ℍ[ℝ]) * v * star (lift g : ℍ[ℝ])) ∂SUtwo.probHaar = 0 := by
  rw [haar_integral]
  simp_rw [lift_Φ]
  rw [sphere_conj_zero H v hv, mul_zero]

/-! ### Corner orthogonality -/

/-- The gauge transformation `g` at the single site `x`. -/
def siteG (x : Site n) (g : SUtwo.El) : Site n → SUtwo.El := fun y => if y = x then g else 1

lemma lift_one : (lift (1 : SUtwo.El) : ℍ[ℝ]) = 1 := by
  have h := lift_mul (1 : SUtwo.El) 1
  rw [mul_one] at h
  have hu : ‖(lift (1 : SUtwo.El) : ℍ[ℝ])‖ = 1 := lift_norm _
  have hs := star_mul_unit hu
  calc (lift (1 : SUtwo.El) : ℍ[ℝ]) = star (lift 1 : ℍ[ℝ]) * (lift 1 * lift 1) := by
        rw [← mul_assoc, hs, one_mul]
    _ = 1 := by rw [← h, hs]

lemma tq_site_self (x : Site n) (g : SUtwo.El) : tq (siteG x g) x = lift g := by
  simp [tq, siteG]

lemma tq_site_other {x y : Site n} (h : y ≠ x) (g : SUtwo.El) : tq (siteG x g) y = 1 := by
  simp [tq, siteG, h, lift_one]

/-- **Plaquette fields at different base corners are uncorrelated** under the actual Wilson weight. -/
theorem corner_orth (β : ℝ) (p q : Face (Per n)) (hpq : p.1 ≠ q.1) (H K : ℍ[ℝ]) :
    ∫ U, inner ℝ H (Fp U p) * inner ℝ K (Fp U q) * bare β U ∂prior SUtwo n = 0 := by
  set G : Config SUtwo n → ℝ := fun U => inner ℝ H (Fp U p) * inner ℝ K (Fp U q)
  have hGc : Continuous G := (continuous_const.inner (Fp_cont p)).mul (continuous_const.inner (Fp_cont q))
  set E := ∫ U, G U * bare β U ∂prior SUtwo n
  have hconst : ∀ g : SUtwo.El, ∫ U, G (YM.Lattice.gauge (siteG p.1 g) U) * bare β U ∂prior SUtwo n = E :=
    fun g => wilson_gauge β (siteG p.1 g) hGc
  have hrot : ∀ (g : SUtwo.El) (U : Config SUtwo n), G (YM.Lattice.gauge (siteG p.1 g) U) =
      inner ℝ H ((lift g : ℍ[ℝ]) * Fp U p * star (lift g : ℍ[ℝ])) * inner ℝ K (Fp U q) := fun g U => by
    simp only [G, Fp_gauge, tq_site_self, tq_site_other (Ne.symm hpq), one_mul, star_one, mul_one]
  have hE : E = ∫ g, ∫ U, inner ℝ H ((lift g : ℍ[ℝ]) * Fp U p * star (lift g : ℍ[ℝ])) *
      (inner ℝ K (Fp U q) * bare β U) ∂prior SUtwo n ∂SUtwo.probHaar := by
    have h1 : ∫ _g : SUtwo.El, E ∂SUtwo.probHaar = E := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    rw [← hconst g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [hrot]; ring
  have hcont : Continuous (Function.uncurry fun (g : SUtwo.El) (U : Config SUtwo n) =>
      inner ℝ H ((lift g : ℍ[ℝ]) * Fp U p * star (lift g : ℍ[ℝ])) * (inner ℝ K (Fp U q) * bare β U)) := by
    have hl : Continuous fun z : SUtwo.El × Config SUtwo n => ((lift z.1 : S3) : ℍ[ℝ]) :=
      continuous_subtype_val.comp (lift_cont.comp continuous_fst)
    exact (continuous_const.inner ((hl.mul ((Fp_cont p).comp continuous_snd)).mul
      (continuous_star.comp hl))).mul ((continuous_const.inner ((Fp_cont q).comp continuous_snd)).mul
        ((bare_cont β).comp continuous_snd))
  rw [hE, integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hz : ∀ U : Config SUtwo n, ∫ g, inner ℝ H ((lift g : ℍ[ℝ]) * Fp U p * star (lift g : ℍ[ℝ])) *
      (inner ℝ K (Fp U q) * bare β U) ∂SUtwo.probHaar = 0 := fun U => by
    rw [integral_mul_const, haar_conj_zero H (Fp U p) (by unfold Fp imQ; simp), zero_mul]
  simp_rw [hz]
  exact integral_zero _ _

/-! ### Second moment for frame-fixed plaquette coefficients -/

/-- **Second moment of a frame-fixed plaquette pairing**: with deterministic coefficients `H_p`,
`∫ bare · (Σ_p ⟨H_p, F_p⟩)² ≤ 12 (Σ_p ‖H_p‖²) ∫ energy · bare / n⁴`. -/
theorem corner_L2 (β : ℝ) (H : Face (Per n) → ℍ[ℝ]) :
    ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ p, inner ℝ (H p) (Fp U p)) ^ 2 * bare β U ∂prior SUtwo n ≤
      12 * (∑ p, ‖H p‖ ^ 2) * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  classical
  set a : Face (Per n) → Config SUtwo n → ℝ := fun p U => inner ℝ (H p) (Fp U p)
  have hac : ∀ p, Continuous (a p) := fun p => continuous_const.inner (Fp_cont p)
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- split into same-corner and different-corner pairs
  have hsplit : ∀ U, (∑ p, a p U) ^ 2 * bare β U =
      (∑ p, ∑ q, if p.1 = q.1 then a p U * a q U else 0) * bare β U +
        ∑ p, ∑ q, (if p.1 = q.1 then 0 else a p U * a q U * bare β U) := fun U => by
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have cS : Continuous fun U => (∑ p, ∑ q, if p.1 = q.1 then a p U * a q U else 0) * bare β U :=
    (continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => by
      split_ifs
      · exact (hac p).mul (hac q)
      · exact continuous_const).mul (bare_cont β)
  have cF : ∀ p q, Continuous fun U => if p.1 = q.1 then 0 else a p U * a q U * bare β U := fun p q => by
    split_ifs
    · exact continuous_const
    · exact ((hac p).mul (hac q)).mul (bare_cont β)
  have hN : ∫ U, ∑ p, ∑ q, (if p.1 = q.1 then 0 else a p U * a q U * bare β U) ∂prior SUtwo n = 0 := by
    rw [integral_finset_sum (f := fun p U => ∑ q, if p.1 = q.1 then 0 else a p U * a q U * bare β U) _
      fun p _ => int (continuous_finset_sum _ fun q _ => cF p q)]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_finset_sum (f := fun q U => if p.1 = q.1 then 0 else a p U * a q U * bare β U) _
      fun q _ => int (cF p q)]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h : p.1 = q.1
    · simp [h]
    · simp only [h, if_false]; exact corner_orth β p q h (H p) (H q)
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add (int cS)
    (int (continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => cF p q)), hN, add_zero]
  -- same corner: at most 6 plaquettes per corner
  have hsame : ∀ U, (∑ p, ∑ q, if p.1 = q.1 then a p U * a q U else 0) ≤
      12 * ∑ p, ‖H p‖ ^ 2 * SUtwo.price (faceValue U p) := fun U => by
    have e1 : (∑ p : Face (Per n), ∑ q : Face (Per n), if p.1 = q.1 then a p U * a q U else 0) =
        ∑ x : Site n, (∑ P : PlaqAxes, a (x, P) U) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
    rw [e1]
    have hP : ∀ x : Site n, (∑ P : PlaqAxes, a (x, P) U) ^ 2 ≤ 6 * ∑ P : PlaqAxes, a (x, P) U ^ 2 :=
      fun x => by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : PlaqAxes => (1 : ℝ))
          (fun P => a (x, P) U)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
        have hc : (Fintype.card PlaqAxes : ℝ) = 6 := by
          have : Fintype.card PlaqAxes = 6 := by decide
          exact_mod_cast this
        rw [hc] at h; exact h
    have ha : ∀ p, a p U ^ 2 ≤ 2 * (‖H p‖ ^ 2 * SUtwo.price (faceValue U p)) := fun p => by
      have h1 := abs_real_inner_le_norm (H p) (Fp U p)
      have h2 := Fp_sq U p
      have h3 : a p U ^ 2 ≤ ‖H p‖ ^ 2 * ‖Fp U p‖ ^ 2 := by
        rw [← mul_pow]; exact sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (by positivity)).symm)
      nlinarith [h3, h2, sq_nonneg ‖H p‖]
    calc ∑ x : Site n, (∑ P : PlaqAxes, a (x, P) U) ^ 2
        ≤ ∑ x : Site n, 6 * ∑ P : PlaqAxes, a (x, P) U ^ 2 := Finset.sum_le_sum fun x _ => hP x
      _ = 6 * ∑ p, a p U ^ 2 := by rw [← Finset.mul_sum, Fintype.sum_prod_type]
      _ ≤ 6 * ∑ p, 2 * (‖H p‖ ^ 2 * SUtwo.price (faceValue U p)) := by
          gcongr with p; exact ha p
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hmono : ∫ U, (∑ p, ∑ q, if p.1 = q.1 then a p U * a q U else 0) * bare β U ∂prior SUtwo n ≤
      ∫ U, 12 * ∑ p, ‖H p‖ ^ 2 * (SUtwo.price (faceValue U p) * bare β U) ∂prior SUtwo n :=
    integral_mono (int cS) (int (continuous_const.mul (continuous_finset_sum _ fun p _ =>
      continuous_const.mul ((face_cont p).mul (bare_cont β))))) fun U => by
        have := mul_le_mul_of_nonneg_right (hsame U) (bare_pos β U).le
        calc _ ≤ _ := this
          _ = _ := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by ring
  rw [integral_const_mul, integral_finset_sum
    (f := fun p U => ‖H p‖ ^ 2 * (SUtwo.price (faceValue U p) * bare β U)) _ fun p _ =>
    (int ((face_cont p).mul (bare_cont β))).const_mul _] at hmono
  simp_rw [integral_const_mul] at hmono
  have hE0 : 0 ≤ ∫ U, energy U * bare β U ∂prior SUtwo n :=
    integral_nonneg fun U => mul_nonneg (energy_nonneg U) (bare_pos β U).le
  have hn4 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) ^ 4 := by positivity
  calc ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ p, ∑ q, if p.1 = q.1 then a p U * a q U else 0) * bare β U ∂prior SUtwo n
      ≤ ((n : ℕ) : ℝ) ^ 4 * (12 * ∑ p, ‖H p‖ ^ 2 *
          ∫ U, SUtwo.price (faceValue U p) * bare β U ∂prior SUtwo n) :=
        mul_le_mul_of_nonneg_left hmono hn4
    _ = 12 * ∑ p, ‖H p‖ ^ 2 * (((n : ℕ) : ℝ) ^ 4 *
          ∫ U, SUtwo.price (faceValue U p) * bare β U ∂prior SUtwo n) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 12 * ∑ p, ‖H p‖ ^ 2 * ∫ U, energy U * bare β U ∂prior SUtwo n := by
        gcongr with p; exact price_mean_le β p
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **Frame-fixed plaquette pairing at running coupling**, uniform in the torus size:
`E_β[(Σ_p ⟨H_p, F_p⟩)²] ≤ 12 ‖H‖²_{ℓ²} (96 + 4 log 8π + 6 log β)/β`. In particular the singlet
(plane-constant) coefficients `H_{(x,P)} = C_P` give `≤ 12 n⁴ Σ_P ‖C_P‖² (96 + …)/β`. -/
theorem corner_mean {β : ℝ} (hβ : 1 ≤ β) (H : Face (Per n) → ℍ[ℝ]) :
    (∫ U, (∑ p, inner ℝ (H p) (Fp U p)) ^ 2 * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      12 * (∑ p, ‖H p‖ ^ 2) * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hβ0 : 0 < β := by linarith
  have h := corner_L2 (n := n) β H
  have hE := wilson_energy_mean (n := n) hβ
  rw [card_face_n, card_edge_n] at hE
  push_cast at hE
  rw [div_le_iff₀ hZ] at hE
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hsimp : (16 * (6 * ((n : ℕ) : ℝ) ^ 4) + 4 * ((n : ℕ) : ℝ) ^ 4 *
      (Real.log (8 * π) + 3 / 2 * Real.log β)) / β =
      ((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
    field_simp; ring
  rw [hsimp] at hE
  have hH : 0 ≤ ∑ p, ‖H p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  rw [div_le_iff₀ hZ]
  have hkey : ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ p, inner ℝ (H p) (Fp U p)) ^ 2 * bare β U ∂prior SUtwo n ≤
      ((n : ℕ) : ℝ) ^ 4 * (12 * (∑ p, ‖H p‖ ^ 2) * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) *
        partition SUtwo n β) := by
    calc _ ≤ _ := h
      _ ≤ 12 * (∑ p, ‖H p‖ ^ 2) * (((n : ℕ) : ℝ) ^ 4 *
            ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) * partition SUtwo n β) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hkey hn4

end

end Foundations.Substitutions.WilsonTick.Orient
