import Foundations.Substitutions.WilsonTick.CovBlock

/-! Decorrelation of the signed curvature from the exterior-conditional star cancellation.

`CovBlock` (with `B = 0`) writes the signed block curvature as `X = Σ_e ⟨B̄_e, S_e⟩`, `S_e = Im(U_e s_e)`,
`s_e = Σ_{p ∋ e} W_p` the oriented staple sum. The first-moment bound loses `√N` to Cauchy–Schwarz.

* `integral_split`: the product Haar prior splits at one link,
  `∫ G dprior = ∫_U ∫_u G(U with U_e = u) dHaar dprior` (`Measure.pi_eq`).
* `weighted_linear`, `haar_star_zero`: for every `β` (no `κ ≥ 1` restriction) and every exterior,
  `∫ bare_β(U with U_e = u) · Im_a(u s_e) dHaar(u) = 0`: the common-staple cancellation at the level of the
  actual Wilson weight.
* `decor`: if `e` lies on no plaquette through `e'`, then `E_W[⟨B̄_e,S_e⟩⟨B̄_{e'},S_{e'}⟩] = 0` exactly
  (deterministic coefficients: zero conditional covariance).
* `S_sq_le`: `Σ_a Im_a(U_e s_e)² ≤ 2‖s_e‖ Σ_{p ∋ e} price_p` (gauge invariant, pointwise).
* `card_through_le` (`D_e ≤ 24`), `adj`, `adj_symm`, `deg_le` (at most 96 adjacent links).
* `second_moment`: `∫ bare · (Σ_e ⟨B̄_e,S_e⟩)² ≤ 18432 B_max ∫ energy · bare` (only adjacent pairs survive).
* `block_eq_stars`: `Σ_p ⟨curl^U B̄, Im fq_p⟩ = Σ_e ⟨B̄_e, S_e⟩` (`CovBlock.cov_block` with `B = 0`).
* `block_L2`: `E_β[(Σ_p ⟨curl^U B̄, Im fq⟩)²] ≤ 18432 B_max (16 N_p + N_l (log 8π + (3/2) log β))/β`, `β ≥ 1`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere sphere_isometry mulLeftIso)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Splitting the product prior at one link -/

theorem integral_split (e : Edge (Site n)) {G : Config SUtwo n → ℝ} (hG : Continuous G) :
    ∫ U, G U ∂prior SUtwo n =
      ∫ U, ∫ u, G (Function.update U e u) ∂SUtwo.probHaar ∂prior SUtwo n := by
  classical
  set Ψ : Config SUtwo n × SUtwo.El → Config SUtwo n := fun q => Function.update q.1 e q.2
  have hΨc : Continuous Ψ := continuous_fst.update e continuous_snd
  have hΨ : Measurable Ψ := measurable_update' (a := e)
  have hmap : Measure.map Ψ ((prior SUtwo n).prod SUtwo.probHaar) = prior SUtwo n := by
    unfold prior
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hΨ (MeasurableSet.univ_pi hs)]
    have hpre : Ψ ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s e Set.univ)) ×ˢ (s e) := by
      ext ⟨U, u⟩
      simp only [Ψ, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Function.update_apply]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hi : i = e
          · simp [hi]
          · have := h i; simpa [hi] using this
        · have := h e; simpa using this
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = e
        · subst hi; simpa using h2
        · have := h1 i; simpa [hi] using this
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have hu : ∀ i, SUtwo.probHaar (Function.update s e Set.univ i) =
        Function.update (fun i => SUtwo.probHaar (s i)) e 1 i := fun i => by
      by_cases hi : i = e
      · subst hi; simp
      · simp [Function.update_apply, hi]
    simp_rw [hu]
    rw [Finset.prod_update_of_mem (Finset.mem_univ e), one_mul, Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase Finset.univ (fun i => SUtwo.probHaar (s i)) (Finset.mem_univ e)]
    ring
  conv_lhs => rw [← hmap]
  rw [integral_map hΨ.aemeasurable hG.aestronglyMeasurable]
  have hint : Integrable (fun q => G (Ψ q)) ((prior SUtwo n).prod SUtwo.probHaar) :=
    (hG.comp hΨc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_prod _ hint

/-! ### The one-link cancellation under the actual Wilson weight, all `β` -/

theorem weighted_linear (w : ℝ → ℝ) (hw : Continuous w) (L : ℍ[ℝ] →ₗ[ℝ] ℝ) :
    ∫ y, w (y : ℍ[ℝ]).re * L y ∂σ = (∫ y, w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).re ∂σ) * L 1 := by
  have cw : Continuous fun y : S3 => w (y : ℍ[ℝ]).re :=
    hw.comp (Quaternion.continuous_re.comp continuous_subtype_val)
  have ci : ∀ f : ℍ[ℝ] → ℝ, Continuous f → Integrable (fun y : S3 => w (y : ℍ[ℝ]).re * f y) σ :=
    fun f hf => integrable_cont (cw.mul (hf.comp continuous_subtype_val))
  have e : ∀ y : S3, w (y : ℍ[ℝ]).re * L y =
      L 1 * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).re) + L (mkq 0 1 0 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imI) +
      L (mkq 0 0 1 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imJ) +
      L (mkq 0 0 0 1) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imK) := fun y => by
    rw [lin_decomp L y]; ring
  simp_rw [e]
  have i0 := ci _ Quaternion.continuous_re
  have i1 := ci _ Quaternion.continuous_imI
  have i2 := ci _ Quaternion.continuous_imJ
  have i3 := ci _ Quaternion.continuous_imK
  have j0 : Integrable (fun y : S3 => L 1 * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).re)) σ := i0.const_mul _
  have j1 : Integrable (fun y : S3 => L (mkq 0 1 0 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imI)) σ :=
    i1.const_mul _
  have j2 : Integrable (fun y : S3 => L (mkq 0 0 1 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imJ)) σ :=
    i2.const_mul _
  have j3 : Integrable (fun y : S3 => L (mkq 0 0 0 1) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imK)) σ :=
    i3.const_mul _
  have j01 : Integrable (fun y : S3 => L 1 * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).re) +
      L (mkq 0 1 0 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imI)) σ := j0.add j1
  have j012 : Integrable (fun y : S3 => L 1 * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).re) +
      L (mkq 0 1 0 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imI) +
      L (mkq 0 0 1 0) * (w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imJ)) σ := j01.add j2
  rw [integral_add j012 j3, integral_add j01 j2, integral_add j0 j1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have z : ∀ a : Fin 3, ∫ y, w (y : ℍ[ℝ]).re * imL a (y : ℍ[ℝ]) ∂σ = 0 := fun a => by
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)).trans (odd_mean a w)
  have z0 : ∫ y, w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imI ∂σ = 0 := z 0
  have z1 : ∫ y, w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imJ ∂σ = 0 := z 1
  have z2 : ∫ y, w (y : ℍ[ℝ]).re * (y : ℍ[ℝ]).imK ∂σ = 0 := z 2
  rw [z0, z1, z2]; ring

/-- **Common-staple cancellation under the actual Wilson weight**, every `β`, every exterior. -/
theorem haar_star_zero (hn : 2 ≤ (n : ℕ)) (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n))
    (a : Fin 3) :
    ∫ u, bare β (Function.update U e u) * imL a ((lift u : ℍ[ℝ]) * sq U e) ∂SUtwo.probHaar = 0 := by
  by_cases hs : sq U e = 0
  · simp [hs]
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
  -- change variables `x = c y`
  set h : S3 → ℝ := fun x => E0 * Real.exp (β * ‖s‖ * inner ℝ (x : ℍ[ℝ]) c) * imL a ((x : ℍ[ℝ]) * s)
  have hcv := (sphere_isometry (mulLeftIso c hc)).integral_comp (lmul_emb c hc) h
  have hl : ∀ y : S3, ((lmul c hc y : S3) : ℍ[ℝ]) = c * y := fun y => rfl
  have hin : ∀ y : S3, inner ℝ (c * (y : ℍ[ℝ])) c = (y : ℍ[ℝ]).re := fun y => by
    rw [inner_def]; exact conj_re hc _
  change ∫ y, h (lmul c hc y) ∂σ = ∫ y, h y ∂σ at hcv
  rw [show (∫ x, E0 * Real.exp (β * ‖s‖ * inner ℝ (x : ℍ[ℝ]) c) * imL a ((x : ℍ[ℝ]) * s) ∂σ) =
    ∫ y, h y ∂σ from rfl, ← hcv]
  simp only [h, hl, hin]
  let L : ℍ[ℝ] →ₗ[ℝ] ℝ := (imL a).comp ((LinearMap.mulRight ℝ s).comp (LinearMap.mulLeft ℝ c))
  have hL : ∀ y : ℍ[ℝ], L y = imL a (c * y * s) := fun y => rfl
  have hwl := weighted_linear (fun t => E0 * Real.exp (β * ‖s‖ * t))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) L
  simp only [hL, mul_one] at hwl
  have hcs : imL a (c * s) = 0 := by
    simp only [c]; rw [smul_mul_assoc, Quaternion.star_mul_self, Quaternion.smul_coe, imL_coe]
  rw [hcs, mul_zero] at hwl
  rw [mul_eq_zero]; right
  exact hwl

/-! ### Orthogonality of non-adjacent star pairings -/

/-- The star pairing `⟨B̄_e, Im(U_e s_e)⟩` with deterministic coefficients. -/
def Spair (Bb : Edge (Site n) → Fin 3 → ℝ) (e : Edge (Site n)) (V : Config SUtwo n) : ℝ :=
  ∑ a : Fin 3, Bb e a * imL a ((lift (V e) : ℍ[ℝ]) * sq V e)

lemma Spair_cont (Bb : Edge (Site n) → Fin 3 → ℝ) (e : Edge (Site n)) :
    Continuous (Spair Bb e) := by
  unfold Spair
  refine continuous_finset_sum _ fun a _ => continuous_const.mul ?_
  exact (imL a).continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp (lift_cont.comp (continuous_apply e))).mul (sq_cont e))

lemma squat_indep (U : Config SUtwo n) (e : Edge (Site n)) (u : SUtwo.El) (p : Face (Per n))
    (j : Fin 4) (h : ∀ k, flink p k ≠ e) : squat (Function.update U e u) p j = squat U p j := by
  unfold squat
  rw [qread_update U e u p _ (h _), qread_update U e u p _ (h _), qread_update U e u p _ (h _)]

lemma sq_indep (U : Config SUtwo n) (e e' : Edge (Site n)) (u : SUtwo.El)
    (h : ∀ p ∈ through e', ∀ k, flink p k ≠ e) : sq (Function.update U e u) e' = sq U e' := by
  unfold sq
  exact Finset.sum_congr rfl fun p hp => squat_indep U e u p _ (h p hp)

lemma sq_self (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (u : SUtwo.El) :
    sq (Function.update U e u) e = sq U e := by
  unfold sq
  exact Finset.sum_congr rfl fun p hp => squat_update hn U e u p _ (pos_spec e p hp)

/-- **Exact decorrelation**: if `e` lies on no plaquette through `e'`, the two star pairings are
orthogonal under the actual Wilson weight. -/
theorem decor (hn : 2 ≤ (n : ℕ)) (β : ℝ) (Bb : Edge (Site n) → Fin 3 → ℝ) (e e' : Edge (Site n))
    (h : ∀ p ∈ through e', ∀ k, flink p k ≠ e) :
    ∫ U, bare β U * (Spair Bb e U * Spair Bb e' U) ∂prior SUtwo n = 0 := by
  have hne : e' ≠ e := by
    obtain ⟨p, hp⟩ := through_nonempty e'
    have := h p hp (pos e' p)
    rwa [pos_spec e' p hp] at this
  have hG : Continuous fun U : Config SUtwo n => bare β U * (Spair Bb e U * Spair Bb e' U) :=
    (bare_cont β).mul ((Spair_cont Bb e).mul (Spair_cont Bb e'))
  rw [integral_split e hG]
  have hin : ∀ U : Config SUtwo n, ∫ u, bare β (Function.update U e u) *
      (Spair Bb e (Function.update U e u) * Spair Bb e' (Function.update U e u)) ∂SUtwo.probHaar = 0 := by
    intro U
    have h1 : ∀ u, Spair Bb e' (Function.update U e u) = Spair Bb e' U := fun u => by
      unfold Spair; rw [Function.update_of_ne hne, sq_indep U e e' u h]
    have h2 : ∀ u, Spair Bb e (Function.update U e u) =
        ∑ a : Fin 3, Bb e a * imL a ((lift u : ℍ[ℝ]) * sq U e) := fun u => by
      unfold Spair; rw [Function.update_self, sq_self hn]
    have e3 : ∀ u, bare β (Function.update U e u) *
        (Spair Bb e (Function.update U e u) * Spair Bb e' (Function.update U e u)) =
        ∑ a : Fin 3, (Spair Bb e' U * Bb e a) *
          (bare β (Function.update U e u) * imL a ((lift u : ℍ[ℝ]) * sq U e)) := fun u => by
      rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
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

/-! ### Pointwise size of the star field -/

/-- **Star field bound** (gauge invariant): `Σ_a Im_a(U_e s_e)² ≤ 2 ‖s_e‖ Σ_{p ∋ e} price_p`. -/
theorem S_sq_le (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) :
    ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 ≤
      2 * ‖sq U e‖ * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  set x : ℍ[ℝ] := ((lift (U e) : S3) : ℍ[ℝ])
  set s := sq U e
  have hx : ‖x‖ = 1 := lift_norm _
  set t := inner ℝ x (star s)
  have hloc : ∑ p ∈ through e, SUtwo.price (faceValue U p) = D e - t := by
    have h := energy_update hn U e (U e)
    rw [Function.update_eq_self] at h
    have hp := pairing_Φ (lift (U e)) (sq U e) _ (stapleSum_q U e)
    rw [Φ_lift] at hp
    rw [hp] at h
    have hs := energy_split_local U e
    rw [D_through hn]; linarith
  have hz : ‖x * s‖ = ‖s‖ := by rw [norm_mul, hx, one_mul]
  have hre : (x * s).re = t := by
    simp only [t]; rw [inner_def, star_star]
  have hsum : ∑ a : Fin 3, imL a (x * s) ^ 2 = ‖s‖ ^ 2 - t ^ 2 := by
    rw [Fin.sum_univ_three]
    show (x * s).imI ^ 2 + (x * s).imJ ^ 2 + (x * s).imK ^ 2 = _
    have := SU2.norm_sq_eq (x * s)
    rw [hz, hre] at this; linarith
  have ht : |t| ≤ ‖s‖ := by
    have := abs_real_inner_le_norm x (star s)
    rwa [hx, _root_.norm_star, one_mul] at this
  have hD : ‖s‖ ≤ D e := by rw [D_through hn]; exact sq_norm_le U e
  rw [hsum, hloc]
  have h1 := (abs_le.mp ht).1
  have h2 := (abs_le.mp ht).2
  nlinarith [norm_nonneg s]

/-! ### Combinatorics of the star -/

/-- The plaquette with axes `P` in which `e` sits at position `k`. -/
def faceOf (e : Edge (Site n)) (k : Fin 4) (P : PlaqAxes) : Face (Per n) :=
  (e.1 - ![0, step P.val.1, step P.val.2, 0] k, P)

lemma eq_faceOf (e : Edge (Site n)) (p : Face (Per n)) (hp : p ∈ through e) :
    p = faceOf e (pos e p) p.2 := by
  have hk := pos_spec e p hp
  obtain ⟨h0, h1, h2, h3⟩ := flink_vals p
  generalize pos e p = k at hk ⊢
  fin_cases k
  · simp only [Fin.zero_eta] at hk; rw [h0] at hk; subst hk; ext <;> simp [faceOf]
  · simp only [Fin.mk_one] at hk; rw [h1] at hk; subst hk; ext <;> simp [faceOf]
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl] at hk ⊢; rw [h2] at hk; subst hk
    ext <;> simp [faceOf]
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at hk ⊢; rw [h3] at hk; subst hk
    ext <;> simp [faceOf]

/-- `D_e ≤ 24`. -/
theorem card_through_le (e : Edge (Site n)) : (through e).card ≤ 24 := by
  classical
  have hsub : through e ⊆ Finset.univ.image (fun x : Fin 4 × PlaqAxes => faceOf e x.1 x.2) := by
    intro p hp
    rw [Finset.mem_image]
    exact ⟨(pos e p, p.2), Finset.mem_univ _, (eq_faceOf e p hp).symm⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have : Fintype.card PlaqAxes = 6 := by decide
  rw [this]

/-- Two links are adjacent if they lie on a common plaquette. -/
def adj (e e' : Edge (Site n)) : Prop := ∃ p ∈ through e', ∃ k, flink p k = e

lemma adj_symm {e e' : Edge (Site n)} (h : adj e e') : adj e' e := by
  obtain ⟨p, hp, k, hk⟩ := h
  refine ⟨p, by simp [through]; exact ⟨k, hk⟩, ?_⟩
  simp [through] at hp
  exact hp

lemma deg_le (e : Edge (Site n)) [DecidablePred (adj e)] :
    (Finset.univ.filter (adj e)).card ≤ 96 := by
  classical
  have hsub : Finset.univ.filter (adj e) ⊆
      ((through e) ×ˢ (Finset.univ : Finset (Fin 4))).image (fun x => flink x.1 x.2) := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    obtain ⟨p, hp, k, hk⟩ := adj_symm he'.2
    rw [Finset.mem_image]
    exact ⟨(p, k), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, hk⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have := card_through_le e
  omega

lemma local_sum (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) :
    ∑ e, ∑ p ∈ through e, SUtwo.price (faceValue U p) = 4 * energy U := by
  rw [double_count hn (fun _ p => SUtwo.price (faceValue U p))]
  unfold energy; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- `S_e² ≤ 48 B_max Σ_{p ∋ e} price_p`. -/
lemma Spair_sq (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Fin 3 → ℝ) {Bm : ℝ}
    (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) (U : Config SUtwo n) (e : Edge (Site n)) :
    Spair Bb e U ^ 2 ≤ 48 * Bm * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Bb e)
    (fun a => imL a ((lift (U e) : ℍ[ℝ]) * sq U e))
  have hS := S_sq_le hn U e
  have hs24 : ‖sq U e‖ ≤ 24 := (sq_norm_le U e).trans (by exact_mod_cast card_through_le e)
  have hL : 0 ≤ ∑ p ∈ through e, SUtwo.price (faceValue U p) :=
    Finset.sum_nonneg fun p _ => (Gauge.price_range SUtwo _).1
  have hX : 0 ≤ ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hBm : 0 ≤ Bm := le_trans (Finset.sum_nonneg fun a _ => sq_nonneg _) (hB e)
  unfold Spair
  calc (∑ a, Bb e a * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)) ^ 2
      ≤ (∑ a, Bb e a ^ 2) * ∑ a, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 := hcs
    _ ≤ Bm * (2 * ‖sq U e‖ * ∑ p ∈ through e, SUtwo.price (faceValue U p)) :=
        mul_le_mul (hB e) hS hX hBm
    _ ≤ Bm * (2 * 24 * ∑ p ∈ through e, SUtwo.price (faceValue U p)) := by gcongr
    _ = _ := by ring

/-! ### The second moment of the block curvature -/

/-- **Second-moment block inequality** under the actual Wilson weight: with deterministic star
coefficients `|B̄_e|² ≤ B_max`,
`∫ bare · (Σ_e ⟨B̄_e, S_e⟩)² dprior ≤ 18432 B_max ∫ energy · bare dprior`. -/
theorem second_moment (hn : 2 ≤ (n : ℕ)) (β : ℝ) (Bb : Edge (Site n) → Fin 3 → ℝ) {Bm : ℝ}
    (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) :
    ∫ U, bare β U * (∑ e, Spair Bb e U) ^ 2 ∂prior SUtwo n ≤
      18432 * Bm * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  classical
  set S := fun e U => Spair Bb e U
  have hcont : ∀ e, Continuous (S e) := fun e => Spair_cont Bb e
  -- adjacent / non-adjacent split
  set A := fun U : Config SUtwo n => ∑ e, ∑ e', if adj e e' then S e U * S e' U else 0
  set Nn := fun U : Config SUtwo n => ∑ e, ∑ e', if adj e e' then 0 else S e U * S e' U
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
  have hcongr : ∫ U, bare β U * (∑ e, Spair Bb e U) ^ 2 ∂prior SUtwo n =
      ∫ U, (bare β U * A U + bare β U * Nn U) ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      show bare β U * (∑ e, S e U) ^ 2 = _
      rw [hsplit U, mul_add])
  rw [hcongr, integral_add (f := fun U => bare β U * A U) (g := fun U => bare β U * Nn U)
    (int ((bare_cont β).mul cA)) (int ((bare_cont β).mul cN))]
  -- the non-adjacent part vanishes
  have hN : ∫ U, bare β U * Nn U ∂prior SUtwo n = 0 := by
    set F : Edge (Site n) → Edge (Site n) → Config SUtwo n → ℝ :=
      fun e e' U => bare β U * (if adj e e' then 0 else S e U * S e' U) with hFdef
    have cF : ∀ e e', Continuous (F e e') := fun e e' => by
      simp only [hFdef]
      by_cases h : adj e e'
      · simp only [h, if_true, mul_zero]; exact continuous_const
      · simp only [h, if_false]; exact (bare_cont β).mul ((hcont e).mul (hcont e'))
    have e1 : ∫ U, bare β U * Nn U ∂prior SUtwo n = ∫ U, ∑ e, ∑ e', F e e' U ∂prior SUtwo n :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by
        show bare β U * (∑ e, ∑ e', if adj e e' then 0 else S e U * S e' U) = _
        simp only [hFdef, Finset.mul_sum])
    rw [e1, integral_finset_sum (f := fun e U => ∑ e', F e e' U) _
      fun e _ => int (continuous_finset_sum _ fun e' _ => cF e e')]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [integral_finset_sum (f := fun e' U => F e e' U) _ fun e' _ => int (cF e e')]
    refine Finset.sum_eq_zero fun e' _ => ?_
    simp only [hFdef]
    by_cases h : adj e e'
    · simp [h]
    · simp only [h, if_false]
      exact decor hn β Bb e e' fun p hp k hk => h ⟨p, hp, k, hk⟩
  rw [hN, add_zero]
  -- the adjacent part: pointwise bound
  have hA : ∀ U, A U ≤ 18432 * Bm * energy U := fun U => by
    have h1 : A U ≤ ∑ e, ∑ e', if adj e e' then (S e U ^ 2 + S e' U ^ 2) / 2 else 0 :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => by
        split_ifs
        · nlinarith [sq_nonneg (S e U - S e' U)]
        · exact le_refl _
    have h2 : (∑ e, ∑ e', if adj e e' then (S e U ^ 2 + S e' U ^ 2) / 2 else (0 : ℝ)) =
        (1 / 2) * ∑ e, ∑ e', (if adj e e' then S e U ^ 2 else 0) +
          (1 / 2) * ∑ e', ∑ e, (if adj e e' then S e' U ^ 2 else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun e' e => if adj e e' then S e' U ^ 2 else (0 : ℝ)),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> ring
    have hdeg1 : ∀ e, ∑ e', (if adj e e' then S e U ^ 2 else 0) ≤ 96 * S e U ^ 2 := fun e => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg_le e) (sq_nonneg _)
    have hdeg2 : ∀ e', ∑ e, (if adj e e' then S e' U ^ 2 else 0) ≤ 96 * S e' U ^ 2 := fun e' => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : Finset.univ.filter (fun e => adj e e') ⊆ Finset.univ.filter (adj e') := by
        intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, adj_symm he.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (deg_le e')
    have h3 : ∑ e, S e U ^ 2 ≤ 48 * Bm * (4 * energy U) := by
      rw [← local_sum hn U, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => Spair_sq hn Bb hB U e
    calc A U ≤ _ := h1
      _ = _ := h2
      _ ≤ (1 / 2) * ∑ e, 96 * S e U ^ 2 + (1 / 2) * ∑ e', 96 * S e' U ^ 2 := by
          gcongr with e _ e' _
          · exact hdeg1 e
          · exact hdeg2 e'
      _ = 96 * ∑ e, S e U ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ 96 * (48 * Bm * (4 * energy U)) := by gcongr
      _ = 18432 * Bm * energy U := by ring
  calc ∫ U, bare β U * A U ∂prior SUtwo n
      ≤ ∫ U, 18432 * Bm * (energy U * bare β U) ∂prior SUtwo n :=
        integral_mono (int ((bare_cont β).mul cA))
          (int (continuous_const.mul (energy_cont.mul (bare_cont β)))) fun U => by
            have := mul_le_mul_of_nonneg_left (hA U) (bare_pos β U).le
            linarith [this]
    _ = _ := integral_const_mul _ _

/-! ### Identification with the covariant block curvature, and running coupling -/

/-- The star coefficient as an imaginary quaternion. -/
def Bq (Bb : Edge (Site n) → Fin 3 → ℝ) (e : Edge (Site n)) : ℍ[ℝ] := mkq 0 (Bb e 0) (Bb e 1) (Bb e 2)

lemma inner_Bq (Bb : Edge (Site n) → Fin 3 → ℝ) (e : Edge (Site n)) (z : ℍ[ℝ]) :
    inner ℝ (Bq Bb e) (imQ z) = ∑ a : Fin 3, Bb e a * imL a z := by
  rw [inner_def, Fin.sum_univ_three]
  simp [Bq, imQ, imL, Quaternion.re_mul]
  ring

/-- **The block curvature is the sum of star pairings**:
`Σ_p ⟨curl^U B̄, Im fq_p⟩ = Σ_e ⟨B̄_e, Im(U_e s_e)⟩`. -/
theorem block_eq_stars (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (Bb : Edge (Site n) → Fin 3 → ℝ) :
    ∑ p, inner ℝ (curlU U (Bq Bb) p) (imQ (fq U p)) = ∑ e, Spair Bb e U := by
  have h := cov_block hn U (fun _ => 0) (Bq Bb)
  simp only [mul_zero, zero_mul, zero_sub, inner_neg_left] at h
  have h2 : ∀ e, ∑ p ∈ through e, -inner ℝ (Bq Bb e) (imQ ((lift (U e) : ℍ[ℝ]) * squat U p (pos e p))) =
      -Spair Bb e U := fun e => by
    rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [inner_Bq]
    unfold Spair sq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum (s := through e), map_sum, Finset.mul_sum]
  simp_rw [h2, Finset.sum_neg_distrib] at h
  linarith

/-- **Second-moment block inequality at running coupling** (actual Wilson measure, `β ≥ 1`):
`E_β[(Σ_p ⟨curl^U B̄, Im fq⟩)²] ≤ 18432 B_max (16 N_p + N_l (log 8π + (3/2) log β)) / β`,
uniformly in the torus size. -/
theorem block_L2 (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (Bb : Edge (Site n) → Fin 3 → ℝ) {Bm : ℝ}
    (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) (hBm : 0 ≤ Bm) :
    (∫ U, bare β U * (∑ p, inner ℝ (curlU U (Bq Bb) p) (imQ (fq U p))) ^ 2 ∂prior SUtwo n) /
        partition SUtwo n β ≤
      18432 * Bm * ((16 * (Fintype.card (Face (Per n)) : ℝ) + (Fintype.card (Edge (Site n)) : ℝ) *
        (Real.log (8 * π) + 3 / 2 * Real.log β)) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  simp_rw [block_eq_stars hn]
  have h := second_moment hn β Bb hB
  have hE := wilson_energy_mean (n := n) hβ
  rw [div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at hE
  calc _ ≤ 18432 * Bm * ∫ U, energy U * bare β U ∂prior SUtwo n := h
    _ ≤ 18432 * Bm * (((16 * (Fintype.card (Face (Per n)) : ℝ) + (Fintype.card (Edge (Site n)) : ℝ) *
        (Real.log (8 * π) + 3 / 2 * Real.log β)) / β) * partition SUtwo n β) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
