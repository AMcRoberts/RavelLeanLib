import Foundations.Substitutions.WilsonTick.OneLink
import Foundations.Substitutions.WilsonTick.Density
import Foundations.Substitutions.WilsonTick.Radial

/-! The radial estimate under the actual SU(2) Wilson law.

Sphere level (`σ` the unit-sphere measure, `c` a unit quaternion):

* `pairing_law`: `⟪x, c⟫` has the same `σ`-law as `Re x` (right multiplication by `c̄` preserves `σ`).
* `cond_radial`: `∫ g(1 - ⟪x,c⟫) e^{κ⟪x,c⟫} dσ = σ(S³) (2/π) e^κ ∫₀² g(v) rad κ v dv`. Together with
  `Density.first_coord` this is the exact radial reduction used in `Radial`.
* `cond_mean`, `cond_moment`: for `κ ≥ 1`, `E[κ v] ≤ 2K` and `E[e^{κ v / 2}] ≤ K` under the weight
  `e^{κ⟪x,c⟫} dσ`, with `v = 1 - ⟪x,c⟫`.

Actual Wilson law (`G = SUtwo`, `n ≥ 2`, `β ≥ 0`), written in vendor matrices:
`κ_e = β ‖S_e‖ / √2` (`kap`, equal to `β |s_e|` for the staple quaternion) and
`κ_e v_e = κ_e - β Re tr (U_e S_e) / 2` (`dev`).

* `law_mean` (`t ≥ 1`): `∫ bare · κ_e v_e 1{κ_e ≥ t} dprior ≤ 2K ∫ bare · 1{κ_e ≥ t} dprior`, i.e.
  `E_β[κ_e v_e ; κ_e ≥ t] ≤ 2K · P_β(κ_e ≥ t)` for the actual finite-volume Wilson measure.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere mulRightIso sphere_mul_right)
open Foundations.Substitutions.WilsonTick.Radial (rad A K moment_bound mean_bound A_pos)
open scoped Quaternion Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

/-! ### Sphere level -/

/-- `⟪x, c⟫` and `Re x` have the same law under `σ`. -/
theorem pairing_law (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (h : ℝ → ℝ) (hh : Continuous h) :
    ∫ x, h (inner ℝ (x : ℍ[ℝ]) c) ∂σ = ∫ x, h (x : ℍ[ℝ]).re ∂σ := by
  have hsc : ‖star c‖ = 1 := by simpa using hc
  have hT := sphere_mul_right (star c) hsc
  have hf : AEStronglyMeasurable (fun y : S3 => h (y : ℍ[ℝ]).re)
      (σ.map (onSphere (mulRightIso (star c) hsc))) :=
    (hh.comp (Quaternion.continuous_re.comp continuous_subtype_val)).aestronglyMeasurable
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg h (Quaternion.inner_def _ _)

/-- **Radial reduction**. -/
theorem cond_radial (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (κ : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x, g (1 - inner ℝ (x : ℍ[ℝ]) c) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ =
      (σ Set.univ).toReal * (2 / π) * (Real.exp κ * ∫ v in (0 : ℝ)..2, g v * rad κ v) := by
  refine (pairing_law c hc (fun t => g (1 - t) * Real.exp (κ * t)) (by fun_prop)).trans ?_
  refine (Density.first_coord (h := fun t => g (1 - t) * Real.exp (κ * t)) (by fun_prop)).trans ?_
  congr 1
  have e : ∀ t : ℝ, g (1 - t) * Real.exp (κ * t) * √(1 - t ^ 2) =
      Real.exp κ * (g (1 - t) * rad κ (1 - t)) := fun t => by
    unfold rad
    rw [show (1 - t) * (2 - (1 - t)) = 1 - t ^ 2 by ring,
      show Real.exp (κ * t) = Real.exp κ * Real.exp (-(κ * (1 - t))) by
        rw [← Real.exp_add]; ring_nf]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun v => g v * rad κ v)]
  norm_num

lemma C_pos : 0 < (σ Set.univ).toReal * (2 / π) := by
  have := σ_univ_pos; have := Real.pi_pos; positivity

/-- The normalizer. -/
lemma cond_norm (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (κ : ℝ) :
    ∫ x, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ =
      (σ Set.univ).toReal * (2 / π) * (Real.exp κ * A κ) := by
  have h := cond_radial c hc κ (fun _ => 1) continuous_const
  simp only [one_mul] at h
  rw [h]; rfl

/-- **Conditional mean**: `E[κ v] ≤ 2K` for `κ ≥ 1`. -/
theorem cond_mean (c : ℍ[ℝ]) (hc : ‖c‖ = 1) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∫ x, κ * (1 - inner ℝ (x : ℍ[ℝ]) c) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ ≤
      2 * K * ∫ x, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
  rw [cond_radial c hc κ (fun v => κ * v) (by fun_prop), cond_norm c hc κ]
  have hm := mean_bound hκ
  rw [div_le_iff₀ (A_pos hκ)] at hm
  have hC := C_pos
  have he := Real.exp_pos κ
  have : Real.exp κ * ∫ v in (0 : ℝ)..2, κ * v * rad κ v ≤ Real.exp κ * (2 * K * A κ) :=
    mul_le_mul_of_nonneg_left hm he.le
  nlinarith [mul_le_mul_of_nonneg_left this hC.le]

/-- **Conditional exponential moment**: `E[e^{κ v / 2}] ≤ K` for `κ ≥ 1`. -/
theorem cond_moment (c : ℍ[ℝ]) (hc : ‖c‖ = 1) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∫ x, Real.exp (κ * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ ≤
      K * ∫ x, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
  rw [cond_radial c hc κ (fun v => Real.exp (κ * v / 2)) (by fun_prop), cond_norm c hc κ]
  have hm := moment_bound hκ
  rw [div_le_iff₀ (A_pos hκ)] at hm
  have hC := C_pos
  have he := Real.exp_pos κ
  have : Real.exp κ * ∫ v in (0 : ℝ)..2, Real.exp (κ * v / 2) * rad κ v ≤ Real.exp κ * (K * A κ) :=
    mul_le_mul_of_nonneg_left hm he.le
  nlinarith [mul_le_mul_of_nonneg_left this hC.le]

/-! ### The actual Wilson law -/

variable {G : Gauge} {n : Side}

lemma inner_eval (e : Edge (Site n)) (H : Config G n → ℝ) (hH : Measurable H) (U : Config G n) :
    ∫ V, H (Replica.exch (univ.erase e) (U, V)).1 ∂prior G n =
      ∫ u, H (Function.update U e u) ∂G.probHaar := by
  simp only [exch_update]
  have hev := measurePreserving_eval (fun _ : Edge (Site n) => G.probHaar) e
  have key := integral_map (μ := Measure.pi fun _ : Edge (Site n) => G.probHaar)
    hev.measurable.aemeasurable (f := fun u => H (Function.update U e u))
    (hH.comp (measurable_update U)).aestronglyMeasurable
  rw [hev.map_eq] at key
  exact key.symm

/-- One-link averages of bounded measurable functions are integrable. -/
lemma update_integrable (e : Edge (Site n)) {H : Config G n → ℝ} (hH : Measurable H) {C : ℝ}
    (hC : ∀ U, |H U| ≤ C) :
    Integrable (fun U => ∫ u, H (Function.update U e u) ∂G.probHaar) (prior G n) := by
  have hmeas : Measurable fun q : Config G n × Config G n => H (Replica.exch (univ.erase e) q).1 :=
    hH.comp (measurable_fst.comp (Replica.exch_preserving G.probHaar (univ.erase e)).measurable)
  have hint : Integrable (fun q : Config G n × Config G n => H (Replica.exch (univ.erase e) q).1)
      ((prior G n).prod (prior G n)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by simpa using hC _)
  exact hint.integral_prod_left.congr
    (Filter.Eventually.of_forall fun U => inner_eval e H hH U)

lemma Xm_cont (p : Face (Per n)) (k : Fin 4) : Continuous fun U : Config G n => Xm U p k := by
  unfold Xm Step.read; split <;> fun_prop

lemma staple_cont (p : Face (Per n)) (k : Fin 4) : Continuous fun U : Config G n => staple U p k := by
  unfold staple
  have h := ((Xm_cont (G := G) p (k + 1)).mul (Xm_cont p (k + 2))).mul (Xm_cont p (k + 3))
  split
  · exact continuous_star.comp h
  · exact h

lemma stapleSum_cont (e : Edge (Site n)) : Continuous fun U : Config G n => stapleSum U e :=
  continuous_finsetSum _ fun p _ => staple_cont p _

/-- `κ_e = β ‖S_e‖ / √2`. -/
def kap (β : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) : ℝ := β * ‖stapleSum U e‖ / √2

/-- `κ_e v_e = κ_e - β Re tr (U_e S_e) / 2`. -/
def dev (β : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) : ℝ :=
  kap β e U - β * ((SUtwo.mat (U e) * stapleSum U e).trace.re / 2)

/-- The event `κ_e ≥ t`. -/
def big (β t : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) : ℝ := if t ≤ kap β e U then 1 else 0

lemma kap_cont (β : ℝ) (e : Edge (Site n)) : Continuous (kap (n := n) β e) := by
  unfold kap; have := stapleSum_cont (G := SUtwo) (n := n) e; fun_prop

lemma dev_cont (β : ℝ) (e : Edge (Site n)) : Continuous (dev (n := n) β e) := by
  unfold dev
  have h1 := kap_cont (n := n) β e
  have h2 := stapleSum_cont (G := SUtwo) (n := n) e
  have h3 : Continuous fun U : Config SUtwo n => SUtwo.mat (U e) := by fun_prop
  have h4 : Continuous fun U : Config SUtwo n => (SUtwo.mat (U e) * stapleSum U e).trace.re :=
    Complex.continuous_re.comp ((h3.mul h2).matrix_trace)
  fun_prop

lemma big_meas (β t : ℝ) (e : Edge (Site n)) : Measurable (big (n := n) β t e) :=
  Measurable.ite (measurableSet_le measurable_const (kap_cont β e).measurable)
    measurable_const measurable_const

lemma big_bound (β t : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) : |big β t e U| ≤ 1 := by
  unfold big; split_ifs <;> simp

lemma norm_stapleSum (U : Config SUtwo n) (e : Edge (Site n)) :
    ‖stapleSum U e‖ = √2 * ‖sq U e‖ := by
  have h : ‖stapleSum U e‖ ^ 2 = 2 * ‖sq U e‖ ^ 2 := by
    rw [stapleSum_q]; exact SU2.φ_norm_sq _
  rw [← Real.sqrt_sq (norm_nonneg (stapleSum U e)), h, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _)]

lemma kap_eq (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n)) : kap β e U = β * ‖sq U e‖ := by
  unfold kap; rw [norm_stapleSum]; field_simp

/-- The pointwise (one outside configuration) comparison. -/
lemma inner_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (_hβ : 0 ≤ β) {t : ℝ} (ht : 1 ≤ t) (e : Edge (Site n))
    (U : Config SUtwo n) :
    ∫ u, bare β (Function.update U e u) * (dev β e (Function.update U e u) *
        big β t e (Function.update U e u)) ∂SUtwo.probHaar ≤
      2 * K * ∫ u, bare β (Function.update U e u) * big β t e (Function.update U e u) ∂SUtwo.probHaar := by
  set s := sq U e
  have hkap : ∀ u, kap β e (Function.update U e u) = kap β e U := fun u => by
    unfold kap; rw [stapleSum_update hn]
  have hbig : ∀ u, big β t e (Function.update U e u) = big β t e U := fun u => by
    unfold big; rw [hkap]
  have hdev : ∀ x : S3, dev β e (Function.update U e (Φ x)) =
      β * ‖s‖ - β * inner ℝ (x : ℍ[ℝ]) (star s) := fun x => by
    unfold dev
    rw [hkap, kap_eq, Function.update_self, stapleSum_update hn]
    have := pairing_Φ x s (stapleSum U e) (stapleSum_q U e)
    rw [repDim_two] at this
    rw [this]
  have hbare : ∀ x : S3, bare β (Function.update U e (Φ x)) =
      Real.exp (-β * (Eout U e + (through e).card)) * Real.exp (β * inner ℝ (x : ℍ[ℝ]) (star s)) :=
    fun x => by
      rw [bare_update hn β U e (Φ x), pairing_Φ x s _ (stapleSum_q U e)]
  rw [haar_integral, haar_integral]
  simp_rw [hbig, hbare, hdev]
  set E0 := Real.exp (-β * (Eout U e + (through e).card))
  have hE0 : 0 < E0 := Real.exp_pos _
  have hσ := σ_univ_pos
  unfold big
  split_ifs with hk
  · rw [kap_eq] at hk
    change t ≤ β * ‖s‖ at hk
    replace hk : 1 ≤ β * ‖s‖ := ht.trans hk
    have hs : s ≠ 0 := fun h0 => by rw [h0, norm_zero, mul_zero] at hk; linarith
    have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs
    set κ := β * ‖s‖
    set c : ℍ[ℝ] := ‖s‖⁻¹ • star s
    have hc : ‖c‖ = 1 := by
      simp only [c, norm_smul, norm_star, norm_inv, norm_norm]; field_simp
    have hpair : ∀ x : S3, β * inner ℝ (x : ℍ[ℝ]) (star s) = κ * inner ℝ (x : ℍ[ℝ]) c := fun x => by
      simp only [c, κ, inner_smul_right]; field_simp
    have hm := cond_mean c hc hk
    have hl : ∀ x : S3, E0 * Real.exp (β * inner ℝ (x : ℍ[ℝ]) (star s)) *
        ((κ - β * inner ℝ (x : ℍ[ℝ]) (star s)) * 1) =
        E0 * (κ * (1 - inner ℝ (x : ℍ[ℝ]) c) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c)) := fun x => by
      rw [hpair x]; ring
    have hr : ∀ x : S3, E0 * Real.exp (β * inner ℝ (x : ℍ[ℝ]) (star s)) * 1 =
        E0 * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) := fun x => by rw [hpair x]; ring
    simp_rw [hl, hr, integral_const_mul]
    have hσ' : 0 ≤ (σ Set.univ).toReal⁻¹ := (inv_pos.mpr hσ).le
    have := mul_le_mul_of_nonneg_left hm (mul_nonneg hσ' hE0.le)
    nlinarith [this]
  · simp

/-- **Radial mean bound under the actual Wilson law**:
`E_β[κ_e v_e ; κ_e ≥ t] ≤ 2K · P_β(κ_e ≥ t)` for any threshold `t ≥ 1` (unnormalized form). -/
theorem law_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 1 ≤ t) (e : Edge (Site n)) :
    ∫ U, bare β U * (dev β e U * big β t e U) ∂prior SUtwo n ≤
      2 * K * ∫ U, bare β U * big β t e U ∂prior SUtwo n := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (dev_cont (n := n) β e).continuousOn
  have hD' : ∀ U, |dev β e U| ≤ D := fun U => by simpa using hD U (Set.mem_univ _)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD' (fun _ => 1))
  have hb1 : ∀ U : Config SUtwo n, |bare β U| ≤ 1 := fun U => by
    rw [abs_of_pos (bare_pos β U)]; exact bare_le_one hβ U
  have m1 : Measurable fun U : Config SUtwo n => bare β U * (dev β e U * big β t e U) :=
    (measurable_bare β).mul ((dev_cont β e).measurable.mul (big_meas β t e))
  have m2 : Measurable fun U : Config SUtwo n => bare β U * big β t e U :=
    (measurable_bare β).mul (big_meas β t e)
  have b1 : ∀ U : Config SUtwo n, |bare β U * (dev β e U * big β t e U)| ≤ D := fun U => by
    rw [abs_mul, abs_mul]
    have := hb1 U; have := hD' U; have := big_bound β t e U
    calc |bare β U| * (|dev β e U| * |big β t e U|) ≤ 1 * (D * 1) := by gcongr
      _ = D := by ring
  have b2 : ∀ U : Config SUtwo n, |bare β U * big β t e U| ≤ 1 := fun U => by
    rw [abs_mul]
    have := hb1 U; have := big_bound β t e U
    calc |bare β U| * |big β t e U| ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  rw [prior_update e m1 b1, prior_update e m2 b2, ← integral_const_mul]
  exact integral_mono (update_integrable e m1 b1) ((update_integrable e m2 b2).const_mul _)
    fun U => inner_mean hn hβ ht e U

end

end Foundations.Substitutions.WilsonTick.Orient
