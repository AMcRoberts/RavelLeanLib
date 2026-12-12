import Foundations.Substitutions.WilsonTick.FluxSector

/-! The coupled conditional update on configurations.

* `condK`: the conditional link kernel at `e`: resample `U_e = Φ x` with `x ∼ law κ c`
  (`κ = β ‖s_e‖`, `c = s̄_e / ‖s_e‖`).
* `cond_expect` (DLR identity): for the actual SU(2) Wilson weight,
  `∫ bare(U_e := u) F(U_e := u) dHaar(u) = (∫ bare(U_e := u) dHaar(u)) · ∫ F d(condK U e)`. So `condK`
  is the actual conditional law of the link given all the others.
* `pair_kernel`: lifting the shared-noise coupling `Jacobi.pair_signed'`, there is a coupling `Γ` of
  `condK U e` and `condK U' e` on configuration pairs whose gauge-variant link distance
  `β Σ_l dlink²` equals the old one off `e` plus `2 β ‖x - x'‖²` at `e`, so
  `∫ β Σ_l dlink² dΓ ≤ β Σ_{l ≠ e} dlink(U,U')² + 2 [(1 + 2d) 5β Σ_a J_a² + (12/θ)(t d + (2+t) e^{-t/2} K)]`.
  `Refined.price_lip` transfers this to the gauge-invariant face observables.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- Resampling the link `e` of `U` to `Φ x`. -/
def resamp (U : Config SUtwo n) (e : Edge (Site n)) (x : S3) : Config SUtwo n :=
  Function.update U e (Φ x)

lemma resamp_meas (U : Config SUtwo n) (e : Edge (Site n)) : Measurable (resamp U e) :=
  (measurable_update U).comp Φ_meas

/-- **The conditional link kernel**. -/
def condK (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0) :
    Measure (Config SUtwo n) :=
  (law (β * ‖sq U e‖) (cq e U) (cq_norm e U hs)).map (resamp U e)

open Classical in
/-- Extension of a function on `S³` to `ℍ`. -/
def ext3 (G : S3 → ℝ) (q : ℍ[ℝ]) : ℝ :=
  if h : q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 then G ⟨q, h⟩ else 0

lemma ext3_val (G : S3 → ℝ) (x : S3) : ext3 G x = G x := by
  unfold ext3; rw [dif_pos x.2]

lemma law_integral' {κ : ℝ} (hκ : 1 ≤ κ) (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (G : S3 → ℝ) :
    ∫ x, G x ∂law κ c hc = (Zc κ)⁻¹ * ∫ x, G x * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
  have h := law_integral hκ c hc (ext3 G)
  simp only [ext3_val] at h
  exact h

lemma Z_pair {κ : ℝ} (c : ℍ[ℝ]) (hc : ‖c‖ = 1) :
    ∫ x, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ = Zc κ :=
  pairing_law c hc (fun t => Real.exp (κ * t)) (by fun_prop)

/-- **DLR identity**: `condK` is the actual conditional law of the link at `e`. -/
theorem cond_expect (hn : 2 ≤ (n : ℕ)) {β : ℝ} (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hκ : 1 ≤ β * ‖sq U e‖) (F : Config SUtwo n → ℝ) (hF : Measurable F) :
    ∫ u, bare β (Function.update U e u) * F (Function.update U e u) ∂SUtwo.probHaar =
      (∫ u, bare β (Function.update U e u) ∂SUtwo.probHaar) * ∫ V, F V ∂condK β U e hs := by
  have hns : 0 < ‖sq U e‖ := norm_pos_iff.mpr hs
  have hc : ‖cq e U‖ = 1 := cq_norm e U hs
  set E0 := Real.exp (-β * (Eout U e + (through e).card))
  have hbare : ∀ x : S3, bare β (Function.update U e (Φ x)) =
      E0 * Real.exp (β * ‖sq U e‖ * inner ℝ (x : ℍ[ℝ]) (cq e U)) := fun x => by
    have hpair : β * inner ℝ (x : ℍ[ℝ]) (star (sq U e)) =
        β * ‖sq U e‖ * inner ℝ (x : ℍ[ℝ]) (cq e U) := by
      simp only [cq, inner_smul_right]; field_simp
    rw [bare_update hn β U e (Φ x), pairing_Φ x (sq U e) _ (stapleSum_q U e), hpair]
  set κ := β * ‖sq U e‖
  set c := cq e U
  have hK : ∫ V, F V ∂condK β U e hs =
      (Zc κ)⁻¹ * ∫ x, F (resamp U e x) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
    unfold condK
    rw [integral_map (resamp_meas U e).aemeasurable hF.aestronglyMeasurable]
    exact law_integral' hκ c hc (fun x => F (resamp U e x))
  have hL : ∫ u, bare β (Function.update U e u) * F (Function.update U e u) ∂SUtwo.probHaar =
      (σ Set.univ).toReal⁻¹ *
        (E0 * ∫ x, F (resamp U e x) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ) := by
    rw [haar_integral]
    congr 1
    rw [(integral_const_mul (μ := σ) E0
      (fun x : S3 => F (resamp U e x) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c))).symm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hbare, resamp]; ring
  have hR : ∫ u, bare β (Function.update U e u) ∂SUtwo.probHaar =
      (σ Set.univ).toReal⁻¹ * (E0 * Zc κ) := by
    rw [haar_integral]
    congr 1
    simp_rw [hbare]
    rw [integral_const_mul, Z_pair c hc]
  rw [hL, hR, hK]
  have hZ : 0 < Zc κ := Zc_pos hκ
  set I := ∫ x, F (resamp U e x) * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ
  rw [show (σ Set.univ).toReal⁻¹ * (E0 * Zc κ) * ((Zc κ)⁻¹ * I) =
      (σ Set.univ).toReal⁻¹ * (E0 * I) * (Zc κ * (Zc κ)⁻¹) by ring, mul_inv_cancel₀ hZ.ne', mul_one]

/-! ### The coupled update on configuration pairs -/

lemma dlink_resamp (U U' : Config SUtwo n) (e : Edge (Site n)) (x x' : S3) :
    ∑ l, dlink (resamp U e x) (resamp U' e x') l ^ 2 =
      ∑ l ∈ univ.erase e, dlink U U' l ^ 2 + 2 * ‖(x : ℍ[ℝ]) - x'‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have hA : ∑ l ∈ univ.erase e, dlink (resamp U e x) (resamp U' e x') l ^ 2 =
      ∑ l ∈ univ.erase e, dlink U U' l ^ 2 := Finset.sum_congr rfl fun l hl => by
    have hne : l ≠ e := Finset.ne_of_mem_erase hl
    unfold dlink resamp; rw [Function.update_of_ne hne, Function.update_of_ne hne]
  have h := SU2.φ_dist (x : ℍ[ℝ]) x'
  have hd : dlink (resamp U e x) (resamp U' e x') e = √2 * ‖(x : ℍ[ℝ]) - x'‖ := by
    unfold dlink resamp
    rw [Function.update_self, Function.update_self]
    exact h
  rw [hA, hd, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

lemma law_univ {κ : ℝ} (hκ : 1 ≤ κ) (c : ℍ[ℝ]) (hc : ‖c‖ = 1) : law κ c hc Set.univ = 1 := by
  unfold law
  rw [Measure.map_apply (lmul_meas c hc) MeasurableSet.univ, Set.preimage_univ,
    dens_univ (fc_cont κ) (fc_nonneg hκ), fc_int hκ, ENNReal.ofReal_one]

/-- **Coupled conditional update on the paired block**. -/
theorem pair_kernel (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n)) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖)
    (hgauge : 1 ≤ (cq e U).re + (cq e U').re) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Γ : Measure (Config SUtwo n × Config SUtwo n),
      Γ.map Prod.fst = condK β U e (norm_pos_iff.mp (by linarith)) ∧
      Γ.map Prod.snd = condK β U' e (norm_pos_iff.mp (by linarith)) ∧
      ∫⁻ q, ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) ∂Γ ≤
        ENNReal.ofReal (β * ∑ l ∈ univ.erase e, dlink U U' l ^ 2 +
          2 * (β * (5 * ∑ a : Fin 3, Jc U U' e a ^ 2) * (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
            12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K))) := by
  have hs0 : 0 < ‖sq U e‖ := by linarith
  have hκ : 1 ≤ β * ‖sq U e‖ := hβθ.trans (by gcongr)
  obtain ⟨γ, h1, h2, h3⟩ := pair_signed' hn U U' e hβ hθ hβθ hs hs' hgauge ht
  set g2 : S3 × S3 → Config SUtwo n × Config SUtwo n := fun q => (resamp U e q.1, resamp U' e q.2)
  have hg2 : Measurable g2 :=
    ((resamp_meas U e).comp measurable_fst).prodMk ((resamp_meas U' e).comp measurable_snd)
  refine ⟨γ.map g2, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg2]
    have : Prod.fst ∘ g2 = resamp U e ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (resamp_meas U e) measurable_fst, h1]; rfl
  · rw [Measure.map_map measurable_snd hg2]
    have : Prod.snd ∘ g2 = resamp U' e ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (resamp_meas U' e) measurable_snd, h2]; rfl
  · have hγ : γ Set.univ = 1 := by
      have := congrArg (fun μ : Measure S3 => μ Set.univ) h1
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
      rw [this, law_univ hκ]
    have hmeasF : Measurable fun q : Config SUtwo n × Config SUtwo n =>
        ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) := by
      apply ENNReal.measurable_ofReal.comp
      refine measurable_const.mul (Finset.measurable_sum _ fun l _ => ?_)
      unfold dlink
      have : Continuous fun q : Config SUtwo n × Config SUtwo n =>
          ‖SUtwo.mat (q.1 l) - SUtwo.mat (q.2 l)‖ ^ 2 := by fun_prop
      exact this.measurable
    rw [lintegral_map hmeasF hg2]
    simp only [g2, dlink_resamp]
    set R0 := ∑ l ∈ univ.erase e, dlink U U' l ^ 2
    have hR0 : 0 ≤ R0 := Finset.sum_nonneg fun l _ => sq_nonneg _
    have hsplit : ∀ q : S3 × S3, ENNReal.ofReal (β * (R0 + 2 * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2)) =
        ENNReal.ofReal (β * R0) + 2 * ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := fun q => by
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hβ.le hR0) (mul_nonneg hβ.le (by positivity)),
        show β * (2 * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) = 2 * (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) by ring,
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [hsplit]
    have hmq : Measurable fun q : S3 × S3 => ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := by
      apply ENNReal.measurable_ofReal.comp
      exact (continuous_const.mul (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm.pow 2)).measurable
    rw [lintegral_add_right _ (hmq.const_mul _), lintegral_const, hγ, mul_one,
      lintegral_const_mul _ hmq]
    have hK : 16 ≤ K := K_ge
    have hB : 0 ≤ ‖sq U e - sq U' e‖ := norm_nonneg _
    have hJ : 0 ≤ ∑ a : Fin 3, Jc U U' e a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h8 : 0 ≤ 8 * K * ‖sq U e - sq U' e‖ / θ :=
      div_nonneg (mul_nonneg (by linarith) hB) hθ.le
    have h12 : 0 ≤ 12 / θ := div_nonneg (by norm_num) hθ.le
    have h3' : 0 ≤ (2 + t) * Real.exp (-(t / 2)) * K :=
      mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (by linarith)
    have hX : 0 ≤ β * (5 * ∑ a : Fin 3, Jc U U' e a ^ 2) *
        (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
        12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K) :=
      add_nonneg (mul_nonneg (mul_nonneg hβ.le (mul_nonneg (by norm_num) hJ)) (by linarith))
        (mul_nonneg h12 (add_nonneg (mul_nonneg ht h8) h3'))
    calc ENNReal.ofReal (β * R0) + 2 * ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ
        ≤ ENNReal.ofReal (β * R0) + 2 * ENNReal.ofReal
            (β * (5 * ∑ a : Fin 3, Jc U U' e a ^ 2) * (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
              12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (mul_nonneg hβ.le hR0) (mul_nonneg (by norm_num) hX)]

end

end Foundations.Substitutions.WilsonTick.Orient
