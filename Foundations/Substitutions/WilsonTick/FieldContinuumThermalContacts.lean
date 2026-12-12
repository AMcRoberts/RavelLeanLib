import Foundations.Substitutions.WilsonTick.BridgeVariance
import Foundations.Substitutions.WilsonTick.CloseReplicaCoverage

/-! A strong staple puts positive mass in a cap of any prescribed
fraction of its thermal width. This supplies a tunable local
matching event before estimating transmission through larger windows. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory intervalIntegral Real YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (rad A)
open Foundations.Spectral.MatchedExchange (normalized)
open scoped Quaternion
noncomputable section

/-- A continuous test lying below the small-cap indicator. -/
private def thermalBump (κ η v : ℝ) : ℝ := max 0 (1-κ*v/η)

private theorem thermal_bump_radial {κ η : ℝ} (hκ : 1 ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) :
    η^2 * Real.exp (-1) / (32 * (κ * √κ)) ≤
      ∫ v in (0 : ℝ)..2, thermalBump κ η v * rad κ v := by
  have k0 : 0 < κ := by linarith
  have ks : 0 < √κ := Real.sqrt_pos.mpr k0
  let lo := η / (4*κ)
  let hi := η / (2*κ)
  have l0 : 0 ≤ lo := by dsimp [lo]; positivity
  have hle : lo ≤ hi := by
    unfold lo hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg hη.le k0.le]
  have hhi : hi ≤ 1 := by
    unfold hi
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcont : Continuous (fun v => thermalBump κ η v * rad κ v) := by
    unfold thermalBump
    exact (continuous_const.max (by fun_prop)).mul (Radial.rad_cont κ)
  have hsub := integral_mono_interval (μ := volume) l0 hle (hhi.trans (by norm_num))
    (Filter.Eventually.of_forall fun v => mul_nonneg (le_max_left _ _) (Radial.rad_nonneg κ v))
    (hcont.intervalIntegrable 0 2)
  have point (v) (hv : v ∈ Set.Icc lo hi) :
      (1 / 2 : ℝ) * (Real.exp (-1) * (η / (4 * √κ))) ≤ thermalBump κ η v * rad κ v := by
    have hv0 : 0 ≤ v := l0.trans hv.1
    have hv1 : v ≤ 1 := hv.2.trans hhi
    have ht : κ * v ≤ η / 2 := by
      have h := (le_div_iff₀ (show 0 < 2*κ by positivity)).mp hv.2
      linarith only [h]
    have hm : 1 / 2 ≤ thermalBump κ η v := by
      unfold thermalBump
      apply le_max_of_le_right
      have h := (div_le_iff₀ hη).mpr (ht.trans_eq (by ring : η/2 = (1/2)*η))
      linarith
    have hs : η / (4 * √κ) ≤ √(v * (2 - v)) := by
      have h₁ : (η / (4 * √κ))^2 ≤ lo := by
        unfold lo
        rw [div_pow, mul_pow, Real.sq_sqrt k0.le]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hη.le) k0.le,
          mul_nonneg hη.le k0.le]
      have h₂ : v ≤ v * (2-v) := by nlinarith only [mul_nonneg hv0 (sub_nonneg.mpr hv1)]
      exact (Real.le_sqrt (by positivity) (mul_nonneg hv0 (by linarith only [hv1]))).mpr
        (h₁.trans (hv.1.trans h₂))
    have he : Real.exp (-1) ≤ Real.exp (-(κ*v)) := Real.exp_le_exp.mpr (by linarith only [ht,hη1])
    exact mul_le_mul hm (mul_le_mul he hs (by positivity) (Real.exp_pos _).le)
      (by positivity) (le_max_left _ _)
  have lower := integral_mono_on hle (intervalIntegrable_const (μ := volume))
    (hcont.intervalIntegrable lo hi) point
  rw [intervalIntegral.integral_const, smul_eq_mul] at lower
  refine le_trans ?_ (lower.trans hsub)
  unfold hi lo
  field_simp [k0.ne', ks.ne']
  norm_num

/-- For every fixed fraction of the thermal width, the actual
normalized staple law has a positive probability independent of its
concentration. This allows the cap to be chosen for the required
local contact estimate. -/
theorem staple_small_thermal_cap_mass (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ η : ℝ} (hκ : 1 ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) :
    η^2 * Real.exp (-1) / 128 ≤
      ∫ x : S3 in {x | κ * (1 - inner ℝ (x : ℍ[ℝ]) c) ≤ η},
        normalized σ (fun z : S3 => κ * inner ℝ (z : ℍ[ℝ]) c) x ∂σ := by
  let g := thermalBump κ η
  let v := fun x : S3 => 1 - inner ℝ (x : ℍ[ℝ]) c
  let W := fun x : S3 => Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c)
  let cap := {x : S3 | κ * v x ≤ η}
  let Z := ∫ x, W x ∂σ
  have k0 : 0 < κ := by linarith
  have ks : 0 < √κ := Real.sqrt_pos.mpr k0
  have gc : Continuous g := by unfold g thermalBump; fun_prop
  have vc : Continuous v := continuous_const.sub (continuous_subtype_val.inner continuous_const)
  have wc : Continuous W := Real.continuous_exp.comp
    (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  have mcap : MeasurableSet cap := measurableSet_le (vc.const_mul κ).measurable measurable_const
  have wpos : ∀ x, 0 < W x := fun _ => Real.exp_pos _
  have radial := cond_radial c hc κ g gc
  have norm : Z = (σ Set.univ).toReal * (2 / Real.pi) * (Real.exp κ * A κ) :=
    cond_norm c hc κ
  have zp : 0 < Z := by
    rw [norm]
    exact mul_pos C_pos (mul_pos (Real.exp_pos _) (Radial.A_pos hκ))
  have vi (x : S3) : 0 ≤ v x := by
    have h := Radial.dist_center (x : ℍ[ℝ]) c (by simp) hc
    dsimp [v]
    nlinarith only [h, sq_nonneg ‖(x : ℍ[ℝ]) - c‖]
  have lower : (∫ x, g (v x) * W x ∂σ) ≤ ∫ x in cap, W x ∂σ := by
    rw [← MeasureTheory.integral_indicator mcap]
    apply MeasureTheory.integral_mono
      (((gc.comp vc).mul wc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator mcap)
    intro x
    by_cases hx : x ∈ cap
    · rw [Set.indicator_of_mem hx]
      apply mul_le_of_le_one_left (wpos x).le
      exact max_le zero_le_one (by
        have h := div_nonneg (mul_nonneg k0.le (vi x)) hη.le
        linarith only [h])
    · rw [Set.indicator_of_notMem hx]
      have h : η < κ * v x := lt_of_not_ge hx
      have h0 : 1 - κ * v x / η ≤ 0 := by
        have he := (le_div_iff₀ hη).mpr (by simpa using h.le : (1 : ℝ)*η ≤ _)
        linarith
      simp [g, thermalBump, max_eq_left h0]
  have nbound : A κ ≤ 4 / (κ * √κ) := by
    refine (Radial.A_upper k0).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have r2 : √(2:ℝ) ≤ 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have exp1 : Real.exp (-(1/2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith only [mul_le_mul r2 exp1 (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  have hcap : η^2 * Real.exp (-1) / 128 * A κ ≤
      ∫ v in (0:ℝ)..2, g v * rad κ v := by
    calc
      _ ≤ (η^2 * Real.exp (-1) / 128) * (4 / (κ * √κ)) :=
        mul_le_mul_of_nonneg_left nbound (by positivity)
      _ = η^2 * Real.exp (-1) / (32 * (κ * √κ)) := by ring
      _ ≤ _ := thermal_bump_radial hκ hη hη1
  change η^2 * Real.exp (-1) / 128 ≤ ∫ x in cap, W x / Z ∂σ
  rw [MeasureTheory.integral_div]
  apply (le_div_iff₀ zp).mpr
  apply le_trans _ lower
  rw [norm, radial]
  have h := mul_le_mul_of_nonneg_left hcap
    (show 0 ≤ (σ Set.univ).toReal * (2 / Real.pi) * Real.exp κ by positivity)
  nlinarith only [h]

/-- Two matched conditional staples may have different strengths.
They enter a common small thermal neighborhood with probability
bounded below by the product of their two cap probabilities. -/
theorem staple_two_small_thermal_draws (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ κ' η : ℝ} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hη : 0 < η) (hη1 : η ≤ 1) :
    let cap := fun t => {x : S3 | t * (1 - inner ℝ (x : ℍ[ℝ]) c) ≤ η}
    let p := fun t => normalized σ (fun z : S3 => t * inner ℝ (z : ℍ[ℝ]) c)
    (η^2 * Real.exp (-1) / 128)^2 ≤
      ∫ x in cap κ, ∫ y in cap κ', p κ x * p κ' y ∂σ ∂σ := by
  intro cap p
  have h := staple_small_thermal_cap_mass c hc hκ hη hη1
  have h' := staple_small_thermal_cap_mass c hc hκ' hη hη1
  have h0 : 0 ≤ η^2 * Real.exp (-1) / 128 := by positivity
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const, pow_two]
  exact mul_le_mul h h' h0 (h0.trans h)

/-- If the two draws land in the small caps, their discrepancy after
multiplication by the inverse coupling is as small as the chosen
thermal fraction. The centers must be aligned in the same frame. -/
theorem staple_small_thermal_pair_discrepancy (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {β θ κ κ' η : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hk : β * θ ≤ κ) (hk' : β * θ ≤ κ')
    (x y : S3)
    (hx : κ * (1 - inner ℝ (x : ℍ[ℝ]) c) ≤ η)
    (hy : κ' * (1 - inner ℝ (y : ℍ[ℝ]) c) ≤ η) :
    β * ‖(x : ℍ[ℝ]) - (y : ℍ[ℝ])‖^2 ≤ 8 * η / θ := by
  have single (u : S3) (t : ℝ) (ht : β*θ ≤ t)
      (cap : t*(1-inner ℝ (u : ℍ[ℝ]) c) ≤ η) :
      β * θ * ‖(u : ℍ[ℝ]) - c‖^2 ≤ 2 * η := by
    have hd := Radial.dist_center (u : ℍ[ℝ]) c (by simp) hc
    have hv : 0 ≤ 1 - inner ℝ (u : ℍ[ℝ]) c := by
      nlinarith only [hd, sq_nonneg ‖(u : ℍ[ℝ]) - c‖]
    have hm := (mul_le_mul_of_nonneg_right ht hv).trans cap
    rw [hd]
    linarith only [hm]
  have hx' := single x κ hk hx
  have hy' := single y κ' hk' hy
  have htri : ‖(x : ℍ[ℝ]) - (y : ℍ[ℝ])‖ ≤ ‖(x : ℍ[ℝ]) - c‖ + ‖(y : ℍ[ℝ]) - c‖ := by
    have h := norm_add_le ((x : ℍ[ℝ]) - c) (c - (y : ℍ[ℝ]))
    rw [sub_add_sub_cancel] at h
    simpa only [norm_sub_rev c (y : ℍ[ℝ])] using h
  have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq : ‖(x : ℍ[ℝ]) - (y : ℍ[ℝ])‖^2 ≤
      2 * (‖(x : ℍ[ℝ]) - c‖^2 + ‖(y : ℍ[ℝ]) - c‖^2) := by
    nlinarith only [hs, sq_nonneg (‖(x : ℍ[ℝ]) - c‖ - ‖(y : ℍ[ℝ]) - c‖)]
  apply (le_div_iff₀ hθ).mpr
  have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg hβ.le hθ.le)
  nlinarith only [hh,hx',hy']


/-- Four aligned small-cap link pairs give a local common Wilson
weight at least (e^{-32η/θ}) times the original paired weight,
for any choice of the two plaquette colorings. -/
theorem paired_plaquette_small_thermal_match {n : Side} {β θ η : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hη : 0 < η)
    (U V : Config SUtwo n) (p : Face (Per n))
    (η₀ η₁ : Edge (Site n) → Bool) (c : Fin 4 → ℍ[ℝ])
    (hc : ∀ j, ‖c j‖ = 1) (κ κ' : Fin 4 → ℝ)
    (strong : ∀ j, β * θ ≤ κ j) (strong' : ∀ j, β * θ ≤ κ' j)
    (cap : ∀ j, κ j * (1 - inner ℝ (qread U p j) (c j)) ≤ η)
    (cap' : ∀ j, κ' j * (1 - inner ℝ (qread V p j) (c j)) ≤ η) :
    Real.exp (-(32 * η / θ)) * pairedPlaquetteWeight β U V p η₀ ≤
      pairedPlaquetteWeight β U V p η₁ := by
  let r := √(8 * η / (β*θ))
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r^2 = 8 * η / (β*θ) := Real.sq_sqrt (by positivity)
  have bound (j : Fin 4) : dq U V p j ≤ r := by
    let x : S3 := ⟨qread U p j, by
      rw [S3, Metric.mem_sphere, dist_zero_right, qread_norm]⟩
    let y : S3 := ⟨qread V p j, by
      rw [S3, Metric.mem_sphere, dist_zero_right, qread_norm]⟩
    have h := staple_small_thermal_pair_discrepancy (c j) (hc j) hβ hθ
      (strong j) (strong' j) x y (cap j) (cap' j)
    change β * (dq U V p j)^2 ≤ _ at h
    apply (sq_le_sq₀ (norm_nonneg _) r0).mp
    apply le_of_mul_le_mul_left _ hβ
    rw [r2]
    refine h.trans_eq ?_
    field_simp [hβ.ne',hθ.ne']
  have h := paired_plaquette_close_match hβ.le U V p η₀ η₁ bound
  rw [r2, show -4 * β * (8 * η / (β * θ)) = -(32 * η / θ) by
    field_simp [hβ.ne',hθ.ne']; ring] at h
  exact h


/-- On a prescribed set of small-cap contacts, requiring all of them
to stay active pays a product of the corresponding loss factors.
All other plaquette interactions are summed out exactly. -/
theorem required_small_thermal_contacts {n : Side} {β θ η : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hη : 0 < η)
    (U V : Config SUtwo n) (color : Edge (Site n) → Bool) (S : Finset (Face (Per n)))
    (c : Face (Per n) → Fin 4 → ℍ[ℝ]) (κ κ' : Face (Per n) → Fin 4 → ℝ)
    (hc : ∀ p ∈ S, ∀ j, ‖c p j‖ = 1)
    (strong : ∀ p ∈ S, ∀ j, β*θ ≤ κ p j)
    (strong' : ∀ p ∈ S, ∀ j, β*θ ≤ κ' p j)
    (cap : ∀ p ∈ S, ∀ j, κ p j * (1 - inner ℝ (qread U p j) (c p j)) ≤ η)
    (cap' : ∀ p ∈ S, ∀ j, κ' p j * (1 - inner ℝ (qread V p j) (c p j)) ≤ η) :
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter (fun A => S ⊆ A),
      Foundations.Spectral.ReplicaCluster.expansionWeight (pairedPlaquetteWeight β U V)
        (pairedPlaquetteCommon β U V) Finset.univ A color) ≤
      (∏ p, pairedPlaquetteWeight β U V p color) * (1 - Real.exp (-(32*η/θ)))^S.card := by
  classical
  let w := pairedPlaquetteWeight β U V
  let b := pairedPlaquetteCommon β U V
  let q := 1 - Real.exp (-(32*η/θ))
  have one (p : Face (Per n)) (hp : p ∈ S) : w p color - b p ≤ w p color * q := by
    have glob : Real.exp (-(32*η/θ)) * w p color ≤ b p := by
      unfold b pairedPlaquetteCommon
      exact Finset.le_inf' _ _ fun color' _ => paired_plaquette_small_thermal_match hβ hθ hη
        U V p color color' (c p) (hc p hp) (κ p) (κ' p)
        (strong p hp) (strong' p hp) (cap p hp) (cap' p hp)
    dsimp only [q]
    linarith
  rw [Foundations.Spectral.ReplicaCluster.required_interaction_weight w b Finset.univ S
    (Finset.subset_univ S)]
  calc
    _ ≤ (∏ p ∈ S, w p color * q) * ∏ p ∈ Finset.univ \ S, w p color :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr (paired_common_le β U V _ color)) one)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ S) (f := fun p => w p color)]
      simp only [Finset.prod_const, q]
      ring


end
end Foundations.Substitutions.WilsonTick.Orient
