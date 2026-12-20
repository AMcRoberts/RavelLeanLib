import Foundations.Substitutions.WilsonTick.RavelFixedCutCharge

/-! # The crossing square on the limiting Wilson spectral law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
noncomputable section

def continuumCharge (ρ : Measure ℝ) (r : ℝ) :=
  zoomWeight r * ∫ E, Real.exp (-r*E) * (1-Real.exp (-(endRadius-r)*E))^2 ∂ρ

theorem charge_read {ρ : Measure ℝ} (cut : HasEnergyCutoffs ρ)
    {r : ℝ} (hr : 0 < r) (fit : r ≤ endRadius) :
    continuumCharge ρ r = zoomWeight r *
      (energyRead ρ r - 2*energyRead ρ endRadius + energyRead ρ (2*endRadius-r)) := by
  have a := energyRead_integrable cut hr
  have b := (energyRead_integrable cut end_pos).const_mul 2
  have c := energyRead_integrable cut (by linarith : 0 < 2*endRadius-r)
  have ab : Integrable (fun E => Real.exp (-r*E) - 2*Real.exp (-endRadius*E)) ρ := a.sub b
  unfold continuumCharge energyRead
  rw [← integral_const_mul (2:ℝ),← integral_sub a b,← integral_add ab c]
  apply congrArg (zoomWeight r * ·)
  apply integral_congr_ae
  filter_upwards with E
  have e : Real.exp (-r*E)*Real.exp (-(endRadius-r)*E) = Real.exp (-endRadius*E) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have f : Real.exp (-r*E)*Real.exp (-(endRadius-r)*E)^2 = Real.exp (-(2*endRadius-r)*E) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [← f,← e]
  ring

theorem weight_zero : Tendsto zoomWeight (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<4 by norm_num)).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  refine h.congr fun r => ?_
  rw [zoomWeight,Real.log_inv,Real.rpow_ofNat]
  ring

/-- The far end disappears for the actual spectral read, even if a
nonzero zero-energy atom is present. -/
theorem far_end_zero {ρ : Measure ℝ} (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ) :
    Tendsto (fun r => zoomWeight r * energyRead ρ r - continuumCharge ρ r)
      (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => 2*endRadius-r) (𝓝[>] 0) (𝓝 (2*endRadius)) := by
    have a : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using a.const_sub (2*endRadius)
  have b := (energyRead_continuous hn cut (mul_pos (by norm_num : (0:ℝ)<2) end_pos)).tendsto.comp t
  have e := weight_zero.mul (b.const_sub (2*energyRead ρ endRadius))
  rw [zero_mul] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds end_pos)]
    with r hr h
  rw [charge_read cut hr h.le]
  simp only [Function.comp_apply]
  ring

variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ}

theorem charge_limit (hN : Tendsto N atTop atTop) {ρ : Measure ℝ} (cut : HasEnergyCutoffs ρ)
    (conv : ∀ t : ℝ, 0 < t → ∀ n : ℕ → ℕ,
      Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 t) →
      Tendsto (fun i => stripTrace g slope (N i) (p i) (n i)) atTop (𝓝 (energyRead ρ t)))
    {r : ℝ} (hr : 0 < r) (fit : r ≤ endRadius) :
    Tendsto (fun i => fixedCutSquare g slope (N i) (p i) r) atTop (𝓝 (continuumCharge ρ r)) := by
  let j := fun i => oddAddress (N i) r
  let k := fun i => fixedCutIndex (N i)
  let u := fun i => j i + 2*(k i-j i)
  have s : Tendsto (fun i => wilsonTime (N i) (j i)) atTop (𝓝 r) := by
    simpa only [wilsonTime,j,oddAddress,div_eq_mul_inv,Function.comp_def] using
      (oddScale_tendsto hr.le).comp hN
  have t : Tendsto (fun i => wilsonTime (N i) (k i)) atTop (𝓝 endRadius) := by
    simpa only [wilsonTime,k,fixedCutIndex,oddAddress,div_eq_mul_inv,Function.comp_def] using
      (oddScale_tendsto end_pos.le).comp hN
  have z : Tendsto (fun i => wilsonTime (N i) (u i)) atTop (𝓝 (2*endRadius-r)) := by
    refine ((t.const_mul 2).sub s).congr fun i => ?_
    have le : j i ≤ k i := by
      unfold j k fixedCutIndex oddAddress
      have q : oddScale r (N i) ≤ oddScale endRadius (N i) := Nat.floor_le_floor (by gcongr)
      omega
    unfold u wilsonTime
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub le]
    push_cast
    ring
  rw [charge_read cut hr fit]
  exact (((conv r hr j s).sub ((conv endRadius end_pos k t).const_mul 2)).add
    (conv _ (by linarith : 0 < 2*endRadius-r) u z)).const_mul _

/-- The finite strip account survives along every shrinking sequence of
admissible cuts, with no upper restriction on the volumes. -/
theorem moving_end_zero (hg : g.IsSimple) (hs : 0 < slope) (hN : Tendsto N atTop atTop)
    (p : ℕ → ℕ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (fit : ∀ᶠ i in atTop, 1 ≤ oddScale (r i) (N i)) :
    Tendsto (fun i => peakValue g slope (N i) (p i) (r i) -
      fixedCutSquare g slope (N i) (p i) (r i)) atTop (𝓝 0) := by
  have cost := ((weight_zero.comp hr).const_mul 2).div_const (zoomWeight endRadius)
  rw [mul_zero,zero_div] at cost
  have b := hN.eventually (fixed_cut_account hg hs)
  have e : ∀ᶠ i in atTop, peakValue g slope (N i) (p i) (r i) -
      fixedCutSquare g slope (N i) (p i) (r i) ∈ Icc 0
        (2*zoomWeight (r i)/zoomWeight endRadius) := by
    filter_upwards [b,fit,hr.eventually self_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds end_pos)] with i hi f h0 h1
    obtain ⟨_,_,_,_,_,lo,up⟩ := hi (p i) (r i) h0 h1.le f
    exact ⟨lo,up⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cost
    (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.charge_limit
#print axioms Foundations.Substitutions.WilsonTick.far_end_zero
#print axioms Foundations.Substitutions.WilsonTick.moving_end_zero
