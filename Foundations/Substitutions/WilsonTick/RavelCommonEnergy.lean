import Foundations.Substitutions.WilsonTick.RavelEnergyCollar

/-! # Reading a resolved peak on the original physical spectral law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {ρ : Measure ℝ}
  {r R : ℕ → ℝ} {hs : 0 < slope}

def nativeEnergy (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) :=
  traceEnergyMeasure (spectralLaw g hs.le (traceNormalization g slope) N p)

theorem native_specs (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) :
    (nativeEnergy g hs N p) (Iio 0) = 0 ∧ HasEnergyCutoffs (nativeEnergy g hs N p) ∧
    ∀ t : ℝ, 0 < t → energyRead (nativeEnergy g hs N p) t =
      cooled (spectralLaw g hs.le (traceNormalization g slope) N p) t :=
  (finite_energy_read _).2

def readTime (N : ℕ) (r : ℝ) := wilsonTime N (oddAddress N r)

theorem readTime_pos (N : ℕ) (r : ℝ) : 0 < readTime N r := by
  unfold readTime wilsonTime oddAddress
  positivity

theorem relative_clock (hr : ∀ᶠ i in atTop, 0 < r i)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => readTime (N i) (r i*t) / r i) atTop (𝓝 t) := by
  simpa only [readTime,wilsonTime,resolution,mul_inv,div_eq_mul_inv,mul_assoc,
    mul_comm (r _ )⁻¹] using scaled_address_limit hr mesh ht

theorem PeakLimit.native (L : PeakLimit g slope hs N p r ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (shrinks : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => zoomWeight (r i) *
      energyRead (nativeEnergy g hs (N i) (p i)) (readTime (N i) (r i*t)))
      atTop (𝓝 (energyRead ρ t)) := by
  let u := fun i => readTime (N i) (r i*t)
  have z : Tendsto u atTop (𝓝 0) := by
    have a := (relative_clock (hr.mono fun _ h => h.1) mesh ht).mul shrinks
    rw [mul_zero] at a
    refine a.congr' ?_
    filter_upwards [hr] with i h using div_mul_cancel₀ _ h.1.ne'
  have main := L.scaled_read hN hr mesh shrinks ht
  have lower := main.div (z.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)
  rw [add_zero,div_one] at lower
  have st := shrinks.mul_const t
  rw [zero_mul] at st
  have both : ∀ᶠ i in atTop,
      let X := scaledTrace g slope (N i) (p i) (r i) (oddAddress (N i) (r i*t))
      let Y := zoomWeight (r i) * energyRead (nativeEnergy g hs (N i) (p i)) (u i)
      X/(1+u i) ≤ Y ∧ Y ≤ X := by
    filter_upwards [hr,hN.eventually_ge_atTop 1,st.eventually (gt_mem_nhds radius_pos),
      mesh.eventually_ge_atTop (2/t)] with i ri hn small high
    obtain ⟨lo,fit⟩ := scaled_address_fit (g := g) (slope := slope) (p := p i) ri.1 ht small.le high
    have e := spectralLaw_bounds hs.le (traceNormalization g slope) hn (by unfold oddAddress; omega) fit
    have up : 0 < u i := readTime_pos _ _
    have w := zoomWeight_pos ri.1 (ri.2.trans_lt radius_lt)
    dsimp only
    rw [(native_specs _ _ _ _).2.2 _ up]
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,mul_le_mul_of_nonneg_left e.1 w.le⟩
    unfold scaledTrace
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ w.le
    rw [mul_comm _ (1 + u i)]
    exact e.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (div_le_self up.le (by simp))) (cooled_nonneg _ _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower main
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.PeakLimit.native
