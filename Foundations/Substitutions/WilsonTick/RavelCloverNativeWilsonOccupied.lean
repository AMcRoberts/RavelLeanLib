import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVJoint
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSplit
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonEnergyCut

/-! # Unconditional nonvanishing and Flat-elimination under Occupied bands

Combining `UVSurvival.occupied_lower` and `physical_positive` with `WilsonConditioner`
proves that `Occupied g slope m o` unconditionally forces:
1. `∃ᶠ t in 𝓝[>] 0, floorValue / Real.log 2 ≤ zoomWeight t * S.timeRead t`,
2. `S.spectrum ≠ 0` and `anchored g slope m o`,
3. `¬ S.Flat`, discharging the `flat` branch of `Row.Completion` with no extra
   hypotheses. -/

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open Foundations.Substitutions.WilsonTick.CloverNative.UV
open UV.Recut UV.Recut.SpectralBalance

noncomputable section

theorem occupied_uv_frequently {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) (occ : Occupied g slope m o) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), floorValue / Real.log 2 ≤ zoomWeight t * S.timeRead t := by
  have hlow := occupied_lower hg hs S.pair.axial occ
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 3 * t ≤ traceRadius := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ traceRadius / 3 :=
      nhdsWithin_le_nhds (ge_mem_nhds (by unfold traceRadius; positivity))
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1, by linarith⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (hlow.and_eventually hsmall).mono ?_
  rintro t ⟨hlat, ht0, hfit⟩
  have hphys := (physical_positive hg hs S.pair.axial S.pair.spectral ht0 hfit).2
  have hw : 0 ≤ zoomWeight t := by unfold zoomWeight; positivity
  rw [div_le_iff₀ hlog]
  calc floorValue ≤ zoomWeight t * lattice g slope m o t := hlat
    _ ≤ zoomWeight t * (Real.log 2 * S.timeRead t) := mul_le_mul_of_nonneg_left hphys hw
    _ = (zoomWeight t * S.timeRead t) * Real.log 2 := by ring

theorem occupied_spectrum_ne_zero {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) (occ : Occupied g slope m o) :
    S.spectrum ≠ 0 := by
  intro hz
  obtain ⟨_, _, _, _, eq, _⟩ := S.pair.spectral
  have hfreq := occupied_uv_frequently S hg hs occ
  have hpos : 0 < floorValue / Real.log 2 :=
    div_pos floorValue_pos (Real.log_pos (by norm_num))
  have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), zoomWeight t * S.timeRead t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [eq t ht, hz]
    simp [energyRead]
  obtain ⟨t, ht_ge, ht_eq⟩ := (hfreq.and_eventually hzero).exists
  rw [ht_eq] at ht_ge
  linarith

theorem occupied_anchored {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) (occ : Occupied g slope m o) :
    anchored g slope m o :=
  (anchor_iff hg hs S.pair.axial S.pair.spectral).mpr
    (occupied_spectrum_ne_zero S hg hs occ)

theorem occupied_not_flat {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) (occ : Occupied g slope m o) :
    ¬ S.Flat := by
  intro hflat
  have hfreq := occupied_uv_frequently S hg hs occ
  have hpos : 0 < floorValue / Real.log 2 :=
    div_pos floorValue_pos (Real.log_pos (by norm_num))
  have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), zoomWeight t * S.timeRead t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hflat.1 t ht, mul_zero]
  obtain ⟨t, ht_ge, ht_eq⟩ := (hfreq.and_eventually hzero).exists
  rw [ht_eq] at ht_ge
  linarith

/-- Under `Occupied`, `S.Flat` is eliminated unconditionally; under `EmptyAnnuli`,
the peak escapes the compact physical annuli. -/
theorem row_occupied_or_escape {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) :
    (anchored g slope m o ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat) ∨ EmptyAnnuli g slope m o := by
  rcases bands_or_escape hg hs hm o with occ | empty
  · exact .inl ⟨occupied_anchored S hg hs occ, occupied_spectrum_ne_zero S hg hs occ,
      occupied_not_flat S hg hs occ⟩
  · exact .inr empty

/-- Every `BandAt` peak escapes to `0` (`r < ε` eventually in `nested`). -/
def UVPeakEscape (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in CloverSplit.nested,
    (∃ r, BandAt g slope m o a r) ∧ ∀ r, BandAt g slope m o a r → r < ε

/-- Any recurrent `BandAt` peak at a positive scale `r > 0` forces `S.timeRead`
to be strictly positive at `min (7*r/12) (traceRadius/3)` (hence `S.spectrum ≠ 0`,
`anchored`, and `¬ S.Flat`). -/
theorem recurrent_nonflat {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) {r : ℝ} (rp : 0 < r)
    (rec : Recurrent g slope m o r) :
    anchored g slope m o ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat := by
  let t := min (r / 2) (traceRadius / 3)
  have tp : 0 < t := lt_min (half_pos rp) (by unfold traceRadius; positivity)
  have tfit : t ≤ traceRadius :=
    (min_le_right _ _).trans (by linarith [radius_pos])
  have tr_lt : t < r := (min_le_left _ _).trans_lt (half_lt_self rp)
  have hw_pos : 0 < zoomWeight traceRadius := zoomWeight_pos radius_pos radius_lt
  have hlat : 1 / (2 * zoomWeight traceRadius) ≤ S.timeRead t := by
    have hlim := UV.fixed S.pair.axial tp (tfit.trans_lt radius_lt)
    have hfreq : ∃ᶠ a in CloverSplit.nested,
        1 / (2 * zoomWeight traceRadius) <
          UV.sample g slope m o a t := by
      have hnear : ∀ᶠ s in 𝓝 r, t < s := lt_mem_nhds tr_lt
      have hord : ∀ᶠ N : ℕ in atTop, 2 ≤ t * ((N : ℝ) + 2) := by
        have hfar : Tendsto (fun N : ℕ => t * ((N : ℝ) + 2)) atTop atTop :=
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop tp
        exact hfar.eventually_ge_atTop 2
      have hnest := ((hm.tendsto_atTop.comp CloverSplit.nested_mesh).eventually
        (hord.and (lattice_order (g := g) hs)))
      refine ((rec {s | t < s} hnear).and_eventually hnest).mono ?_
      rintro a ⟨⟨s, hs_gt, hs_band⟩, hN2, hmono⟩
      obtain ⟨hs_pos, hs_fit, _, hs_peak, _⟩ := hs_band
      have hzw_le : zoomWeight s ≤ zoomWeight traceRadius :=
        zoomWeight_mono hs_pos hs_fit le_rfl
      have hzw_pos : 0 < zoomWeight s := zoomWeight_pos hs_pos (hs_fit.trans_lt radius_lt)
      have hs_up : s ≤ upperRadius := by
        unfold upperRadius
        linarith [hs_fit, radius_pos]
      have hmono_at := (hmono (o a.1) t hN2 t s le_rfl hs_gt.le hs_up).2
      have hs_val : 1 / (2 * zoomWeight traceRadius) < atTime g slope (m a.2) (o a.1) s := by
        rw [div_lt_iff₀ (by positivity)]
        calc (1 : ℝ) < 2 * (zoomWeight s * atTime g slope (m a.2) (o a.1) s) := by linarith
          _ ≤ 2 * (zoomWeight traceRadius * atTime g slope (m a.2) (o a.1) s) := by
            have h_at_pos : 0 ≤ atTime g slope (m a.2) (o a.1) s :=
              (hmono (o a.1) t hN2 t s le_rfl hs_gt.le hs_up).1
            nlinarith
          _ = atTime g slope (m a.2) (o a.1) s * (2 * zoomWeight traceRadius) := by ring
      exact hs_val.trans_le hmono_at
    by_contra! hlt
    obtain ⟨a, ha1, ha2⟩ := (hfreq.and_eventually (hlim.eventually (gt_mem_nhds hlt))).exists
    linarith
  have hpos : 0 < S.timeRead t :=
    lt_of_lt_of_le (by positivity) hlat
  have hnz : S.spectrum ≠ 0 := by
    intro hz
    obtain ⟨_, _, _, _, eq, _⟩ := S.pair.spectral
    rw [eq t tp, hz] at hpos
    simp [energyRead] at hpos
  have hanc : anchored g slope m o :=
    (anchor_iff hg hs S.pair.axial S.pair.spectral).mpr hnz
  have hnflat : ¬ S.Flat := fun hf => by
    rw [hf.1 t tp] at hpos
    exact lt_irrefl _ hpos
  exact ⟨hanc, hnz, hnflat⟩

/-- Either `S.Flat` is eliminated unconditionally (`anchored ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat`),
or every `BandAt` peak escapes to `0` (`UVPeakEscape`). -/
theorem occupied_or_uv_escape {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) :
    (anchored g slope m o ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat) ∨ UVPeakEscape g slope m o := by
  by_cases h : UVPeakEscape g slope m o
  · exact .inr h
  left
  unfold UVPeakEscape at h
  obtain ⟨ε, hnot⟩ := not_forall.mp h
  obtain ⟨ep, hfreq⟩ := Classical.not_imp.mp hnot
  have hband := ((hm.tendsto_atTop.comp CloverSplit.nested_mesh).eventually
    (positive_band hg hs)).mono fun a ha => ha (o a.1)
  have hcompact : ∃ᶠ a in CloverSplit.nested,
      ∃ r ∈ Icc ε traceRadius, BandAt g slope m o a r := by
    by_contra hno
    apply hfreq
    filter_upwards [hband, not_frequently.mp hno] with a hex hnone
    refine ⟨hex, fun r hr => ?_⟩
    by_contra! hge
    exact hnone ⟨r, ⟨hge, hr.2.1⟩, hr⟩
  obtain ⟨r, ⟨hrlo, _⟩, hrec⟩ := recurrent_of_compact isCompact_Icc hcompact
  exact recurrent_nonflat S hg hs (ep.trans_le hrlo) hrec

/-- When `UVPeakEscape` does not hold, `S.Flat` is already eliminated, so
`Summable (excess S.spectrum (i + ·))` alone yields `Calibrated` and reduces
full `Hierarchy` existence to `words` and `build`. -/
theorem hierarchy_of_no_escape_of_excess {g : GaugeGroup} {slope : ℝ} {i : ℕ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope)
    (noesc : ¬ UVPeakEscape g slope m o)
    (fit : radius i ≤ traceRadius)
    (pay : Summable (fun j => excess S.spectrum (i + j)))
    (words : Bands.Wordwise.MobileFailure g slope m o → S.Wilson)
    (build : S.Wilson → (∃ x, S.Calibrated x) → ∃ x, S.Calibrated x ∧ S.Realized x) :
    ∃ T : YangMills.Hierarchy (CloverNative.Assembly.model g slope m hm),
      T.Properties o := by
  have hne : S.spectrum ≠ 0 :=
    ((occupied_or_uv_escape S hg hs).resolve_right noesc).2.1
  have hcal : ∃ x, S.Calibrated x := S.scale_of_excess hg hs hne fit pay
  exact CloverNative.Assembly.complete_row hg hs S
    { words := words
      flat := fun _ _ => hcal
      drift := fun _ _ => hcal
      build := build }

/-- When `UVPeakEscape` does not hold, `S.Flat` is eliminated unconditionally,
so `Row.Completion` reduces to `words`, `drift`, and `build`. -/
theorem hierarchy_of_no_escape {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope)
    (noesc : ¬ UVPeakEscape g slope m o)
    (words : Bands.Wordwise.MobileFailure g slope m o → S.Wilson)
    (drift : S.Wilson → CloverNative.Assembly.Row.Decline (g := g) (slope := slope)
      (m := m) (o := o) → ∃ x, S.Calibrated x)
    (build : S.Wilson → (∃ x, S.Calibrated x) → ∃ x, S.Calibrated x ∧ S.Realized x) :
    ∃ T : YangMills.Hierarchy (CloverNative.Assembly.model g slope m hm),
      T.Properties o := by
  have hnflat : ¬ S.Flat :=
    ((occupied_or_uv_escape S hg hs).resolve_right noesc).2.2
  exact CloverNative.Assembly.complete_row hg hs S
    { words := words
      flat := fun _ hflat => (hnflat hflat).elim
      drift := drift
      build := build }

/-- If the spectral peak is attained at some positive scale `s ∈ (0, traceRadius]`
(Branch 1 of `UVEscape.sources`), then `S.spectrum ≠ 0`, `anchored`, and `¬ S.Flat`. -/
theorem nonflat_of_peak_attained {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope)
    (hpeak : ∃ s ∈ Ioc (0 : ℝ) traceRadius, zoomWeight s * energyRead S.spectrum s = 1) :
    anchored g slope m o ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat := by
  obtain ⟨s, hs_mem, hs_eq⟩ := hpeak
  have sp : 0 < s := hs_mem.1
  have hnz : S.spectrum ≠ 0 := by
    intro hz
    rw [hz] at hs_eq
    simp [energyRead] at hs_eq
  have hanc : anchored g slope m o :=
    (anchor_iff hg hs S.pair.axial S.pair.spectral).mpr hnz
  have hnflat : ¬ S.Flat := by
    intro hf
    obtain ⟨_, _, _, _, eq, _⟩ := S.pair.spectral
    rw [← eq s sp, hf.1 s sp, mul_zero] at hs_eq
    norm_num at hs_eq
  exact ⟨hanc, hnz, hnflat⟩

/-- Combining `UVJoint.spectral_sources` with `nonflat_of_peak_attained`:
either `S.Flat` is eliminated unconditionally (`anchored ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat`),
or `escaping` holds and we are in the `¬ Vanishes` lattice-scale branch or
`Vanishes ∧ TwoScales`. -/
theorem spectral_sources_or_nonflat {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) :
    (anchored g slope m o ∧ S.spectrum ≠ 0 ∧ ¬ S.Flat) ∨
    (∃ b > (0 : ℝ), ∀ J : ℕ, 0 < J → ∃ c > (0 : ℝ), ∃ᶠ a in CloverSplit.nested,
      b ≤ relative g slope (m a.2) (o a.1) ∧
      ∀ r : ℝ, 2 ≤ r * ((m a.2 : ℝ) + 2) → r * ((m a.2 : ℝ) + 2) ≤ J →
        c ≤ signal g slope (m a.2) (o a.1) r) ∨
    (Vanishes g slope m o ∧ TwoScales g slope m o S.timeRead) := by
  rcases spectral_sources hg hs S.pair.axial S.pair.spectral with hpeak | hnonvan | hvan
  · exact .inl (nonflat_of_peak_attained S hg hs hpeak)
  · exact .inr (.inl hnonvan)
  · exact .inr (.inr hvan)

theorem uvRead_zero_of_flat {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hflat : S.Flat) : UVRead S.timeRead 0 := by
  unfold UVRead
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), zoomWeight t * S.timeRead t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hflat.1 t ht, mul_zero]
  exact tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)

/-- Under `S.Flat`, Branch 1 of `spectral_sources` is impossible, so either
`¬ Vanishes` holds at lattice scale or `raw_obstruction` (`Repeated` factor
distortion) is forced. -/
theorem flat_forces_lattice_or_repeated {g : GaugeGroup} {slope : ℝ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} (S : CloverNative.Assembly.Row g slope m o hm X)
    (hg : g.IsSimple) (hs : 0 < slope) (hflat : S.Flat) :
    (∃ b > (0 : ℝ), ∀ J : ℕ, 0 < J → ∃ c > (0 : ℝ), ∃ᶠ a in CloverSplit.nested,
      b ≤ relative g slope (m a.2) (o a.1) ∧
      ∀ r : ℝ, 2 ≤ r * ((m a.2 : ℝ) + 2) → r * ((m a.2 : ℝ) + 2) ≤ J →
        c ≤ signal g slope (m a.2) (o a.1) r) ∨
    (Vanishes g slope m o ∧
      ∃ u v a b : ℕ → ℕ, ∃ r : ℕ → ℝ,
        Run g slope (m ∘ u) (o ∘ v) r ∧ Aligned g slope (m ∘ u) (o ∘ v) r S.timeRead ∧
        (∀ i, m (u i) < m (a i) ∧ o (v i) < o (b i)) ∧
        Finer g slope S.timeRead r (m ∘ a) (o ∘ b) ∧
        (Repeated g slope (m ∘ u) (o ∘ v) (m ∘ a) (o ∘ v) r ∨
         Repeated g slope (m ∘ a) (o ∘ v) (m ∘ a) (o ∘ b) r)) := by
  rcases sources hg hs S.pair.axial S.pair.spectral with hpeak | hnonvan | ⟨hvan, hinter⟩
  · exact ((nonflat_of_peak_attained S hg hs hpeak).2.2 hflat).elim
  · exact .inl hnonvan
  · exact .inr ⟨hvan, raw_obstruction hg hs S.pair.axial S.pair.spectral hinter
      (uvRead_zero_of_flat S hflat)⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
