import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonOccupied

/-! # Recover visibility from the original price

No hypothesis on the location of the lattice maximizer is needed.
The zero law pays the entire logarithmic price because retainedMass
then vanishes and Lean's real logarithm has value zero at zero.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
noncomputable section

variable {ρ : Measure ℝ} {i : ℕ}

theorem zero_price (fit : radius i ≤ traceRadius) :
    excess 0 i = clockPrice i := by
  have sm := radius_anti (Nat.le_succ i)
  have p := zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)
  have q := zoomWeight_pos (radius_positive (i+1)) (sm.trans_lt (fit.trans_lt radius_lt))
  have z : retainedMass 0 i (i+1) = 0 := by
    simp [retainedMass,prob]
  rw [excess,z,Real.log_zero,clockMass,Real.log_div q.ne' p.ne',zero_sub,neg_sub,
    max_eq_right (sub_nonneg.mpr (Real.log_le_log q (zoomWeight_mono (radius_positive _) sm fit)))]
  rfl

theorem zero_price_total (fit : radius i ≤ traceRadius) (K : ℕ) :
    (∑ j ∈ Finset.range K, excess 0 (i+j)) = -signedTotal 0 i K := by
  rw [signedTotal,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zero_price ((radius_anti (Nat.le_add_right i j)).trans fit)]
  simp [signed,mean,energyRead]

theorem nonzero_of_excess (fit : radius i ≤ traceRadius)
    (pay : Summable (fun j => excess ρ (i+j))) : ρ ≠ 0 := by
  rintro rfl
  have z := zero_cannot_balance i
  obtain ⟨k,hk⟩ := (z.eventually_lt_atBot (-(∑' j, excess 0 (i+j)))).exists
  have h : ∑ j ∈ Finset.range k, excess 0 (i+j) ≤ ∑' j, excess 0 (i+j) :=
    pay.sum_le_tsum (Finset.range k) (fun _ _ => le_max_left _ _)
  rw [zero_price_total fit] at h
  linarith only [hk,h]

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X}
  {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

/-- The reserve is the complete discrepancy between the logarithmic
test and its one-sided first-moment test, up to taking positive parts. -/
theorem shortfall_compare (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (fit : radius i ≤ traceRadius) :
    excess ρ i ≤ shortfall ρ i ∧ shortfall ρ i ≤ excess ρ i + reserve ρ i := by
  have e := log_payment cut hn nz fit
  have nn := (reserve_bounds cut hn nz fit).1
  unfold signed at e
  unfold excess shortfall
  constructor
  · exact max_le_max le_rfl (by linarith only [e,nn])
  · apply max_le (add_nonneg (le_max_left _ _) nn)
    exact le_trans (by linarith only [e] :
      _ ≤ (Real.log (retainedMass ρ i (i+1)) - Real.log (clockMass i (i+1))) + reserve ρ i)
      (add_le_add (le_max_right _ _) le_rfl)

theorem excess_iff_shortfall (hg : g.IsSimple) (hs : 0 < slope)
    (S : Row g slope m o hm X) (fit : radius i ≤ traceRadius) :
    Summable (fun j => excess S.spectrum (i+j)) ↔
      Summable (fun j => shortfall S.spectrum (i+j)) := by
  have R := S.pair.spectral
  obtain ⟨cut,hn,_⟩ := R
  constructor
  · intro pay
    have nz := nonzero_of_excess fit pay
    have tail := (reserve_tail hs S.pair.axial S.pair.spectral nz fit).1
    exact Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun j =>
      (shortfall_compare cut hn nz ((radius_anti (Nat.le_add_right i j)).trans fit)).2)
      (pay.add tail)
  · intro pay
    obtain ⟨_,_,_,pos,_⟩ := positive_of_shortfall hg hs S.pair.axial S.pair.spectral fit pay
    have nz : S.spectrum ≠ 0 := by
      intro z
      simp [z,tilt,energyRead] at pos
    exact Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun j =>
      (shortfall_compare cut hn nz ((radius_anti (Nat.le_add_right i j)).trans fit)).1) pay

theorem waiting_iff_excess (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    Summable (fun k => tick (i+k)*count C.law i k) ↔
      Summable (fun k => excess S.spectrum (i+k)) := by
  constructor
  · intro pay
    apply ((exact_cost C hs fit).mp ?_).2
    refine ⟨∑' k, tick (i+k)*count C.law i k,?_⟩
    rintro _ ⟨K,rfl⟩
    exact pay.sum_le_tsum _ (fun k _ => mul_nonneg (tick_pos _).le
      (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1))
  · intro pay
    obtain ⟨D,bd⟩ := (exact_cost C hs fit).mpr ⟨nonzero_of_excess fit pay,pay⟩
    exact summable_of_sum_range_le (fun k => mul_nonneg (tick_pos _).le
      (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1)) (c := D)
      (fun k => bd (Set.mem_range_self k))

theorem hierarchy_of_excess (hg : g.IsSimple) (hs : 0 < slope)
    (S : Row g slope m o hm X) (fit : radius i ≤ traceRadius)
    (pay : Summable (fun j => excess S.spectrum (i+j)))
    (words : Bands.Wordwise.MobileFailure g slope m o → S.Wilson)
    (build : S.Wilson → (∃ x, S.Calibrated x) → ∃ x, S.Calibrated x ∧ S.Realized x) :
    ∃ T : YangMills.Hierarchy (CloverNative.Assembly.model g slope m hm), T.Properties o := by
  have cal := S.scale_of_excess hg hs (nonzero_of_excess fit pay) fit pay
  exact complete_row hg hs S ⟨words,fun _ _ => cal,fun _ _ => cal,build⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
