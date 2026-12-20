import Foundations.Substitutions.WilsonTick.RavelMovingResidual

/-! # Separation of the native Wilson signal from moving ordered reads -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem moving_residual_exact (S : ContactSplit (gaugeCore g)) (L : ℕ+) (s : ℝ)
    (t : ℕ → ℕ) (m M : ℕ) :
    residualPair haar S L s t m M =
      dyadicZ g s M^2 * sliceF (fineLaw haar L s M) (t M) -
      carrierPair haar S L s (t M) m M :=
  residual_exact haar S L s t m M

theorem moving_residual_lower (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ L : ℕ+, (∀ j, 1 < (dyadicLen L j).val) →
      ∀ S : ContactSplit (gaugeCore g), ∀ δ : ℝ, 0 < δ →
      ∀ᶠ M : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (1-δ)*M →
        c ≤ residualPair haar S L s (fun _ => 4) m M := by
  obtain ⟨c,hc,a⟩ := dyadic_lower haar hg hs
  refine ⟨c/2,half_pos hc,fun L len S δ hd => ?_⟩
  filter_upwards [a,fractional_loss haar S hg hs len hd (half_pos hc)] with M b h m le
  rw [moving_residual_exact]
  have e := (abs_lt.mp (h 4 m le)).2
  linarith [b L]

theorem moving_residual_limit_iff (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) (S : ContactSplit (gaugeCore g))
    (t m : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ M in atTop, (m M:ℝ) ≤ (1-δ)*M) (a : ℝ) :
    Tendsto (fun M => residualPair haar S L s t (m M) M) atTop (𝓝 a) ↔
    Tendsto (fun M => dyadicZ g s M^2 * sliceF (fineLaw haar L s M) (t M)) atTop (𝓝 a) := by
  have loss : Tendsto (fun M => carrierPair haar S L s (t M) (m M) M) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [sep,fractional_loss haar S hg hs len hd he] with M h b
    rw [Real.dist_eq,sub_zero]
    exact b _ _ h
  simp_rw [moving_residual_exact]
  constructor
  · intro h
    simpa using h.add loss
  · intro h
    simpa using h.sub loss

theorem native_recovery_speed (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) (S : ContactSplit (gaugeCore g))
    (m : ℕ → ℕ) (le : ∀ᶠ M in atTop, m M ≤ M)
    (matchRead : Tendsto (fun M => residualPair haar S L s (fun _ => 4) (m M) M)
      atTop (𝓝 0)) :
    Tendsto (fun M => (m M : ℝ)/M) atTop (𝓝 1) := by
  obtain ⟨c,hc,a⟩ := dyadic_lower haar hg hs
  apply carrier_speed haar S hg hs len (t := fun _ => 4) (half_pos hc)
  filter_upwards [le,a,matchRead.eventually (gt_mem_nhds (half_pos hc))] with M l b h
  refine ⟨l,le_trans ?_ (le_abs_self _)⟩
  rw [moving_residual_exact] at h
  linarith [b L]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.moving_residual_lower
#print axioms Foundations.Substitutions.WilsonTick.moving_residual_limit_iff
#print axioms Foundations.Substitutions.WilsonTick.native_recovery_speed
