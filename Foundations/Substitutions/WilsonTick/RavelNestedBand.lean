import Foundations.Substitutions.WilsonTick.RavelNestedRead

/-! # A fixed positive-energy interval in the iterated limit -/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills CompactlySupported
noncomputable section

instance nested_neBot : NeBot nested := by
  rw [neBot_iff,Ne,← empty_mem_iff_bot]
  intro h
  obtain ⟨i,hi⟩ := (eventually_curry_iff.mp (show ∀ᶠ x in nested, x ∈ (∅ : Set (ℕ × ℕ)) from h)).exists
  exact hi.exists.choose_spec

private theorem cutoff {a b : ℝ} (ha : 0 < a) (_hb : a ≤ b) :
    ∃ f : C_c(ℝ,ℝ), ∀ μ : Measure ℝ, IsFiniteMeasureOnCompacts μ →
      μ.real (Icc a b) ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ μ.real (Icc (a/2) (b+1)) := by
  have sub : Icc a b ⊆ Ioo (a/2) (b+1) :=
    Icc_subset_Ioo (half_lt_self ha) (lt_add_one b)
  obtain ⟨g,one,compact,supp,range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc isOpen_Ioo sub
  let f : C_c(ℝ,ℝ) := ⟨g,compact⟩
  refine ⟨f,fun μ hμ => ?_⟩
  have hi : Integrable f μ := g.continuous.integrable_of_hasCompactSupport compact
  constructor
  · have lo (x : ℝ) (hx : x ∈ Icc a b) : 1 ≤ f x := (one hx).ge
    have h := (setIntegral_ge_of_const_le measurableSet_Icc isCompact_Icc.measure_lt_top.ne
      lo hi.integrableOn).trans (setIntegral_le_integral hi (Eventually.of_forall fun x => (range x).1))
    simpa only [smul_eq_mul,mul_one] using h
  · let S := Icc (a/2) (b+1)
    have hs : MeasurableSet S := measurableSet_Icc
    have i : Integrable (S.indicator fun _ => (1:ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have upper (x) : f x ≤ S.indicator (fun _ => (1:ℝ)) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; exact (range x).2
      rw [indicator_of_notMem hx]
      exact le_of_eq (by
        by_contra ne
        exact hx (Ioo_subset_Icc_self (supp (subset_tsupport g ne))))
    have h := integral_mono hi i upper
    rwa [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h

private theorem positive_interval {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    (h : 0 < μ (Ioi 0)) : ∃ a > (0:ℝ), ∃ b ≥ a, 0 < μ.real (Icc a b) := by
  obtain ⟨K,sub,hK,pos⟩ := isOpen_Ioi.exists_lt_isCompact h
  have ne : K.Nonempty := nonempty_of_measure_ne_zero pos.ne'
  obtain ⟨a,ha,lo⟩ := hK.exists_isMinOn ne continuousOn_id
  obtain ⟨b,hb,hi⟩ := hK.exists_isMaxOn ne continuousOn_id
  have s : K ⊆ Icc a b := fun x hx => ⟨lo hx,hi hx⟩
  exact ⟨a,sub ha,b,lo hb,ENNReal.toReal_pos (pos.trans_le (measure_mono s)).ne'
    isCompact_Icc.measure_lt_top.ne⟩

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ} {ρ τ : Measure ℝ}

def FixedBand (g : GaugeGroup) (hs : 0 < slope) (m o : ℕ → ℕ) : Prop :=
  ∃ a > (0:ℝ), ∃ b > a, ∃ c > 0, ∀ᶠ i in atTop, ∀ᶠ j in atTop,
    c ≤ (nativeEnergy g hs (m j) (o i)).real (Icc a b)

theorem fixed_band_iff (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ) :
    FixedBand g hs m o ↔ 0 < (ρ+τ) (Ioi 0) := by
  have h := nested_vague hg hs L hr ht
  obtain ⟨_,_,cρ,_⟩ := hr
  obtain ⟨_,_,cτ,_⟩ := ht
  have fin : IsFiniteMeasureOnCompacts (ρ+τ) := by
    constructor
    intro K hk
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hk.measure_lt_top,hk.measure_lt_top⟩
  have lf (x : ℕ × ℕ) : IsFiniteMeasureOnCompacts (nativeEnergy g hs (m x.2) (o x.1)) :=
    (finite_energy_read _).1
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,ev⟩
    obtain ⟨f,hf⟩ := cutoff ha hb.le
    have bound : ∀ᶠ x in nested, c ≤ (nativeEnergy g hs (m x.2) (o x.1)).real (Icc a b) :=
      eventually_curry_iff.mpr ev
    have pos := hc.trans_le ((ge_of_tendsto (h f)
      (bound.mono fun x hx => hx.trans (hf _ (lf x)).1)).trans (hf _ fin).2)
    have sub : Icc (a/2) (b+1) ⊆ Ioi (0:ℝ) := fun x hx => (half_pos ha).trans_le hx.1
    exact (ENNReal.ofReal_pos.mpr pos).trans_le
      (ENNReal.ofReal_toReal_le.trans (measure_mono sub))
  · intro pos
    obtain ⟨a,ha,b,hb,p⟩ := positive_interval pos
    obtain ⟨f,hf⟩ := cutoff ha hb
    have hp := p.trans_le (hf _ fin).1
    refine ⟨a/2,half_pos ha,b+1,by linarith,_,half_pos hp,?_⟩
    change ∀ᶠ x in nested, (∫ E, f E ∂(ρ+τ))/2 ≤
      (nativeEnergy g hs (m x.2) (o x.1)).real (Icc (a/2) (b+1))
    filter_upwards [(h f).eventually (lt_mem_nhds (half_lt_self hp))] with x hx
    exact hx.le.trans (hf _ (lf x)).2

end
end Foundations.Substitutions.WilsonTick.CloverSplit
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.fixed_band_iff
