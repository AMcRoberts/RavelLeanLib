import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordMotion

/-! # One spectral representative over a compact physical time set -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open scoped InnerProductSpace

theorem state_continuous (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) :
    Continuous (fun t : Times => traceState cut t.property) := by
  let v := fun t : Times => traceState cut t.property
  have c : Continuous (fun z : Times × Times => ⟪v z.1,v z.2⟫_ℂ) := by
    have e (z : Times × Times) :
        ⟪v z.1,v z.2⟫_ℂ = (energyRead ρ (z.1.val + z.2.val) : ℂ) :=
      traceState_gram cut z.1.property z.2.property
    simp_rw [e]
    apply continuous_iff_continuousAt.mpr
    intro z
    have f : ContinuousAt (fun y : Times × Times => y.1.val+y.2.val) z := by fun_prop
    have g := energyRead_continuous hn cut (show 0 < z.1.val + z.2.val from
      add_pos z.1.property z.2.property)
    exact (Complex.continuous_ofReal.tendsto _).comp (g.tendsto.comp f.tendsto)
  change Continuous v
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : Continuous (fun s => ‖v s - v t‖^2) := by
    have a : Continuous fun s => ⟪v s,v s⟫_ℂ :=
      c.comp (continuous_id.prodMk continuous_id)
    have b : Continuous fun s => ⟪v s,v t⟫_ℂ :=
      c.comp (continuous_id.prodMk continuous_const)
    have e (s) : ‖v s - v t‖^2 = (⟪v s,v s⟫_ℂ).re -
        2 * (⟪v s,v t⟫_ℂ).re + ‖v t‖^2 := by
      rw [norm_sub_sq (𝕜 := ℂ),@norm_sq_eq_re_inner ℂ (TraceSpace ρ) _ _ _ (v s)]
      rfl
    simp_rw [e]
    exact ((Complex.continuous_re.comp a).sub
      ((Complex.continuous_re.comp b).const_mul _)).add continuous_const
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq] using (h.tendsto t).sqrt


theorem Spectator.compact (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    {S : Set Times} (hS : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in nested, ∀ w : Spectator g slope (m j.2) (o j.1),
      ∃ u : TraceSpace ρ, ‖u‖ ≤ Real.sqrt w.sizeSq ∧
        ∀ t ∈ S, |w.response t - ⟪u,traceState cut t.property⟫_ℝ| ≤ ε * Real.sqrt w.sizeSq := by
  classical
  have ep : 0 < ε/3 := by positivity
  have hn : ρ (Iio 0) = 0 := R.choose_spec.choose
  have cont := state_continuous cut hn
  let v := fun t : Times => traceState cut t.property
  choose U op mem step using fun r : Times => local_motion hg hs L R r ep
  let V := fun r => U r ∩ v ⁻¹' Metric.ball (v r) (ε/3)
  obtain ⟨T,cov⟩ := hS.elim_finite_subcover V
    (fun r => (op r).inter (Metric.isOpen_ball.preimage cont))
    (fun r _ => mem_iUnion.mpr ⟨r,mem r,Metric.mem_ball_self ep⟩)
  filter_upwards [simultaneous hg hs L R cut T ep,
    (eventually_all_finset T).mpr (fun t _ => step t)] with j h a w
  obtain ⟨u,un,read⟩ := h w
  refine ⟨u,un,fun t ht => ?_⟩
  obtain ⟨r,hr,small,near⟩ := mem_iUnion₂.mp (cov ht)
  have d : ‖v r - v t‖ ≤ ε/3 := by
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp near).le
  have e : |⟪u,v r⟫_ℝ - ⟪u,v t⟫_ℝ| ≤ ε/3 * Real.sqrt w.sizeSq := by
    rw [← inner_sub_right,mul_comm]
    exact (abs_real_inner_le_norm u _).trans
      (mul_le_mul un d (norm_nonneg _) (Real.sqrt_nonneg _))
  have b := a r hr w t small
  have c := read r hr
  change |w.response r - ⟪u,v r⟫_ℝ| ≤ _ at c
  change |w.response t - ⟪u,v t⟫_ℝ| ≤ _
  rw [abs_le] at b c e ⊢
  constructor <;> linarith

/-- A single mesh works before the volume order is specified. Every spectator
word uses the same spectral measure as the original two-point limit. -/
theorem spectral_word_existence (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧
          ∃ cut : HasEnergyCutoffs ρ, ∀ S : Set Times, IsCompact S → ∀ ε > 0,
          ∀ᶠ j in nested, ∀ w : Spectator g slope (m j.2) (p (q j.1)),
          ∃ u : TraceSpace ρ, ‖u‖ ≤ Real.sqrt w.sizeSq ∧
            ∀ t ∈ S, |w.response t - ⟪u,traceState cut t.property⟫_ℝ| ≤ ε * Real.sqrt w.sizeSq := by
  obtain ⟨m,hm,F,reg,mesh,v⟩ := two_point_exists hg hs
  refine ⟨m,hm,F,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,T⟩ := v p hp
  exact ⟨q,hq,K,G,ρ,T,T.spectral.choose,fun _ hS _ he =>
    Spectator.compact hg hs T.axial T.spectral T.spectral.choose hS he⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.spectral_word_existence
