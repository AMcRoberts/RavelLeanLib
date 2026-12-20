import Foundations.Substitutions.WilsonTick.FieldContinuumPisotMassGap

/-!
# The mass gap is exactly Euclidean exponential decay

For a Wightman theory satisfying OAI's axioms `W0`, `W1`, `W2`:

* `oai_laplace_decay_of_mass_gap`: a mass gap `Δ` gives
  `‖oaiSpectralLaplace v (I t) - |⟪Ω, v⟫|²‖ ≤ ‖v - ⟪Ω, v⟫ Ω‖² e^{-Δ t}` for every state `v`;
* `oai_mass_gap_iff_laplace_decay`: together with
  `oai_wightman_mass_gap_pos_of_laplace_decay`, `OAIWightmanMassGapPos` is *equivalent* to
  exponential decay of the connected Euclidean two-point function of field vectors.

So the decay hypothesis of the Laplace-type reductions in `FieldContinuumPisotMassGap` is
not a weakening of the target: it is the mass gap itself, restated.
-/

noncomputable section

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology

section Spectral

variable {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
  (theory : YangMills.WightmanTheory H Labels)

private lemma proj_comp_apply {A B : Set YangMills.Spacetime} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (x : H.carrier) :
    theory.energyMomentum.projection A (theory.energyMomentum.projection B x) =
      theory.energyMomentum.projection (A ∩ B) x :=
  congrFun (congrArg DFunLike.coe (theory.energyMomentum.intersection hA hB)) x

private lemma proj_inner_swap {A : Set YangMills.Spacetime} (hA : MeasurableSet A)
    (x y : H.carrier) :
    inner ℂ (theory.energyMomentum.projection A x) y =
      inner ℂ x (theory.energyMomentum.projection A y) := by
  have hid := ContinuousLinearMap.adjoint_inner_right (theory.energyMomentum.projection A) x y
  rw [theory.energyMomentum.selfAdjoint hA] at hid
  exact hid.symm

private lemma diag_real_eq_inner {A : Set YangMills.Spacetime} (hA : MeasurableSet A)
    (x : H.carrier) :
    (((theory.energyMomentum.diagonal x).real A : ℝ) : ℂ) =
      inner ℂ x (theory.energyMomentum.projection A x) :=
  theory.energyMomentum.diagonalIdentity hA x

private lemma diag_real_univ (x : H.carrier) :
    (theory.energyMomentum.diagonal x).real Set.univ = ‖x‖ ^ 2 := by
  have h := diag_real_eq_inner theory MeasurableSet.univ x
  rw [theory.energyMomentum.univ, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact (RCLike.ofReal_inj (K := ℂ)).mp h

private lemma proj_eq_zero_of_diag {A : Set YangMills.Spacetime} (hA : MeasurableSet A)
    (x : H.carrier) (h : theory.energyMomentum.diagonal x A = 0) :
    theory.energyMomentum.projection A x = 0 := by
  have hn := projection_norm_sq_eq_diagonal theory hA x
  rw [measureReal_def, h, ENNReal.toReal_zero] at hn
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn)

private lemma diag_eq_zero_of_proj {A : Set YangMills.Spacetime} (hA : MeasurableSet A)
    (x : H.carrier) (h : theory.energyMomentum.projection A x = 0) :
    theory.energyMomentum.diagonal x A = 0 := by
  have hn := projection_norm_sq_eq_diagonal theory hA x
  rw [h, norm_zero, zero_pow two_ne_zero, measureReal_def] at hn
  exact ((ENNReal.toReal_eq_zero_iff _).mp hn.symm).resolve_right (measure_ne_top _ _)

/-- The vacuum lies in the range of the spectral projection of `{0}`. -/
private lemma proj_zero_vacuum (hW0 : theory.W0) (hW2 : theory.W2) :
    theory.energyMomentum.projection {0} theory.fields.vacuum.1 = theory.fields.vacuum.1 := by
  let Ω := theory.fields.vacuum.1
  let P := theory.energyMomentum.projection
  have hm : MeasurableSet ({0} : Set YangMills.Spacetime) := measurableSet_singleton 0
  have hdiag : (theory.energyMomentum.diagonal Ω).real {0} = ‖Ω‖ ^ 2 := by
    rw [oai_diagonal_vacuum theory hW0 hW2, measureReal_def, Measure.smul_apply,
      Measure.dirac_apply' _ hm]
    simp [Ω]
  have hnorm : ‖P {0} Ω‖ ^ 2 = ‖Ω‖ ^ 2 := by
    rw [projection_norm_sq_eq_diagonal theory hm Ω, hdiag]
  have hinner : inner ℂ Ω (P {0} Ω) = ((‖Ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← diag_real_eq_inner theory hm Ω, hdiag]
  have hsub : ‖Ω - P {0} Ω‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm, hinner, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsub))).symm

/-- A vector in the range of the spectral projection of `{0}` is translation invariant, hence
a multiple of the vacuum, hence zero if it is orthogonal to the vacuum. -/
private lemma proj_zero_eq_zero (hW0 : theory.W0) (hW2 : theory.W2) (u : H.carrier)
    (hu : inner ℂ theory.fields.vacuum.1 u = 0) :
    theory.energyMomentum.projection {0} u = 0 := by
  let Ω := theory.fields.vacuum.1
  let P := theory.energyMomentum.projection
  have hm : MeasurableSet ({0} : Set YangMills.Spacetime) := measurableSet_singleton 0
  set w := P {0} u with hw
  -- the spectral measure of `w` is a point mass at `0`
  have hμ : theory.energyMomentum.diagonal w =
      ENNReal.ofReal (‖w‖ ^ 2) • Measure.dirac (0 : YangMills.Spacetime) := by
    ext A hA
    have hfin : IsFiniteMeasure
        (ENNReal.ofReal (‖w‖ ^ 2) • Measure.dirac (0 : YangMills.Spacetime)) := ⟨by simp⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change (theory.energyMomentum.diagonal w).real A = _
    rw [← projection_norm_sq_eq_diagonal theory hA w, hw, proj_comp_apply theory hA hm,
      Measure.smul_apply, Measure.dirac_apply' _ hA]
    by_cases h0 : (0 : YangMills.Spacetime) ∈ A
    · have : A ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0)
      rw [this, Set.indicator_of_mem h0]
      simp [P]
    · have : A ∩ {0} = ∅ := Set.inter_singleton_eq_empty.mpr h0
      rw [this, theory.energyMomentum.empty, Set.indicator_of_notMem h0]
      simp
  -- hence `⟪w, U y w⟫ = ‖w‖²`, so `w` is translation invariant
  have hinv : ∀ y, theory.translations.operator y w = w := by
    intro y
    have hc : inner ℂ w (theory.translations.operator y w) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hW0.spectralRepresentation w y, hμ, charFun_apply, integral_smul_measure,
        integral_dirac]
      simp
    have hre : (inner ℂ (theory.translations.operator y w) w).re = ‖w‖ ^ 2 := by
      rw [← inner_conj_symm, Complex.conj_re, hc, Complex.ofReal_re]
    have hsub : ‖theory.translations.operator y w - w‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), theory.translations.unitary y w, RCLike.re_to_complex, hre]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsub))
  obtain ⟨c, hcw⟩ := hW0.uniqueVacuum w hinv
  -- `⟪Ω, w⟫ = ⟪P{0} Ω, u⟫ = ⟪Ω, u⟫ = 0`
  have hΩw : inner ℂ Ω w = 0 := by
    rw [hw, ← proj_inner_swap theory hm, proj_zero_vacuum theory hW0 hW2]
    exact hu
  have hww : inner ℂ w w = 0 := by
    rw [← hcw, inner_smul_left, hcw, hΩw, mul_zero]
  exact inner_self_eq_zero.mp hww

/-- Vacuum removal at momentum zero uses only uniqueness and the
translation representation, before any mass-gap estimate. -/
lemma oai_orthogonal_zero_atom (hW0 : theory.W0) (hW2 : theory.W2) (u : H.carrier)
    (hu : inner ℂ theory.fields.vacuum.1 u = 0) : theory.energyMomentum.diagonal u {0} = 0 :=
  diag_eq_zero_of_proj theory (measurableSet_singleton 0) u
    (proj_zero_eq_zero theory hW0 hW2 u hu)

end Spectral

/-- A positive mass gap gives exponential decay of the connected Euclidean two-point function
`oaiSpectralLaplace v (I t) - |⟪Ω, v⟫|²` at rate `Δ`, for every state `v`. -/
theorem oai_laplace_decay_of_mass_gap
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    (hgap : OAIWightmanMassGapPos theory) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : H.carrier, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖oaiSpectralLaplace theory v (Complex.I * (t : ℂ)) -
        (‖inner ℂ theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C * Real.exp (-m * t) := by
  obtain ⟨Δ, hΔ, hP⟩ := hgap
  refine ⟨Δ, hΔ, fun v => ?_⟩
  let Ω := theory.fields.vacuum.1
  let u := v - inner ℂ Ω v • Ω
  let μ := theory.energyMomentum.diagonal u
  refine ⟨‖u‖ ^ 2, fun t ht => ?_⟩
  have hΩ1 : inner ℂ Ω Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hW1.domain.normalizedVacuum]; simp
  have hu : inner ℂ Ω u = 0 := by
    simp only [u, inner_sub_right, inner_smul_right, hΩ1, mul_one, sub_self]
  -- the connected function is the Laplace transform of the spectral measure of `u`
  have hconn : oaiSpectralLaplace theory v (Complex.I * (t : ℂ)) -
      (‖inner ℂ Ω v‖ ^ 2 : ℂ) = ((∫ p, Real.exp (-t * YangMills.time p) ∂μ : ℝ) : ℂ) := by
    rw [oaiSpectralLaplace_imag theory hW0 v ht,
      ← oai_euclideanSemigroup_connected_inner theory hW0 hW1 hW2 v ht,
      oai_euclideanSemigroup_inner_eq_integral theory hW0 u ht]
  -- `μ` sees neither the complement of the cone, nor the gap region, nor the origin
  let G : Set YangMills.Spacetime := {p | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
    YangMills.minkowskiSquare p < Δ ^ 2}
  have hGm : MeasurableSet G := by
    have hms : Continuous YangMills.minkowskiSquare := by
      unfold YangMills.minkowskiSquare YangMills.time YangMills.spatial
      fun_prop
    exact forwardCone_measurable.inter
      ((measurableSet_singleton 0).compl.inter (measurableSet_lt hms.measurable measurable_const))
  have hG : μ G = 0 := diag_eq_zero_of_proj theory hGm u (hP u hu)
  have h0 : μ {0} = 0 :=
    diag_eq_zero_of_proj theory (measurableSet_singleton 0) u (proj_zero_eq_zero theory hW0 hW2 u hu)
  have hC : μ YangMills.forwardConeᶜ = 0 := oai_diagonal_forwardCone_compl_zero theory hW0 u
  have hae : ∀ᵐ p ∂μ, Real.exp (-t * YangMills.time p) ≤ Real.exp (-Δ * t) := by
    have hbad : μ (YangMills.forwardConeᶜ ∪ G ∪ {0}) = 0 :=
      measure_union_null (measure_union_null hC hG) h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with p hp
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hp
    obtain ⟨⟨hcone, hnG⟩, hne⟩ := hp
    have hge : Δ ^ 2 ≤ YangMills.minkowskiSquare p := by
      by_contra hlt
      exact hnG ⟨hcone, hne, lt_of_not_ge hlt⟩
    have htime : Δ ≤ YangMills.time p := by
      have hc : ‖YangMills.spatial p‖ ≤ YangMills.time p := hcone
      have hsq : Δ ^ 2 ≤ YangMills.time p ^ 2 := by
        unfold YangMills.minkowskiSquare at hge
        nlinarith [sq_nonneg ‖YangMills.spatial p‖]
      nlinarith [(norm_nonneg (YangMills.spatial p)).trans hc]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hint : (∫ p, Real.exp (-t * YangMills.time p) ∂μ) ≤ ‖u‖ ^ 2 * Real.exp (-Δ * t) := by
    calc (∫ p, Real.exp (-t * YangMills.time p) ∂μ)
        ≤ ∫ _p, Real.exp (-Δ * t) ∂μ := integral_mono_ae
          (by
            have := oai_exp_integrable theory hW0 u (div_nonneg ht zero_le_two)
            refine this.congr (Eventually.of_forall fun p => ?_)
            simp only; congr 1; ring)
          (integrable_const _) hae
      _ = ‖u‖ ^ 2 * Real.exp (-Δ * t) := by
          rw [integral_const, smul_eq_mul, diag_real_univ theory u]
  have hnn : 0 ≤ ∫ p, Real.exp (-t * YangMills.time p) ∂μ :=
    integral_nonneg fun p => (Real.exp_pos _).le
  rw [hconn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hint

/-- **The mass gap is exactly Euclidean decay.** For a theory satisfying `W0`–`W2`,
`OAIWightmanMassGapPos` holds iff the connected Euclidean two-point function of every field
vector decays exponentially at a common rate. -/
theorem oai_mass_gap_iff_laplace_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2) :
    OAIWightmanMassGapPos theory ↔
      ∃ m : ℝ, 0 < m ∧ ∀ word : List (Labels.carrier × YangMills.TestFunction),
        let v := (theory.fields.vector word).1
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖oaiSpectralLaplace theory v (Complex.I * (t : ℂ)) -
            (‖inner ℂ theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C * Real.exp (-m * t) := by
  constructor
  · intro hgap
    obtain ⟨m, hm, hdec⟩ := oai_laplace_decay_of_mass_gap theory hW0 hW1 hW2 hgap
    exact ⟨m, hm, fun word => hdec _⟩
  · rintro ⟨m, hm, hdec⟩
    exact oai_wightman_mass_gap_pos_of_laplace_decay theory hW0 hW1 hW2 hm hdec

/-- Exponential decay, at a common rate, of the connected Euclidean two-point function of
every field vector of `theory`. -/
def OAIConnectedEuclideanDecay {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ word : List (Labels.carrier × YangMills.TestFunction),
    let v := (theory.fields.vector word).1
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖oaiSpectralLaplace theory v (Complex.I * (t : ℂ)) -
        (‖inner ℂ theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C * Real.exp (-m * t)

theorem oai_mass_gap_iff_connected_euclidean_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (hax : theory.Axioms) :
    OAIWightmanMassGapPos theory ↔ OAIConnectedEuclideanDecay theory :=
  oai_mass_gap_iff_laplace_decay theory hax.w0 hax.w1 hax.w2

/-- **The OAI mass-gap challenge, restated exactly.** It holds iff every simple gauge group has a
regular Wilson family whose refinements carry OAI-admissible hierarchies with exponentially
decaying connected Euclidean two-point functions. Nothing else is hidden in the reduction. -/
theorem oai_ym_mass_gap_challenge_iff_connected_euclidean_decay :
    OAIYMMassGapChallenge ↔
      ∀ g : YangMills.GaugeGroup, g.IsSimple →
        ∃ C : YangMills.WilsonFamily g, YangMills.WilsonRegularity C ∧
          ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
            ∃ T : YangMills.Hierarchy C, T.Properties (p ∘ q) ∧
              OAIConnectedEuclideanDecay T.theory := by
  have key : ∀ {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
      (T : YangMills.Hierarchy C) (o : ℕ → ℕ), T.Properties o →
      (OAIWightmanMassGapPos T.theory ↔ OAIConnectedEuclideanDecay T.theory) :=
    fun T _ hT => oai_mass_gap_iff_connected_euclidean_decay T.theory hT.reconstruction.axioms
  constructor
  · intro h g hg
    obtain ⟨C, hC, hp⟩ := h g hg
    refine ⟨C, hC, fun p hpm => ?_⟩
    obtain ⟨q, hq, T, hT, hgap⟩ := hp p hpm
    exact ⟨q, hq, T, hT, (key T _ hT).mp hgap⟩
  · intro h g hg
    obtain ⟨C, hC, hp⟩ := h g hg
    refine ⟨C, hC, fun p hpm => ?_⟩
    obtain ⟨q, hq, T, hT, hdec⟩ := hp p hpm
    exact ⟨q, hq, T, hT, (key T _ hT).mpr hdec⟩

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.oai_laplace_decay_of_mass_gap
#print axioms Foundations.Substitutions.WilsonTick.oai_mass_gap_iff_laplace_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_ym_mass_gap_challenge_iff_connected_euclidean_decay
