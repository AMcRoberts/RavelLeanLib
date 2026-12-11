import Mathlib

/-! # Closed sets almost-invariant under an expanding flow-direction automorphism are trivial

Let `X` be a compact second-countable abelian group with Haar measure `ν`, `τ : ℝ → X` a
continuous homomorphism with dense range, and `I` a measure-preserving automorphism that
expands the flow: `I (τ s) = τ (λ s)`, `λ > 1`.  A **closed** set `M` with `I⁻¹ M = M` almost
everywhere has measure `0` or full measure.

Closedness is what makes the argument elementary: translation is continuous in measure at `0` by
outer regularity and compactness, with no `L¹` approximation.  The expanding direction forces
translation invariance along the flow (a Hopf argument), and density of the flow spreads it to all
of `X`, where a Tonelli computation gives `ν M · ν Mᶜ = 0`. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false

section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [ν.IsAddHaarMeasure]

/-- Translate: `shiftPre M h = {x | x + h ∈ M}`. -/
def shiftPre (M : Set X) (h : X) : Set X := (fun x => x + h) ⁻¹' M

/-- The measure of the symmetric difference of `M` with its translate. -/
noncomputable def shiftDefect (M : Set X) (h : X) : ℝ≥0∞ := ν (symmDiff M (shiftPre M h))

variable {ν}

theorem shiftPre_shiftPre (M : Set X) (h h' : X) :
    shiftPre (shiftPre M h') h = shiftPre M (h + h') := by
  ext x; simp [shiftPre, add_assoc]

theorem shiftPre_symmDiff (A B : Set X) (h : X) :
    shiftPre (symmDiff A B) h = symmDiff (shiftPre A h) (shiftPre B h) :=
  Set.preimage_symmDiff _ _

theorem shiftPre_zero (M : Set X) : shiftPre M 0 = M := by ext x; simp [shiftPre]

theorem measure_shiftPre (A : Set X) (h : X) : ν (shiftPre A h) = ν A :=
  measure_preimage_add_right ν h A

theorem shiftDefect_add_le (M : Set X) (h h' : X) :
    shiftDefect ν M (h + h') ≤ shiftDefect ν M h + shiftDefect ν M h' := by
  unfold shiftDefect
  calc ν (symmDiff M (shiftPre M (h + h')))
      ≤ ν (symmDiff M (shiftPre M h)) + ν (symmDiff (shiftPre M h) (shiftPre M (h + h'))) :=
        measure_symmDiff_le _ _ _
    _ = ν (symmDiff M (shiftPre M h)) + ν (symmDiff M (shiftPre M h')) := by
        congr 1
        have : symmDiff (shiftPre M h) (shiftPre M (h + h')) =
            shiftPre (symmDiff M (shiftPre M h')) h := by
          rw [shiftPre_symmDiff, shiftPre_shiftPre]
        rw [this, measure_shiftPre]

theorem shiftDefect_neg (M : Set X) (h : X) : shiftDefect ν M (-h) = shiftDefect ν M h := by
  unfold shiftDefect
  have : symmDiff (shiftPre M h) M = shiftPre (symmDiff M (shiftPre M (-h))) h := by
    rw [shiftPre_symmDiff, shiftPre_shiftPre, add_neg_cancel, shiftPre_zero]
  rw [← measure_shiftPre (ν := ν) _ h, ← this, symmDiff_comm]

/-- **Continuity in measure at `0`** of the translates of a closed set. -/
theorem shiftDefect_small (M : Set X) (hM : IsClosed M) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ V ∈ 𝓝 (0 : X), ∀ h ∈ V, shiftDefect ν M h ≤ ε := by
  have hMc : IsCompact M := hM.isCompact
  have hfin : ν M ≠ ⊤ := hMc.measure_lt_top.ne
  have hε2 : ε / 2 ≠ 0 := by simpa using hε
  obtain ⟨U, hMU, hUo, hU⟩ := Set.exists_isOpen_lt_add (μ := ν) M hfin hε2
  obtain ⟨t, ht, hMt⟩ := compact_open_separated_add_right hMc hUo hMU
  have ht' : t ∩ -t ∈ 𝓝 (0 : X) := Filter.inter_mem ht (by simpa using (neg_mem_nhds_zero X ht))
  refine ⟨t ∩ -t, ht', fun h hh => ?_⟩
  -- `M_h ⊆ U` for `-h ∈ t`
  have hsub : ∀ k ∈ t, shiftPre M (-k) ⊆ U := by
    intro k hk x hx
    apply hMt
    refine ⟨x + -k, hx, k, hk, ?_⟩
    simp
  have hdiff : ∀ k ∈ t, ν (shiftPre M (-k) \ M) ≤ ε / 2 := by
    intro k hk
    have h1 : ν (shiftPre M (-k) \ M) ≤ ν (U \ M) := measure_mono (sdiff_subset_sdiff_left (hsub k hk))
    have h2 : ν (U \ M) = ν U - ν M := measure_sdiff hMU hM.nullMeasurableSet hfin
    have h3 : ν U - ν M ≤ ε / 2 := by
      have : ν U ≤ ν M + ε / 2 := hU.le
      exact tsub_le_iff_left.2 this
    exact h1.trans (h2 ▸ h3)
  have hA : ν (shiftPre M h \ M) ≤ ε / 2 := by
    have := hdiff (-h) (by simpa using hh.2)
    simpa using this
  have hB : ν (M \ shiftPre M h) ≤ ε / 2 := by
    have : ν (M \ shiftPre M h) = ν (shiftPre M (-h) \ M) := by
      rw [← measure_shiftPre (ν := ν) (M \ shiftPre M h) (-h)]
      congr 1
      ext x
      simp [shiftPre]
    rw [this]; exact hdiff h hh.1
  unfold shiftDefect
  rw [Set.symmDiff_def]
  calc ν (M \ shiftPre M h ∪ shiftPre M h \ M)
      ≤ ν (M \ shiftPre M h) + ν (shiftPre M h \ M) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hB hA
    _ = ε := ENNReal.add_halves ε

variable (τ : ℝ →+ X) (I : X ≃+ X)

theorem shiftDefect_le_symm (I : X ≃+ X) (hI : MeasurePreserving I ν ν) (M : Set X) (hM : IsClosed M)
    (hinv : ν (symmDiff (I ⁻¹' M) M) = 0) (h : X) :
    shiftDefect ν M h ≤ shiftDefect ν M (I.symm h) := by
  set N : Set X := I ⁻¹' M with hN
  set k : X := I.symm h with hk
  have hMh : MeasurableSet (shiftPre M h) :=
    (hM.preimage (continuous_id.add continuous_const)).measurableSet
  have hpre : I ⁻¹' (shiftPre M h) = shiftPre N k := by
    ext x
    simp only [shiftPre, Set.mem_preimage, hN, hk]
    rw [map_add, AddEquiv.apply_symm_apply]
  have h1 : shiftDefect ν M h = ν (symmDiff N (shiftPre N k)) := by
    unfold shiftDefect
    rw [← hpre, ← Set.preimage_symmDiff]
    exact (hI.measure_preimage (hM.measurableSet.symmDiff hMh).nullMeasurableSet).symm
  rw [h1]
  unfold shiftDefect
  have hnull : ν (symmDiff (shiftPre M k) (shiftPre N k)) = 0 := by
    rw [← shiftPre_symmDiff, measure_shiftPre, symmDiff_comm]; exact hinv
  calc ν (symmDiff N (shiftPre N k))
      ≤ ν (symmDiff N M) + ν (symmDiff M (shiftPre N k)) := measure_symmDiff_le _ _ _
    _ ≤ ν (symmDiff N M) + (ν (symmDiff M (shiftPre M k)) + ν (symmDiff (shiftPre M k) (shiftPre N k))) := by
        gcongr; exact measure_symmDiff_le _ _ _
    _ = ν (symmDiff M (shiftPre M k)) := by rw [hinv, hnull]; simp

theorem shiftDefect_flow_zero (hτc : Continuous τ) (hI : MeasurePreserving I ν ν)
    (lam : ℝ) (hlam : 1 < lam) (hIτ : ∀ s, I (τ s) = τ (lam * s))
    (M : Set X) (hM : IsClosed M) (hinv : ν (symmDiff (I ⁻¹' M) M) = 0) (s : ℝ) :
    shiftDefect ν M (τ s) = 0 := by
  have hlam0 : 0 < lam := by linarith
  have hstep : ∀ n : ℕ, shiftDefect ν M (τ s) ≤ shiftDefect ν M (τ (s / lam ^ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have : I.symm (τ (s / lam ^ n)) = τ (s / lam ^ (n + 1)) := by
        rw [AddEquiv.symm_apply_eq, hIτ]
        congr 1
        field_simp
        ring
      have h := shiftDefect_le_symm I hI M hM hinv (τ (s / lam ^ n))
      rwa [this] at h
  by_contra hne
  have hfin : shiftDefect ν M (τ s) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) (measure_mono (Set.subset_univ _))
  have hhalf : shiftDefect ν M (τ s) / 2 ≠ 0 := by simpa using hne
  obtain ⟨V, hV, hVs⟩ := shiftDefect_small (ν := ν) M hM hhalf
  have hlim : Tendsto (fun n : ℕ => τ (s / lam ^ n)) atTop (𝓝 (0 : X)) := by
    have h1 : Tendsto (fun n : ℕ => s / lam ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hlam0.le)
        (inv_lt_one_of_one_lt₀ hlam)).const_mul s
      simpa [div_eq_mul_inv, inv_pow] using this
    have := (hτc.tendsto 0).comp h1
    rw [map_zero] at this
    exact this
  obtain ⟨n, hn⟩ := (hlim.eventually hV).exists
  have := (hstep n).trans (hVs _ hn)
  exact absurd this (not_le.2 (ENNReal.half_lt_self hne hfin))

/-- Translation invariance for the whole group. -/
theorem shiftDefect_all_zero (hτc : Continuous τ) (hτd : DenseRange τ) (hI : MeasurePreserving I ν ν)
    (lam : ℝ) (hlam : 1 < lam) (hIτ : ∀ s, I (τ s) = τ (lam * s))
    (M : Set X) (hM : IsClosed M) (hinv : ν (symmDiff (I ⁻¹' M) M) = 0) (h : X) :
    shiftDefect ν M h = 0 := by
  by_contra hne
  have hfin : shiftDefect ν M h ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) (measure_mono (Set.subset_univ _))
  have hhalf : shiftDefect ν M h / 2 ≠ 0 := by simpa using hne
  obtain ⟨V, hV, hVs⟩ := shiftDefect_small (ν := ν) M hM hhalf
  have hn : (fun y => h - y) ⁻¹' V ∈ 𝓝 h := by
    apply (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
    simpa using hV
  obtain ⟨_, hyV, ⟨s, rfl⟩⟩ := mem_closure_iff_nhds.1 (hτd.closure_eq ▸ Set.mem_univ h) _ hn
  have hsum : shiftDefect ν M h ≤ shiftDefect ν M (τ s) + shiftDefect ν M (h - τ s) := by
    have := shiftDefect_add_le (ν := ν) M (τ s) (h - τ s)
    rwa [add_sub_cancel] at this
  rw [shiftDefect_flow_zero τ I hτc hI lam hlam hIτ M hM hinv s, zero_add] at hsum
  exact absurd (hsum.trans (hVs _ hyV)) (not_le.2 (ENNReal.half_lt_self hne hfin))

/-- **Closed almost-invariant sets are trivial.** -/
theorem closed_inv_trivial (hτc : Continuous τ) (hτd : DenseRange τ) (hI : MeasurePreserving I ν ν)
    (lam : ℝ) (hlam : 1 < lam) (hIτ : ∀ s, I (τ s) = τ (lam * s))
    (M : Set X) (hM : IsClosed M) (hinv : ν (symmDiff (I ⁻¹' M) M) = 0) :
    ν M = 0 ∨ ν Mᶜ = 0 := by
  have hall := shiftDefect_all_zero τ I hτc hτd hI lam hlam hIτ M hM hinv
  set S : Set (X × X) := {p | p.1 ∈ M ∧ p.1 + p.2 ∉ M} with hS
  have hSm : MeasurableSet S := by
    refine (measurable_fst hM.measurableSet).inter ?_
    exact (measurable_add hM.measurableSet).compl
  have h1 : (ν.prod ν) S = ν M * ν Mᶜ := by
    rw [Measure.prod_apply hSm]
    have : ∀ x, ν (Prod.mk x ⁻¹' S) = M.indicator (fun _ => ν Mᶜ) x := by
      intro x
      by_cases hx : x ∈ M
      · rw [Set.indicator_of_mem hx]
        have : Prod.mk x ⁻¹' S = (fun y => x + y) ⁻¹' Mᶜ := by
          ext y; simp [hS, hx]
        rw [this]; exact measure_preimage_add ν x Mᶜ
      · rw [Set.indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [hS, hx]
        rw [this]; simp
    simp_rw [this]
    rw [lintegral_indicator_const hM.measurableSet, mul_comm]
  have h2 : (ν.prod ν) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have : ∀ h, ν ((fun x => (x, h)) ⁻¹' S) = 0 := by
      intro h
      have hsub : (fun x => (x, h)) ⁻¹' S ⊆ symmDiff M (shiftPre M h) := by
        intro x hx
        exact Or.inl ⟨hx.1, hx.2⟩
      exact measure_mono_null hsub (hall h)
    simp [this]
  rw [h1] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

end

end Foundations.Substitutions.Geometry
