import Foundations.Substitutions.WilsonTick.RavelLatticeReflection

/-!
# Transfer positivity of the slice energy

From `wilson_reflection_positive`: the connected two-point function of the time-symmetric slice
energy `symE` is nonnegative and log-convex at odd time separations, hence nonincreasing on the
half lattice.

`symE x = (spatial plaquettes at x) + ½ (temporal plaquettes at x and at x - e_t)`. Link reflection
maps it exactly onto `symE (θ x)`, which the plain site energy does not satisfy.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology

noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

/-- The unit time step. -/
abbrev eT (l : ℕ+) : Site l := Pi.single timeAxis 1

/-- Spatial plaquette energy at a site. -/
def spatialE (x : Site l) (U : Configuration g l) : ℝ :=
  ∑ d : Directions, if d.val.2 = timeAxis then 0 else plaqEnergy x d U

/-- Temporal plaquette energy at a site. -/
def temporalE (x : Site l) (U : Configuration g l) : ℝ :=
  ∑ d : Directions, if d.val.2 = timeAxis then plaqEnergy x d U else 0

/-- **Time-symmetric slice energy.** -/
def symE (x : Site l) (U : Configuration g l) : ℝ :=
  spatialE x U + (temporalE x U + temporalE (x - eT l) U) / 2

section Reflect

variable (hl : (l : ℕ) = 2 * h) (hh : 0 < h)

include hl hh in
theorem plaqE_posPart {q : Site l × Directions} (hq : plaqPos h q) (U : Configuration g l) :
    plaqEnergy q.1 q.2 (recon (posPart (h := h) U) 1 1) = plaqEnergy q.1 q.2 U := by
  rw [← plaqEnergy_pos hl (posPart U) (mirPart U) (crossPart U) hq, recon_coords hl hh U]

include hl hh in
theorem plaqE_mirPart {q : Site l × Directions} (hq : plaqPos h q) (U : Configuration g l) :
    plaqEnergy q.1 q.2 (recon (mirPart (h := h) U) 1 1) =
      plaqEnergy (reflPlaq q).1 (reflPlaq q).2 U := by
  rw [← plaqEnergy_refl hl hh (posPart U) (mirPart U) (crossPart U) hq, recon_coords hl hh U]

theorem reflSite_sub_eT (x : Site l) : reflSite (x - eT l) = reflSite x + eT l := by
  have := reflSite_add_time (x - eT l)
  rw [sub_add_cancel] at this
  rw [this, sub_add_cancel]

include hl in
theorem siteTime_sub_eT {x : Site l} (hx : 1 ≤ siteTime x) (h2 : 1 ≤ h) :
    siteTime (x - eT l) = siteTime x - 1 := by
  have hlt := siteTime_lt x
  rw [siteTime_sub_time x (by omega), show siteTime x + ((l : ℕ) - 1) = (siteTime x - 1) + l by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

include hl in
/-- All plaquettes of `symE x` are positive when `1 ≤ t` and `t + 2 ≤ h`. -/
theorem symE_plaqPos {x : Site l} (ht1 : 1 ≤ siteTime x) (ht2 : siteTime x + 2 ≤ h) :
    (∀ d : Directions, plaqPos h (x, d)) ∧
      (∀ d : Directions, d.val.2 = timeAxis → plaqPos h (x - eT l, d)) := by
  refine ⟨fun d => ?_, fun d hd => .inr ⟨hd, ?_⟩⟩
  · by_cases hd : d.val.2 = timeAxis
    · exact .inr ⟨hd, by simp only; omega⟩
    · exact .inl ⟨hd, by simp only; omega⟩
  · simp only; rw [siteTime_sub_eT hl ht1 (by omega)]; omega

include hl hh in
theorem symE_posPart {x : Site l} (ht1 : 1 ≤ siteTime x) (ht2 : siteTime x + 2 ≤ h)
    (U : Configuration g l) : symE x (recon (posPart (h := h) U) 1 1) = symE x U := by
  obtain ⟨h1, h2⟩ := symE_plaqPos hl ht1 ht2
  unfold symE spatialE temporalE
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rfl
    · exact plaqE_posPart hl hh (h1 d) U
  · congr 1; congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · exact plaqE_posPart hl hh (h1 d) U
      · rfl
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · exact plaqE_posPart hl hh (h2 d hd) U
      · rfl

include hl hh in
theorem symE_mirPart {x : Site l} (ht1 : 1 ≤ siteTime x) (ht2 : siteTime x + 2 ≤ h)
    (U : Configuration g l) : symE x (recon (mirPart (h := h) U) 1 1) = symE (reflSite x) U := by
  obtain ⟨h1, h2⟩ := symE_plaqPos hl ht1 ht2
  have rs : ∀ d : Directions, d.val.2 ≠ timeAxis → reflPlaq (x, d) = (reflSite x, d) :=
    fun d hd => if_neg hd
  have rt : ∀ d : Directions, d.val.2 = timeAxis → reflPlaq (x, d) = (reflSite x - eT l, d) :=
    fun d hd => if_pos hd
  have rt' : ∀ d : Directions, d.val.2 = timeAxis → reflPlaq (x - eT l, d) = (reflSite x, d) :=
    fun d hd => by
      rw [show reflPlaq (x - eT l, d) = (reflSite (x - eT l) - eT l, d) from if_pos hd,
        reflSite_sub_eT, add_sub_cancel_right]
  unfold symE spatialE temporalE
  have hs : (∑ d : Directions, if d.val.2 = timeAxis then (0 : ℝ)
      else plaqEnergy x d (recon (mirPart (h := h) U) 1 1)) =
      ∑ d : Directions, if d.val.2 = timeAxis then 0 else plaqEnergy (reflSite x) d U := by
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rfl
    · have := plaqE_mirPart hl hh (h1 d) U
      rw [rs d hd] at this; exact this
  have ht : (∑ d : Directions, if d.val.2 = timeAxis then
      plaqEnergy x d (recon (mirPart (h := h) U) 1 1) else 0) =
      ∑ d : Directions, if d.val.2 = timeAxis then plaqEnergy (reflSite x - eT l) d U else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · have := plaqE_mirPart hl hh (h1 d) U
      rw [rt d hd] at this; exact this
    · rfl
  have ht' : (∑ d : Directions, if d.val.2 = timeAxis then
      plaqEnergy (x - eT l) d (recon (mirPart (h := h) U) 1 1) else 0) =
      ∑ d : Directions, if d.val.2 = timeAxis then plaqEnergy (reflSite x) d U else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · have := plaqE_mirPart hl hh (h2 d hd) U
      rw [rt' d hd] at this; exact this
    · rfl
  rw [hs, ht, ht']
  ring

end Reflect

section Form

theorem posPart_continuous : Continuous (posPart (h := h) (g := g) (l := l)) :=
  continuous_pi fun _ => continuous_apply _

theorem mirPart_continuous : Continuous (mirPart (h := h) (g := g) (l := l)) := by
  refine continuous_pi fun p => ?_
  simp only [mirPart, mirrorOrient]
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

/-- The reflection form `B(φ, ψ) = ∫ φ(positive half) · ψ(mirrored half)`. -/
def reflForm (μ : Measure (Configuration g l)) (φ ψ : (PosLink (l := l) h → g.image) → ℝ) : ℝ :=
  ∫ U, φ (posPart U) * ψ (mirPart U) ∂μ

theorem reflForm_integrable (μ : Measure (Configuration g l)) [IsFiniteMeasure μ]
    {φ ψ : (PosLink (l := l) h → g.image) → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    Integrable (fun U => φ (posPart U) * ψ (mirPart U)) μ :=
  ((hφ.comp posPart_continuous).mul (hψ.comp mirPart_continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Bilinear expansion of the reflection form. -/
theorem reflForm_expand (μ : Measure (Configuration g l)) [IsFiniteMeasure μ]
    {φ ψ : (PosLink (l := l) h → g.image) → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (t : ℝ) :
    reflForm μ (fun X => φ X + t * ψ X) (fun X => φ X + t * ψ X) =
      reflForm μ ψ ψ * (t * t) + (reflForm μ φ ψ + reflForm μ ψ φ) * t + reflForm μ φ φ := by
  have i1 := reflForm_integrable μ hψ hψ
  have i2 := reflForm_integrable μ hφ hψ
  have i3 := reflForm_integrable μ hψ hφ
  have i4 := reflForm_integrable μ hφ hφ
  unfold reflForm
  have e : (fun U => (φ (posPart U) + t * ψ (posPart U)) * (φ (mirPart U) + t * ψ (mirPart U))) =
      fun U => ((t * t) * (ψ (posPart U) * ψ (mirPart U)) +
        (t * (φ (posPart U) * ψ (mirPart U)) + t * (ψ (posPart U) * φ (mirPart U)))) +
        φ (posPart U) * φ (mirPart U) := funext fun U => by ring
  have j1 : Integrable (fun U => t * t * (ψ (posPart U) * ψ (mirPart U))) μ := i1.const_mul _
  have j2 : Integrable (fun U => t * (φ (posPart U) * ψ (mirPart U))) μ := i2.const_mul _
  have j3 : Integrable (fun U => t * (ψ (posPart U) * φ (mirPart U))) μ := i3.const_mul _
  have j23 : Integrable (fun U => t * (φ (posPart U) * ψ (mirPart U)) +
      t * (ψ (posPart U) * φ (mirPart U))) μ := j2.add j3
  have j123 : Integrable (fun U => t * t * (ψ (posPart U) * ψ (mirPart U)) +
      (t * (φ (posPart U) * ψ (mirPart U)) + t * (ψ (posPart U) * φ (mirPart U)))) μ := j1.add j23
  rw [e, integral_add j123 i4, integral_add j1 j23, integral_add j2 j3, integral_const_mul,
    integral_const_mul, integral_const_mul]
  ring

variable (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h) {β : ℝ} (hβ : 0 ≤ β)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

include hl hh hβ in
/-- **Reflection positivity for real continuous observables.** -/
theorem reflForm_self_nonneg {φ : (PosLink (l := l) h → g.image) → ℝ} (hφ : Continuous φ) :
    0 ≤ reflForm (wilsonLaw g l β haar) φ φ := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hφ.continuousOn
  have hRP := wilson_reflection_positive hl hh hβ haar (fun X => (φ X : ℂ))
    (Complex.continuous_ofReal.comp hφ).measurable (BF := max C 0) (le_max_right _ _)
    (fun X => by rw [Complex.norm_real]; exact (hC X trivial).trans (le_max_left _ _))
  have hfun : (fun U : Configuration g l => (φ (posPart U) : ℂ) * starRingEnd ℂ (φ (mirPart U) : ℂ)) =
      fun U => ((φ (posPart U) * φ (mirPart U) : ℝ) : ℂ) := funext fun U => by
    rw [Complex.conj_ofReal]; push_cast; ring
  have heq : ∫ U, (φ (posPart U) : ℂ) * starRingEnd ℂ (φ (mirPart U) : ℂ) ∂wilsonLaw g l β haar =
      ((reflForm (wilsonLaw g l β haar) φ φ : ℝ) : ℂ) := by
    rw [hfun]; unfold reflForm; exact_mod_cast integral_ofReal (𝕜 := ℂ)
  rw [heq, Complex.ofReal_re] at hRP
  exact hRP

include hl hh hβ in
/-- **Cauchy–Schwarz for the reflection form.** -/
theorem reflForm_cs {φ ψ : (PosLink (l := l) h → g.image) → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) :
    (reflForm (wilsonLaw g l β haar) φ ψ + reflForm (wilsonLaw g l β haar) ψ φ) ^ 2 ≤
      4 * reflForm (wilsonLaw g l β haar) ψ ψ * reflForm (wilsonLaw g l β haar) φ φ := by
  have hq : ∀ t : ℝ, 0 ≤ reflForm (wilsonLaw g l β haar) ψ ψ * (t * t) +
      (reflForm (wilsonLaw g l β haar) φ ψ + reflForm (wilsonLaw g l β haar) ψ φ) * t +
      reflForm (wilsonLaw g l β haar) φ φ := fun t => by
    rw [← reflForm_expand _ hφ hψ t]
    exact reflForm_self_nonneg hl hh hβ haar (hφ.add (continuous_const.mul hψ))
  have := discrim_le_zero hq
  unfold discrim at this
  linarith

end Form

section Slices

theorem plaqEnergy_shiftConf (x z : Site l) (d : Directions) (U : Configuration g l) :
    plaqEnergy x d (shiftConf z U) = plaqEnergy (x + z) d U := by
  unfold plaqEnergy; rw [plaquette_shift]

theorem symE_shift (x z : Site l) (U : Configuration g l) :
    symE x (shiftConf z U) = symE (x + z) U := by
  simp only [symE, spatialE, temporalE, plaqEnergy_shiftConf]
  rw [show x - eT l + z = x + z - eT l by abel]

theorem symE_continuous (x : Site l) : Continuous (symE (g := g) x) := by
  unfold symE spatialE temporalE
  refine (continuous_finsetSum _ fun d _ => ?_).add
    (((continuous_finsetSum _ fun d _ => ?_).add (continuous_finsetSum _ fun d _ => ?_)).div_const _)
  all_goals split_ifs
  all_goals first | exact continuous_const | exact plaqEnergy_continuous _ _

/-- Mean slice energy. -/
def sliceMean (μ : Measure (Configuration g l)) : ℝ := ∫ U, symE (0 : Site l) U ∂μ

/-- Connected slice two-point function. -/
def sliceTwo (μ : Measure (Configuration g l)) (x y : Site l) : ℝ :=
  ∫ U, (symE x U - sliceMean μ) * (symE y U - sliceMean μ) ∂μ

/-- Correlation at time separation `w`. -/
def sliceCorr (μ : Measure (Configuration g l)) (w : ZMod l.val) : ℝ :=
  sliceTwo μ 0 (Pi.single timeAxis w)

variable {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem sliceMean_eq (x : Site l) :
    ∫ U, symE x U ∂wilsonLaw g l β haar = sliceMean (wilsonLaw g l β haar) := by
  unfold sliceMean
  have := wilsonLaw_integral_shift x β haar (fun U => symE (0 : Site l) U)
  simp only [symE_shift, zero_add] at this
  exact this

theorem sliceTwo_shift (x y z : Site l) :
    sliceTwo (wilsonLaw g l β haar) (x + z) (y + z) = sliceTwo (wilsonLaw g l β haar) x y := by
  unfold sliceTwo
  have := wilsonLaw_integral_shift z β haar
    (fun U => (symE x U - sliceMean (wilsonLaw g l β haar)) *
      (symE y U - sliceMean (wilsonLaw g l β haar)))
  simp only [symE_shift] at this
  exact this

theorem sliceTwo_comm (x y : Site l) (μ : Measure (Configuration g l)) :
    sliceTwo μ x y = sliceTwo μ y x := by
  unfold sliceTwo; simp_rw [mul_comm]

theorem sliceTwo_time (u v : ZMod l.val) :
    sliceTwo (wilsonLaw g l β haar) (Pi.single timeAxis u) (Pi.single timeAxis v) =
      sliceCorr (wilsonLaw g l β haar) (v - u) := by
  unfold sliceCorr
  have := sliceTwo_shift (β := β) haar (0 : Site l) (Pi.single timeAxis (v - u)) (Pi.single timeAxis u)
  rw [zero_add, ← Pi.single_add, sub_add_cancel] at this
  exact this

theorem sliceCorr_neg (w : ZMod l.val) :
    sliceCorr (wilsonLaw g l β haar) (-w) = sliceCorr (wilsonLaw g l β haar) w := by
  have h1 := sliceTwo_time (β := β) haar (l := l) w 0
  rw [zero_sub, Pi.single_zero] at h1
  rw [← h1, sliceTwo_comm]
  rfl

end Slices

section Transfer

/-- Correlation at natural time separation `n`. -/
def sliceF (μ : Measure (Configuration g l)) (n : ℕ) : ℝ := sliceCorr μ (n : ZMod l.val)

/-- The site at natural time `t`. -/
abbrev tsite (l : ℕ+) (t : ℕ) : Site l := Pi.single timeAxis (t : ZMod l.val)

theorem siteTime_tsite {t : ℕ} (ht : t < l) : siteTime (tsite l t) = t := by
  show ((Pi.single timeAxis (t : ZMod l.val) : Site l) timeAxis).val = t
  rw [Pi.single_eq_same, ZMod.val_natCast, Nat.mod_eq_of_lt ht]

theorem reflSite_tsite (t : ℕ) :
    reflSite (tsite l t) = Pi.single timeAxis (-1 - (t : ZMod l.val)) := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk; simp [reflSite]
  · simp [reflSite, hk, Pi.single_apply]

/-- The centered slice energy at time `t`, read on the positive half. -/
def sliceObs (μ : Measure (Configuration g l)) (t : ℕ) (X : PosLink (l := l) h → g.image) : ℝ :=
  symE (tsite l t) (recon X 1 1) - sliceMean μ

theorem sliceObs_continuous (μ : Measure (Configuration g l)) (t : ℕ) :
    Continuous (sliceObs (h := h) μ t) :=
  ((symE_continuous _).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

variable (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h) {β : ℝ} (hβ : 0 ≤ β)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

include hl hh in
theorem reflForm_slices {t s : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 2 ≤ h) (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ h) :
    reflForm (wilsonLaw g l β haar) (sliceObs (h := h) (wilsonLaw g l β haar) t)
      (sliceObs (h := h) (wilsonLaw g l β haar) s) = sliceF (wilsonLaw g l β haar) (t + s + 1) := by
  have hh0 : 0 < h := by omega
  have hts : siteTime (tsite l t) = t := siteTime_tsite (by omega)
  have hss : siteTime (tsite l s) = s := siteTime_tsite (by omega)
  have p1 := symE_posPart (g := g) hl hh0 (x := tsite l t) (by rw [hts]; exact ht1) (by rw [hts]; exact ht2)
  have p2 := symE_mirPart (g := g) hl hh0 (x := tsite l s) (by rw [hss]; exact hs1) (by rw [hss]; exact hs2)
  unfold reflForm sliceObs
  simp_rw [p1, p2, reflSite_tsite]
  change sliceTwo _ (Pi.single timeAxis (t : ZMod l.val)) (Pi.single timeAxis (-1 - (s : ZMod l.val))) = _
  rw [sliceTwo_time, sliceF,
    show (-1 - (s : ZMod l.val) - t) = -(((t + s + 1 : ℕ) : ZMod l.val)) by push_cast; ring,
    sliceCorr_neg]

include hl hh hβ in
/-- **Positivity at odd separations.** -/
theorem sliceF_odd_nonneg {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 2 ≤ h) :
    0 ≤ sliceF (wilsonLaw g l β haar) (2 * t + 1) := by
  have := reflForm_self_nonneg hl hh hβ haar (sliceObs_continuous (h := h) (wilsonLaw g l β haar) t)
  rw [reflForm_slices hl hh haar ht1 ht2 ht1 ht2, show t + t + 1 = 2 * t + 1 by ring] at this
  exact this

include hl hh hβ in
/-- **Log-convexity at odd separations.** -/
theorem sliceF_logconvex {t s : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 2 ≤ h) (hs1 : 1 ≤ s)
    (hs2 : s + 2 ≤ h) :
    sliceF (wilsonLaw g l β haar) (t + s + 1) ^ 2 ≤
      sliceF (wilsonLaw g l β haar) (2 * t + 1) * sliceF (wilsonLaw g l β haar) (2 * s + 1) := by
  have := reflForm_cs hl hh hβ haar (sliceObs_continuous (h := h) (wilsonLaw g l β haar) t)
    (sliceObs_continuous (h := h) (wilsonLaw g l β haar) s)
  rw [reflForm_slices hl hh haar ht1 ht2 hs1 hs2, reflForm_slices hl hh haar hs1 hs2 ht1 ht2,
    reflForm_slices hl hh haar hs1 hs2 hs1 hs2, reflForm_slices hl hh haar ht1 ht2 ht1 ht2,
    show s + t + 1 = t + s + 1 by ring, show s + s + 1 = 2 * s + 1 by ring,
    show t + t + 1 = 2 * t + 1 by ring] at this
  nlinarith

/-- Periodic symmetry. -/
theorem sliceF_symm {n : ℕ} (hn : n ≤ l) :
    sliceF (wilsonLaw g l β haar) ((l : ℕ) - n) = sliceF (wilsonLaw g l β haar) n := by
  unfold sliceF
  rw [Nat.cast_sub hn, show (((l : ℕ) : ℕ) : ZMod l.val) = 0 from ZMod.natCast_self _, zero_sub,
    sliceCorr_neg]

end Transfer

section Sequence

/-- A nonnegative, log-convex, symmetric sequence on `[1, K]` is nonincreasing on its first half. -/
theorem logconvex_symm_antitone (a : ℕ → ℝ) (K : ℕ)
    (h0 : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ a k)
    (hlc : ∀ k, 2 ≤ k → k + 1 ≤ K → a k ^ 2 ≤ a (k - 1) * a (k + 1))
    (hsym : ∀ k, 1 ≤ k → k ≤ K → a k = a (K + 1 - k)) :
    ∀ k, 1 ≤ k → 2 * (k + 1) ≤ K + 1 → a (k + 1) ≤ a k := by
  intro k hk hkK
  by_contra hcon
  push_neg at hcon
  -- strict increase propagates
  have hinc : ∀ m, k + m + 1 ≤ K → a (k + m) < a (k + m + 1) := by
    intro m
    induction m with
    | zero => intro _; simpa using hcon
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hpos : 0 < a (k + m) := by
        rcases (h0 (k + m) (by omega) (by omega)).lt_or_eq with hp | hp
        · exact hp
        · exfalso
          have hl := hlc (k + m + 1) (by omega) (by omega)
          rw [show k + m + 1 - 1 = k + m by omega, ← hp, zero_mul] at hl
          have : a (k + m + 1) = 0 := by nlinarith [sq_nonneg (a (k + m + 1))]
          linarith
      have hl := hlc (k + m + 1) (by omega) (by omega)
      rw [show k + m + 1 - 1 = k + m by omega] at hl
      show a (k + m + 1) < a (k + m + 1 + 1)
      by_contra hle
      push_neg at hle
      have h1 : 0 < a (k + m + 1) := lt_trans hpos hprev
      nlinarith
  have hmono : ∀ m, k + m ≤ K → a k + 0 ≤ a (k + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := hinc m (by omega)
      have := ih (by omega)
      rw [show k + (m + 1) = k + m + 1 by ring]
      linarith
  -- a (k+1) > a k = a (K+1-k), but K+1-k > K-k ≥ k+1 and the sequence increases from k
  have hs := hsym k hk (by omega)
  have hstep := hinc (K - k - k) (by omega)
  rw [show k + (K - k - k) + 1 = K + 1 - k by omega] at hstep
  have hup := hinc 0 (by omega)
  have hmid := hmono (K - k - k) (by omega)
  simp only [add_zero] at hup hmid
  rw [show k + (K - k - k) = K - k by omega] at hmid hstep
  linarith

end Sequence




end

end Foundations.Substitutions.WilsonTick
