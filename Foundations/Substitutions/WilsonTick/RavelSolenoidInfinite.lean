import Foundations.Substitutions.WilsonTick.RavelSolenoidHilbert
import Foundations.Substitutions.WilsonTick.RavelWilsonSolenoidVolumes

/-!
# The infinite-volume Wilson solenoid

Torus configurations extend periodically to `ℤ⁴`. The space `ZConf g` of `ℤ⁴`-configurations is a
countable product of compact metrizable spaces, hence compact metrizable, and so are its
probability measures. Coarsening on `ℤ⁴` (`z ↦ 2z`, ordered product of the two fine links)
commutes exactly with periodic extension. So the solenoid levels of every volume push forward to
`ZConf g`, one subsequence of volumes converges at every level, and the limits are consistent:
the infinite-volume continuum family `ρ∞`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

/-- Sites of `ℤ⁴`. -/
abbrev ZSite := Axis → ℤ
/-- Configurations on `ℤ⁴`. -/
abbrev ZConf (g : GaugeGroup) := (ZSite × Axis) → g.image

instance zconf_borel : BorelSpace (ZConf g) := Pi.borelSpace

/-- Reduction of a `ℤ⁴` site to the torus. -/
def toSite (l : ℕ+) (z : ZSite) : Site l := fun i => ((z i : ℤ) : ZMod l.val)

theorem toSite_add (l : ℕ+) (z w : ZSite) : toSite l (z + w) = toSite l z + toSite l w := by
  funext i; simp [toSite]

theorem toSite_single (l : ℕ+) (a : Axis) : toSite l (Pi.single a 1) = Pi.single a 1 := by
  funext i
  by_cases hi : i = a
  · subst hi; simp [toSite]
  · simp [toSite, Pi.single_apply, hi]

/-- Periodic extension of a torus configuration. -/
def periodicExt (l : ℕ+) (U : Configuration g l) : ZConf g := fun e => U (toSite l e.1, e.2)

theorem periodicExt_continuous (l : ℕ+) : Continuous (periodicExt (g := g) l) :=
  continuous_pi fun _ => continuous_apply _

/-- One coarsening step on `ℤ⁴`. -/
def zStepDown (V : ZConf g) : ZConf g := fun e =>
  V (2 • e.1, e.2) * V (2 • e.1 + Pi.single e.2 1, e.2)

theorem zStepDown_continuous : Continuous (zStepDown (g := g)) :=
  continuous_pi fun _ => (continuous_apply _).mul (continuous_apply _)

theorem cast_double (L₀ : ℕ+) (m : ℕ) (z : ℤ) :
    (((2 * ((z : ZMod (dyadicLen L₀ m).val)).val : ℕ)) : ZMod (dyadicLen L₀ (m + 1)).val) =
      ((2 * z : ℤ) : ZMod (dyadicLen L₀ (m + 1)).val) := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hs := dyadicLen_succ L₀ m
  set N := ((dyadicLen L₀ m : ℕ+) : ℕ)
  have hv : (((z : ZMod N).val : ℕ) : ℤ) = z % (N : ℤ) := ZMod.val_intCast z
  push_cast
  rw [hv, hs]
  refine ⟨z / (N : ℤ), ?_⟩
  push_cast
  rw [Int.emod_def]
  ring

theorem toSite_double (L₀ : ℕ+) (m : ℕ) (z : ZSite) :
    dyadicLiftSite L₀ m (toSite (dyadicLen L₀ m) z) = toSite (dyadicLen L₀ (m + 1)) (2 • z) := by
  funext i
  simp only [dyadicLiftSite, toSite, Pi.smul_apply, smul_eq_mul]
  exact cast_double L₀ m (z i)

theorem zStepDown_periodicExt (L₀ : ℕ+) (m : ℕ) (U : Configuration g (dyadicLen L₀ (m + 1))) :
    zStepDown (periodicExt _ U) = periodicExt _ (dyadicStepDown L₀ m U) := by
  funext ⟨z, a⟩
  simp only [zStepDown, periodicExt, dyadicStepDown]
  rw [toSite_double, toSite_add, toSite_single]

theorem zDown_periodicExt (L₀ : ℕ+) (m : ℕ) :
    ∀ M, m ≤ M → ∀ U : Configuration g (dyadicLen L₀ M),
      zStepDown^[M - m] (periodicExt _ U) = periodicExt _ (dyadicDown L₀ m M U) := by
  intro M
  induction M with
  | zero =>
    intro hle U
    have hm : m = 0 := Nat.eq_zero_of_le_zero hle
    subst hm
    simp [dyadicDown_self]
  | succ M ih =>
    intro hle U
    by_cases heq : m = M + 1
    · subst heq
      simp [dyadicDown_self]
    · have hne : m ≠ M + 1 := heq
      rw [show M + 1 - m = (M - m) + 1 by omega, Function.iterate_succ_apply,
        zStepDown_periodicExt, ih (by omega)]
      simp only [dyadicDown, dif_neg hne, Function.comp_apply]

/-- The level-`m` measure of volume `p`, on `ℤ⁴`. -/
def zMeasure {L₀ : ℕ → ℕ+} (ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m)))
    (p m : ℕ) : ProbabilityMeasure (ZConf g) :=
  (ν p m).map (periodicExt_continuous _).measurable.aemeasurable

theorem zMeasure_step {L₀ : ℕ → ℕ+}
    {ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m))}
    (hcons : ∀ p m, (ν p (m + 1)).map
      (dyadicDown_continuous (L₀ p) m (m + 1)).measurable.aemeasurable = ν p m) (p m : ℕ) :
    (zMeasure ν p (m + 1)).map zStepDown_continuous.measurable.aemeasurable = zMeasure ν p m := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [zMeasure, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map zStepDown_continuous.measurable (periodicExt_continuous _).measurable]
  have hfun : zStepDown (g := g) ∘ periodicExt (dyadicLen (L₀ p) (m + 1)) =
      periodicExt _ ∘ dyadicDown (L₀ p) m (m + 1) := by
    funext U
    simp only [Function.comp_apply, zStepDown_periodicExt, dyadicDown_succ_left]
  rw [hfun, ← Measure.map_map (periodicExt_continuous _).measurable
    (dyadicDown_continuous (L₀ p) m (m + 1)).measurable]
  congr 1
  rw [← ProbabilityMeasure.toMeasure_map, hcons p m]
  exact (dyadicDown_continuous (L₀ p) m (m + 1)).measurable.aemeasurable

/-- **The infinite-volume continuum family.** One subsequence of volumes converges at every level,
and the limits are consistent under coarsening. -/
theorem infinite_solenoid {L₀ : ℕ → ℕ+}
    (ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m)))
    (hcons : ∀ p m, (ν p (m + 1)).map
      (dyadicDown_continuous (L₀ p) m (m + 1)).measurable.aemeasurable = ν p m) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ρ : ℕ → ProbabilityMeasure (ZConf g),
      (∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (ρ m))) ∧
      (∀ m, (ρ (m + 1)).map zStepDown_continuous.measurable.aemeasurable = ρ m) := by
  obtain ⟨a, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq (fun p => fun m => zMeasure ν p m)
  have hm : ∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (a m)) :=
    fun m => (continuous_apply m).continuousAt.tendsto.comp hlim
  refine ⟨ψ, hψ, a, hm, fun m => ?_⟩
  have hc := (ProbabilityMeasure.continuous_map zStepDown_continuous).continuousAt.tendsto.comp
    (hm (m + 1))
  refine tendsto_nhds_unique hc ?_
  exact (hm m).congr fun k => (zMeasure_step hcons (ψ k) m).symm

section ZReflection

/-- Time reflection of `ℤ⁴` sites. -/
def zReflS (z : ZSite) : ZSite := Function.update z timeAxis (-z timeAxis)

/-- Reflection of `ℤ⁴` links (temporal links reversed). -/
def zReflLink (e : ZSite × Axis) : ZSite × Axis :=
  if e.2 = timeAxis then (zReflS e.1 - Pi.single timeAxis 1, timeAxis) else (zReflS e.1, e.2)

/-- Reflection of `ℤ⁴` configurations. -/
def zReflConf (V : ZConf g) : ZConf g := fun e => orientAxis e.2 (V (zReflLink e))

theorem zReflConf_continuous : Continuous (zReflConf (g := g)) := by
  refine continuous_pi fun e => ?_
  unfold zReflConf orientAxis
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

theorem toSite_zReflS (l : ℕ+) (z : ZSite) : toSite l (zReflS z) = reflS (toSite l z) := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [toSite, zReflS, reflS]
  · simp [toSite, zReflS, reflS, hi]

theorem toSite_sub (l : ℕ+) (z w : ZSite) : toSite l (z - w) = toSite l z - toSite l w := by
  funext i; simp [toSite]

theorem toSite_zReflLink (l : ℕ+) (e : ZSite × Axis) :
    (toSite l (zReflLink e).1, (zReflLink e).2) = reflLinkS (toSite l e.1, e.2) := by
  unfold zReflLink reflLinkS
  split_ifs <;> simp [toSite_sub, toSite_zReflS, toSite_single]

theorem periodicExt_reflConf (l : ℕ+) (U : Configuration g l) :
    periodicExt l (reflConf U) = zReflConf (periodicExt l U) := by
  funext e
  simp only [periodicExt, reflConf, zReflConf]
  have := toSite_zReflLink l e
  have hs : (zReflLink e).2 = e.2 := by unfold zReflLink; split_ifs with h <;> simp [h]
  rw [← this, hs]

/-- `ℤ⁴` links in the closed positive half (spatial at `t ≥ 0`, temporal from `t ≥ 0`). -/
def zPos (e : ZSite × Axis) : Prop := 0 ≤ e.1 timeAxis

/-- Observables depending on finitely many links of the closed positive half. -/
def ZLocal (G : ZConf g → ℂ) : Prop :=
  ∃ S : Finset (ZSite × Axis), (∀ e ∈ S, zPos e) ∧
    ∀ V W : ZConf g, (∀ e ∈ S, V e = W e) → G V = G W

/-- On a large enough torus, a `ZLocal` observable is local to the positive half. -/
theorem zLocal_pzLocal {G : ZConf g → ℂ} {S : Finset (ZSite × Axis)} (hS : ∀ e ∈ S, zPos e)
    (hG : ∀ V W : ZConf g, (∀ e ∈ S, V e = W e) → G V = G W) {l : ℕ+} {h : ℕ}
    (hl : (l : ℕ) = 2 * h) (hbig : ∀ e ∈ S, e.1 timeAxis + 1 < (h : ℤ)) :
    PZLocal h (G ∘ periodicExt l) := by
  intro U V hUV
  refine hG _ _ fun e he => ?_
  simp only [periodicExt]
  apply hUV
  have h0 : 0 ≤ e.1 timeAxis := hS e he
  have h1 := hbig e he
  have ht : siteTime (toSite l e.1) = (e.1 timeAxis).toNat := by
    show (((e.1 timeAxis : ℤ) : ZMod l.val)).val = _
    have hcast : ((e.1 timeAxis : ℤ) : ZMod l.val) = (((e.1 timeAxis).toNat : ℕ) : ZMod l.val) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold PZ linkPosS linkPlaneS
  simp only
  rw [ht]
  by_cases ha : e.2 = timeAxis
  · exact .inl (.inr ⟨ha, by omega⟩)
  · by_cases hz : (e.1 timeAxis).toNat = 0
    · exact .inr ⟨ha, .inl hz⟩
    · exact .inl (.inl ⟨ha, by omega, by omega⟩)

end ZReflection

section ZLimits

variable {L₀ : ℕ → ℕ+} {h₀ : ℕ → ℕ}

/-- **Reflection positivity of the infinite-volume continuum levels.** -/
theorem infinite_reflection_positive
    (hL₀ : ∀ p, (L₀ p : ℕ) = 2 * h₀ p) (hgrow : Tendsto h₀ atTop atTop)
    (ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m)))
    (hpos : ∀ p m (G : Configuration g (dyadicLen (L₀ p) m) → ℂ), Continuous G →
      PZLocal (dyadicHalf (h₀ p) m) G →
      0 ≤ (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂(ν p m : Measure _)).re)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {ρ : ℕ → ProbabilityMeasure (ZConf g)}
    (hlim : ∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (ρ m)))
    (m : ℕ) {G : ZConf g → ℂ} (hG : Continuous G) (hloc : ZLocal G) :
    0 ≤ (∫ V, G V * starRingEnd ℂ (G (zReflConf V)) ∂(ρ m : Measure _)).re := by
  obtain ⟨S, hS, hGS⟩ := hloc
  have hc : Continuous fun V : ZConf g => (G V * starRingEnd ℂ (G (zReflConf V))).re :=
    Complex.continuous_re.comp (hG.mul (Complex.continuous_conj.comp (hG.comp zReflConf_continuous)))
  set Fb : ZConf g →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩
  have hre : ∀ (μ : Measure (ZConf g)) [IsFiniteMeasure μ],
      (∫ V, G V * starRingEnd ℂ (G (zReflConf V)) ∂μ).re = ∫ V, Fb V ∂μ := by
    intro μ _
    have hint : Integrable (fun V => G V * starRingEnd ℂ (G (zReflConf V))) μ :=
      (hG.mul (Complex.continuous_conj.comp (hG.comp zReflConf_continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have := integral_re hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]; rfl
  rw [hre]
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim m)) Fb
  refine ge_of_tendsto hconv ?_
  -- large volumes
  obtain ⟨T, hT⟩ : ∃ T : ℤ, ∀ e ∈ S, e.1 timeAxis ≤ T := by
    refine ⟨∑ e ∈ S, ((e.1 timeAxis).natAbs : ℤ), fun e he => ?_⟩
    calc e.1 timeAxis ≤ ((e.1 timeAxis).natAbs : ℤ) := Int.le_natAbs
      _ ≤ _ := Finset.single_le_sum (f := fun e : ZSite × Axis => ((e.1 timeAxis).natAbs : ℤ))
          (fun _ _ => by positivity) he
  have hev : ∀ᶠ k in atTop, T + 1 < ((dyadicHalf (h₀ (ψ k)) m : ℕ) : ℤ) := by
    have h1 : Tendsto (fun k => h₀ (ψ k)) atTop atTop := hgrow.comp hψ.tendsto_atTop
    filter_upwards [h1.eventually_gt_atTop (T + 1).toNat] with k hk
    have : h₀ (ψ k) ≤ dyadicHalf (h₀ (ψ k)) m := by
      simp only [dyadicHalf]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  filter_upwards [hev] with k hk
  -- the torus observable
  set l := dyadicLen (L₀ (ψ k)) m
  have hl : (l : ℕ) = 2 * dyadicHalf (h₀ (ψ k)) m := dyadicLen_eq (hL₀ (ψ k)) m
  set G' := G ∘ periodicExt l
  have hloc' := zLocal_pzLocal hS hGS hl (fun e he => by have := hT e he; omega)
  have hRP := hpos (ψ k) m G' (hG.comp (periodicExt_continuous l)) hloc'
  have hint : Integrable (fun U => G' U * starRingEnd ℂ (G' (reflConf U))) (ν (ψ k) m : Measure _) :=
    ((hG.comp (periodicExt_continuous l)).mul (Complex.continuous_conj.comp
      ((hG.comp (periodicExt_continuous l)).comp reflConf_continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre' := integral_re hint
  simp only [RCLike.re_to_complex] at hre'
  rw [← hre'] at hRP
  have hmap : (zMeasure ν (ψ k) m : Measure (ZConf g)) =
      (ν (ψ k) m : Measure _).map (periodicExt l) :=
    ProbabilityMeasure.toMeasure_map _ _
  rw [hmap, integral_map (periodicExt_continuous l).measurable.aemeasurable
    Fb.continuous.aestronglyMeasurable]
  refine hRP.trans_eq (integral_congr_ae (Eventually.of_forall fun U => ?_))
  simp only [G', Function.comp_apply, periodicExt_reflConf]
  rfl

end ZLimits
end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.infinite_solenoid
#print axioms Foundations.Substitutions.WilsonTick.infinite_reflection_positive
