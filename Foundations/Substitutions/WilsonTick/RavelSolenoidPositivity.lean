import Foundations.Substitutions.WilsonTick.RavelSiteReflection
import Foundations.Substitutions.WilsonTick.RavelWilsonSolenoidSpectrum

/-!
# Reflection positivity of the Wilson solenoid

Site reflection planes line up under dyadic refinement: doubling commutes with `t ↦ -t`, the
fine plane `h_{m+1} = 2 h_m` lies over the coarse plane, and coarsening commutes with the
reflection of configurations (temporal rows are reversed and inverted). So a coarse observable
local to the positive half and the planes is a fine one, the lattice site reflection positivity
applies at every fine level, and it passes to every solenoid limit measure.

* `dyadicStepDown_reflConf`, `dyadicDown_reflConf`: coarsening commutes with reflection.
* `pzLocal_comp_dyadicDown`: locality to the positive half survives coarsening.
* `solenoid_reflection_positive`: reflection positivity of every continuum level `ν m`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

section Lift

variable {L₀ : ℕ+} {m : ℕ}

theorem dyadicLen_succ (L₀ : ℕ+) (m : ℕ) :
    ((dyadicLen L₀ (m + 1) : ℕ+) : ℕ) = 2 * ((dyadicLen L₀ m : ℕ+) : ℕ) := by
  simp [dyadicLen, pow_succ]; ring

theorem dyadicLiftSite_zero : dyadicLiftSite L₀ m (0 : Site (dyadicLen L₀ m)) = 0 := by
  funext i; simp [dyadicLiftSite]

theorem dyadicLiftSite_neg (x : Site (dyadicLen L₀ m)) :
    dyadicLiftSite L₀ m (-x) = -dyadicLiftSite L₀ m x := by
  have := dyadicLiftSite_add L₀ m x (-x)
  rw [add_neg_cancel, dyadicLiftSite_zero] at this
  exact (eq_neg_of_add_eq_zero_right this.symm)

theorem dyadicLiftSite_sub (x y : Site (dyadicLen L₀ m)) :
    dyadicLiftSite L₀ m (x - y) = dyadicLiftSite L₀ m x - dyadicLiftSite L₀ m y := by
  rw [sub_eq_add_neg, dyadicLiftSite_add, dyadicLiftSite_neg, ← sub_eq_add_neg]

theorem dyadicLiftSite_reflS (x : Site (dyadicLen L₀ m)) :
    dyadicLiftSite L₀ m (reflS x) = reflS (dyadicLiftSite L₀ m x) := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi
    rw [reflS_time]
    have := congrFun (dyadicLiftSite_neg x) timeAxis
    simp only [Pi.neg_apply] at this
    rw [← this]
    simp [dyadicLiftSite, reflS_time]
  · simp [dyadicLiftSite, reflS_space _ hi]

theorem dyadicLiftSite_single (hL : 1 < ((dyadicLen L₀ m : ℕ+) : ℕ)) (a : Axis) :
    dyadicLiftSite L₀ m (Pi.single a 1) = Pi.single a 1 + Pi.single a 1 := by
  funext i
  by_cases hi : i = a
  · subst hi
    simp only [dyadicLiftSite, Pi.single_eq_same, Pi.add_apply]
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hL]
    push_cast; ring
  · simp [dyadicLiftSite, Pi.single_apply, hi]

theorem siteTime_dyadicLift (x : Site (dyadicLen L₀ m)) :
    siteTime (dyadicLiftSite L₀ m x) = 2 * siteTime x := by
  have hlt := siteTime_lt x
  have hs := dyadicLen_succ L₀ m
  show (((2 * (x timeAxis).val : ℕ) : ZMod (dyadicLen L₀ (m + 1)).val)).val = 2 * (x timeAxis).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [siteTime] at hlt; omega)]

end Lift

section Commute

variable {L₀ : ℕ+}

theorem dyadicStepDown_reflConf (m : ℕ) (hL : 1 < ((dyadicLen L₀ m : ℕ+) : ℕ))
    (U : Configuration g (dyadicLen L₀ (m + 1))) :
    dyadicStepDown L₀ m (reflConf U) = reflConf (dyadicStepDown L₀ m U) := by
  funext ⟨x, a⟩
  by_cases ha : a = timeAxis
  · subst ha
    simp only [dyadicStepDown, reflConf, orientAxis, reflLinkS, if_true]
    rw [dyadicLiftSite_sub, dyadicLiftSite_reflS, dyadicLiftSite_single hL, reflS_add_time]
    set r := reflS (dyadicLiftSite L₀ m x)
    set e : Site (dyadicLen L₀ (m + 1)) := Pi.single timeAxis 1
    rw [show r - (e + e) + e = r - e by abel, mul_inv_rev, show r - e - e = r - (e + e) by abel]
  · simp only [dyadicStepDown, reflConf, orientAxis, reflLinkS, ha, if_false]
    rw [dyadicLiftSite_reflS, reflS_add_space _ ha]

theorem dyadicDown_reflConf (m : ℕ) (hL : ∀ k, 1 < ((dyadicLen L₀ k : ℕ+) : ℕ)) :
    ∀ M, m ≤ M → ∀ U : Configuration g (dyadicLen L₀ M),
      dyadicDown L₀ m M (reflConf U) = reflConf (dyadicDown L₀ m M U) := by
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
      simp only [dyadicDown, dif_neg hne, Function.comp_apply]
      rw [dyadicStepDown_reflConf M (hL M), ih (by omega)]

end Commute

section Locality

variable {L₀ : ℕ+} {h₀ : ℕ}

/-- The reflection half-length at level `m`. -/
def dyadicHalf (h₀ m : ℕ) : ℕ := 2 ^ m * h₀

theorem dyadicLen_eq (hL₀ : (L₀ : ℕ) = 2 * h₀) (m : ℕ) :
    ((dyadicLen L₀ m : ℕ+) : ℕ) = 2 * dyadicHalf h₀ m := by
  simp only [dyadicLen, dyadicHalf, PNat.mk_coe, hL₀]; ring

/-- Coarsening keeps locality to the positive half and the planes. -/
theorem dyadicStepDown_pz (hL₀ : (L₀ : ℕ) = 2 * h₀) (m : ℕ)
    {U V : Configuration g (dyadicLen L₀ (m + 1))}
    (hUV : ∀ e, PZ (dyadicHalf h₀ (m + 1)) e → U e = V e) :
    ∀ e, PZ (dyadicHalf h₀ m) e → dyadicStepDown L₀ m U e = dyadicStepDown L₀ m V e := by
  rintro ⟨x, a⟩ he
  have hlt := siteTime_lt x
  rw [dyadicLen_eq hL₀] at hlt
  have hh : dyadicHalf h₀ (m + 1) = 2 * dyadicHalf h₀ m := by
    simp only [dyadicHalf, pow_succ]; ring
  have hlen := dyadicLen_eq (L₀ := L₀) hL₀ (m + 1)
  have t1 := siteTime_dyadicLift (L₀ := L₀) x
  have t2 : siteTime (dyadicLiftSite L₀ m x + Pi.single a 1) =
      if a = timeAxis then 2 * siteTime x + 1 else 2 * siteTime x := by
    rw [siteTime_end, t1]
    split_ifs
    · rw [hlen, Nat.mod_eq_of_lt (by omega)]
    · rfl
  simp only [dyadicStepDown]
  unfold PZ linkPosS linkPlaneS at he hUV
  simp only at he
  congr 1
  · apply hUV
    simp only
    rw [t1, hh]
    by_cases ha : a = timeAxis
    · simp only [ha, ne_eq, not_true_eq_false, false_and, true_and, false_or, or_false] at he ⊢
      omega
    · simp only [ha, ne_eq, not_false_eq_true, true_and, false_and, or_false] at he ⊢
      omega
  · apply hUV
    simp only
    rw [t2, hh]
    by_cases ha : a = timeAxis
    · simp only [ha, if_true, ne_eq, not_true_eq_false, false_and, true_and, false_or,
        or_false] at he ⊢
      omega
    · simp only [ha, if_false, ne_eq, not_false_eq_true, true_and, false_and, or_false] at he ⊢
      omega

theorem pzLocal_comp_dyadicDown (hL₀ : (L₀ : ℕ) = 2 * h₀) (m : ℕ) :
    ∀ M, m ≤ M → ∀ G : Configuration g (dyadicLen L₀ m) → ℂ,
      PZLocal (dyadicHalf h₀ m) G → PZLocal (dyadicHalf h₀ M) (G ∘ dyadicDown L₀ m M) := by
  intro M
  induction M with
  | zero =>
    intro hle G hG
    have hm : m = 0 := Nat.eq_zero_of_le_zero hle
    subst hm
    simpa [dyadicDown_self] using hG
  | succ M ih =>
    intro hle G hG
    by_cases heq : m = M + 1
    · subst heq
      simpa [dyadicDown_self] using hG
    · have hne : m ≠ M + 1 := heq
      intro U V hUV
      simp only [Function.comp_apply, dyadicDown, dif_neg hne]
      exact ih (by omega) G hG _ _ (dyadicStepDown_pz hL₀ M hUV)

end Locality

section Limit

variable {L₀ : ℕ+} {h₀ : ℕ}

/-- **Reflection positivity of the Wilson solenoid.** Every continuum level of the dyadic
solenoid is site-reflection positive for continuous observables local to the positive half and
the planes. -/
theorem solenoid_reflection_positive (hL₀ : (L₀ : ℕ) = 2 * h₀) (hh₀ : 0 < h₀) (β : ℕ → ℝ)
    (hβ : ∀ M, 0 ≤ β M) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m))}
    (hlim : ∀ m, Tendsto (fun j => (dyadicWilsonTower g L₀ β).readAt haar (φ j) m) atTop (𝓝 (ν m)))
    (m : ℕ) {G : Configuration g (dyadicLen L₀ m) → ℂ} (hG : Continuous G)
    (hloc : PZLocal (dyadicHalf h₀ m) G) :
    0 ≤ (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂(ν m : Measure _)).re := by
  have hL : ∀ k, 1 < ((dyadicLen L₀ k : ℕ+) : ℕ) := fun k => by
    rw [dyadicLen_eq hL₀]; simp only [dyadicHalf]; have := Nat.one_le_two_pow (n := k); nlinarith
  -- the real part of the integrand is a bounded continuous function
  have hc : Continuous fun U : Configuration g (dyadicLen L₀ m) =>
      (G U * starRingEnd ℂ (G (reflConf U))).re :=
    Complex.continuous_re.comp (hG.mul (Complex.continuous_conj.comp (hG.comp reflConf_continuous)))
  set Fb : Configuration g (dyadicLen L₀ m) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim m)) Fb
  have hre : ∀ (μ : Measure (Configuration g (dyadicLen L₀ m))) [IsFiniteMeasure μ],
      (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂μ).re = ∫ U, Fb U ∂μ := by
    intro μ _
    have hint : Integrable (fun U => G U * starRingEnd ℂ (G (reflConf U))) μ :=
      (hG.mul (Complex.continuous_conj.comp (hG.comp reflConf_continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have := integral_re hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    rfl
  rw [hre]
  refine ge_of_tendsto hconv ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with j hj
  rw [(dyadicWilsonTower g L₀ β).readAt_integral haar (φ j) m Fb]
  -- the fine observable
  set G' := G ∘ dyadicDown L₀ m (φ j)
  have hG' : Continuous G' := hG.comp (dyadicDown_continuous L₀ m (φ j))
  have hloc' := pzLocal_comp_dyadicDown hL₀ m (φ j) hj G hloc
  have hRP := wilson_site_rp_conf (dyadicLen_eq hL₀ (φ j)) (by simp only [dyadicHalf]; positivity)
    (hβ (φ j)) haar hG' hloc'
  have hcomm : ∀ U, G' (reflConf U) = G (reflConf (dyadicDown L₀ m (φ j) U)) := fun U => by
    simp only [G', Function.comp_apply, dyadicDown_reflConf m hL (φ j) hj]
  have hint : Integrable (fun U => G' U * starRingEnd ℂ (G' (reflConf U)))
      (wilsonLaw g (dyadicLen L₀ (φ j)) (β (φ j)) haar) :=
    (hG'.mul (Complex.continuous_conj.comp (hG'.comp reflConf_continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre' := integral_re hint
  simp only [RCLike.re_to_complex] at hre'
  rw [← hre'] at hRP
  refine hRP.trans_eq (integral_congr_ae (Eventually.of_forall fun U => ?_))
  simp only [hcomm]
  rfl

end Limit

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.solenoid_reflection_positive
