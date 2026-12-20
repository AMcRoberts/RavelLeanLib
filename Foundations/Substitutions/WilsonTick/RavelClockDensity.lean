import Foundations.Substitutions.WilsonTick.RavelClockLimits

/-! # The weighted limit as a density on the two-point configuration space -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
open scoped InnerProductSpace
noncomputable section
namespace Clock

private def gaussian (x : Points 2) : ℂ := Complex.exp (-((‖x‖ : ℂ) ^ 2))

private theorem envelope_two : MemLp (gaussian) 2 volume := by
  have c : Continuous (gaussian) := by unfold gaussian; fun_prop
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (2 : ℂ)) (by norm_num) 0 (0 : Points 2)).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [gaussian, zero_mul, add_zero, Complex.norm_exp]
  rw [← Real.exp_nat_mul]
  congr 1
  simp [pow_two]


private def pairLift (t : PairTest) (x : Points 2) : ℂ :=
  t x / gaussian x

private theorem lift_two (t : PairTest) : MemLp (pairLift t) 2 volume := by
  have hc : Continuous (pairLift t) :=
    t.continuous.div (by unfold gaussian; fun_prop) (fun _ => Complex.exp_ne_zero _)
  have hs : HasCompactSupport (pairLift t) := HasCompactSupport.intro t.hasCompactSupport.isCompact
    fun x hx => by
      have he : t x = 0 := by by_contra h; exact hx (subset_tsupport _ h)
      simp [pairLift, he]
  exact hc.memLp_of_hasCompactSupport hs

private def testLift : PairTest →ₗ[ℂ] (Points 2 →₂[volume] ℂ) where
  toFun t := (lift_two t).toLp _
  map_add' t s := by
    apply Lp.ext
    filter_upwards [(lift_two (t+s)).coeFn_toLp, Lp.coeFn_add ((lift_two t).toLp _) ((lift_two s).toLp _),
      (lift_two t).coeFn_toLp, (lift_two s).coeFn_toLp] with x h₀ h₁ h₂ h₃
    rw [h₀,h₁,Pi.add_apply,h₂,h₃]
    simp [pairLift,add_div]
  map_smul' c t := by
    apply Lp.ext
    filter_upwards [(lift_two (c • t)).coeFn_toLp, Lp.coeFn_smul c ((lift_two t).toLp _),
      (lift_two t).coeFn_toLp] with x h₀ h₁ h₂
    simp only [RingHom.id_apply]
    rw [h₀,h₁,Pi.smul_apply,h₂]
    simp [pairLift, mul_div_assoc]


private theorem testLift_bound (t : PairTest) :
    (∫ x, ‖t x‖) ≤ ‖testLift t‖ * ‖(envelope_two).toLp _‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (pairLift t) (ENNReal.ofReal 2) volume by simpa using lift_two t)
    (show MemLp (gaussian) (ENNReal.ofReal 2) volume by simpa using envelope_two)
  have eq (x : Points 2) : ‖pairLift t x‖ * ‖gaussian x‖ = ‖t x‖ := by
    rw [← norm_mul, pairLift, gaussian, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have norm2 {f : Points 2 → ℂ} (hf : MemLp f 2 volume) :
      ‖hf.toLp _‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  change _ ≤ ‖(lift_two t).toLp _‖ * _
  rw [norm2, norm2]
  simpa only [eq] using h

/-- An L¹ bound for the clock-weighted pair functional gives an actual density on the
full configuration space. The positive envelope cancels pointwise. -/
theorem pair_density (F : PairTest →ₗ[ℂ] ℂ)
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ t, ‖F t‖ ≤ (∫ x, ‖t x‖) * K) :
    ∃ G : Points 2 → ℂ, AEStronglyMeasurable G volume ∧
      ∀ t : PairTest, Integrable (fun x => t x * G x) volume ∧
        F t = ∫ x, t x * G x := by
  let A := testLift
  let B := ‖(envelope_two).toLp _‖ * K
  have hb (t) : ‖F t‖ ≤ B * ‖A t‖ := by
    exact (bound t).trans ((mul_le_mul_of_nonneg_right (testLift_bound t) hK).trans_eq
      (by unfold A B; ring))
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have re (y : A.range) : A (R y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hR y)
  let f := (F.comp R).mkContinuous B (fun y => by
    change ‖F (R y)‖ ≤ B * ‖y.val‖
    exact (hb _).trans_eq (by rw [re]))
  obtain ⟨L,hL,_⟩ := exists_extension_norm_eq A.range f
  have matchF (t) : L (A t) = F t := by
    have he : A (R (A.rangeRestrict t) - t) = 0 := by rw [map_sub, re]; exact sub_self _
    have h := hb (R (A.rangeRestrict t) - t)
    rw [he, norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at h
    exact (hL (A.rangeRestrict t)).trans h
  obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℂ (Points 2 →₂[volume] ℂ)).surjective L
  let G (x : Points 2) := star (u x) / gaussian x
  have hc : Continuous (gaussian) := by unfold gaussian; fun_prop
  refine ⟨G, ((Lp.aestronglyMeasurable u).star.aemeasurable.div hc.measurable.aemeasurable).aestronglyMeasurable, fun t => ?_⟩
  have he : (fun x => inner ℂ (u x) ((A t) x)) =ᵐ[volume] fun x => t x * G x := by
    filter_upwards [(lift_two t).coeFn_toLp] with x hx
    change (A t) x = pairLift t x at hx
    rw [hx, RCLike.inner_apply]
    dsimp [pairLift, G]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u (A t)).congr he, ?_⟩
  rw [← matchF t, InnerProductSpace.toDual_apply_apply, L2.inner_def]
  exact integral_congr_ae he



end Clock

variable {g : GaugeGroup} {slope : ℝ}

theorem pairKernel_density (W : PairKernel g slope) (bd : PairBound W)
    {φ o : ℕ → ℕ} (hφ : StrictMono φ) (ho : StrictMono o)
    {row : PairTest → ℕ → ℂ} {z : PairTest → ℂ}
    (mesh : ∀ t p, inBox p t →
      Tendsto (fun N => kernelSmear W (φ N) p t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (o j)) atTop (𝓝 (z t))) :
    ∃ G : Points 2 → ℂ, AEStronglyMeasurable G volume ∧
      ∀ t : PairTest, Integrable (fun x => t x * G x) volume ∧
        z t = ∫ x, t x * G x := by
  have suitable (t : PairTest) := box_eventually t ho
  have add (s t : PairTest) : z (s+t) = z s + z t := by
    apply tendsto_nhds_unique (vol (s+t))
    apply ((vol s).add (vol t)).congr'
    filter_upwards [suitable s,suitable t,suitable (s+t)] with j h1 h2 h3
    exact tendsto_nhds_unique (((mesh s _ h1).add (mesh t _ h2)).congr
      fun N => (kernel_add W (φ N) (o j) s t).symm) (mesh _ _ h3)
  have smul (c : ℂ) (t : PairTest) : z (c • t) = c • z t := by
    apply tendsto_nhds_unique (vol (c • t))
    apply ((vol t).const_smul c).congr'
    filter_upwards [suitable t,suitable (c • t)] with j h1 h2
    exact tendsto_nhds_unique (((mesh t _ h1).const_smul c).congr
      fun N => (kernel_smul W (φ N) (o j) c t).symm) (mesh _ _ h2)
  let F : PairTest →ₗ[ℂ] ℂ := ⟨⟨z,add⟩,smul⟩
  obtain ⟨K,hK,bound⟩ := pairKernel_control W bd
  apply Clock.pair_density F hK
  intro t
  change ‖z t‖ ≤ _
  have e : ‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ = ∫ x, ‖t x‖ := by
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x => norm_nonneg _)]
  rw [← e]
  have cont : Continuous (fun r : ℝ => (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + r) * K) := by fun_prop
  have ht := cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  unfold ContinuousWithinAt at ht
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply le_of_tendsto (vol t).norm
  filter_upwards [suitable t] with j hj
  exact le_of_tendsto (mesh t _ hj).norm
    (hφ.tendsto_atTop.eventually (bound t _ hj ε hε))

theorem clock_density (hg : g.IsSimple) (hs : 0 < slope)
    {φ o : ℕ → ℕ} (hφ : StrictMono φ) (ho : StrictMono o)
    {row : PairTest → ℕ → ℂ} {z : PairTest → ℂ}
    (mesh : ∀ t p, inBox p t →
      Tendsto (fun N => clockSmear g slope (φ N) p t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (o j)) atTop (𝓝 (z t))) :
    ∃ G : Points 2 → ℂ, AEStronglyMeasurable G volume ∧
      ∀ t : PairTest, Integrable (fun x => t x * G x) volume ∧
        z t = ∫ x, t x * G x := by
  exact pairKernel_density (clockKernel g slope) (critical_pair_bound hg hs) hφ ho mesh vol

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clock_density
