import Foundations.Substitutions.WilsonTick.RavelSmearLimits

/-!
# Correlation densities for the ordered Wilson limits

The uniform mixed-moment estimate bounds each limiting functional in L¹.
A positive Gaussian weight places the test space in L². Duality represents
the functional by a measurable density, with the weight divided out.
-/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {k : ℕ}

private def traceEnvelope (x : Points k) : ℂ := Complex.exp (-((‖x‖ : ℂ) ^ 2))

private theorem envelope_two : MemLp (traceEnvelope (k := k)) 2 volume := by
  have c : Continuous (traceEnvelope (k := k)) := by unfold traceEnvelope; fun_prop
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (2 : ℂ)) (by norm_num) 0 (0 : Points k)).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [traceEnvelope, zero_mul, add_zero, Complex.norm_exp]
  rw [← Real.exp_nat_mul]
  congr 1
  simp [pow_two]


private def traceLift (t : WilsonFamily.SeparatedTest k) (x : Points k) : ℂ :=
  t x / traceEnvelope x

private theorem lift_two (t : WilsonFamily.SeparatedTest k) : MemLp (traceLift t) 2 volume := by
  have hc : Continuous (traceLift t) :=
    t.continuous.div (by unfold traceEnvelope; fun_prop) (fun _ => Complex.exp_ne_zero _)
  have hs : HasCompactSupport (traceLift t) := HasCompactSupport.intro t.hasCompactSupport.isCompact
    fun x hx => by
      have he : t x = 0 := by by_contra h; exact hx (subset_tsupport _ h)
      simp [traceLift, he]
  exact hc.memLp_of_hasCompactSupport hs

private def testLift : WilsonFamily.SeparatedTest k →ₗ[ℂ] (Points k →₂[volume] ℂ) where
  toFun t := (lift_two t).toLp _
  map_add' t s := by
    apply Lp.ext
    filter_upwards [(lift_two (t+s)).coeFn_toLp, Lp.coeFn_add ((lift_two t).toLp _) ((lift_two s).toLp _),
      (lift_two t).coeFn_toLp, (lift_two s).coeFn_toLp] with x h₀ h₁ h₂ h₃
    rw [h₀,h₁,Pi.add_apply,h₂,h₃]
    simp [traceLift,add_div]
  map_smul' c t := by
    apply Lp.ext
    filter_upwards [(lift_two (c • t)).coeFn_toLp, Lp.coeFn_smul c ((lift_two t).toLp _),
      (lift_two t).coeFn_toLp] with x h₀ h₁ h₂
    simp only [RingHom.id_apply]
    rw [h₀,h₁,Pi.smul_apply,h₂]
    simp [traceLift, mul_div_assoc]


private theorem testLift_bound (t : WilsonFamily.SeparatedTest k) :
    (∫ x, ‖t x‖) ≤ ‖testLift t‖ * ‖(envelope_two (k := k)).toLp _‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (traceLift t) (ENNReal.ofReal 2) volume by simpa using lift_two t)
    (show MemLp (traceEnvelope (k := k)) (ENNReal.ofReal 2) volume by simpa using envelope_two)
  have eq (x : Points k) : ‖traceLift t x‖ * ‖traceEnvelope x‖ = ‖t x‖ := by
    rw [← norm_mul, traceLift, traceEnvelope, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have norm2 {f : Points k → ℂ} (hf : MemLp f 2 volume) :
      ‖hf.toLp _‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  change _ ≤ ‖(lift_two t).toLp _‖ * _
  rw [norm2, norm2]
  simpa only [eq] using h

/-- An L¹ bound for the smeared hierarchy gives an actual density on the
full configuration space. The positive envelope cancels pointwise. -/
theorem smear_density (F : WilsonFamily.SeparatedTest k →ₗ[ℂ] ℂ)
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ t, ‖F t‖ ≤ (∫ x, ‖t x‖) * K) :
    ∃ G : Points k → ℂ, AEStronglyMeasurable G volume ∧
      ∀ t : WilsonFamily.SeparatedTest k, Integrable (fun x => t x * G x) volume ∧
        F t = ∫ x, t x * G x := by
  let A := testLift (k := k)
  let B := ‖(envelope_two (k := k)).toLp _‖ * K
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
  obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℂ (Points k →₂[volume] ℂ)).surjective L
  let G (x : Points k) := star (u x) / traceEnvelope x
  have hc : Continuous (traceEnvelope (k := k)) := by unfold traceEnvelope; fun_prop
  refine ⟨G, ((Lp.aestronglyMeasurable u).star.aemeasurable.div hc.measurable.aemeasurable).aestronglyMeasurable, fun t => ?_⟩
  have he : (fun x => inner ℂ (u x) ((A t) x)) =ᵐ[volume] fun x => t x * G x := by
    filter_upwards [(lift_two t).coeFn_toLp] with x hx
    change (A t) x = traceLift t x at hx
    rw [hx, RCLike.inner_apply]
    dsimp [traceLift, G]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u (A t)).congr he, ?_⟩
  rw [← matchF t, InnerProductSpace.toDual_apply_apply, L2.inner_def]
  exact integral_congr_ae he


variable {g : GaugeGroup}

private theorem limit_is_linear (C : WilsonFamily g) (order : ℕ → ℕ)
    (v : Fin k → C.Token) (row : WilsonFamily.SeparatedTest k → ℕ → ℂ)
    (z : WilsonFamily.SeparatedTest k → ℂ)
    (suitable : ∀ t : WilsonFamily.SeparatedTest k, ∀ᶠ j in atTop, C.suitable (order j) t)
    (mesh : ∀ t p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (order j)) atTop (𝓝 (z t))) :
    ∃ F : WilsonFamily.SeparatedTest k →ₗ[ℂ] ℂ, ∀ t, F t = z t := by
  have add (s t) : z (s + t) = z s + z t := by
    apply tendsto_nhds_unique (vol (s+t))
    apply ((vol s).add (vol t)).congr'
    filter_upwards [suitable s, suitable t, suitable (s+t)] with j hs ht ha
    exact tendsto_nhds_unique (((mesh s _ hs).add (mesh t _ ht)).congr fun N => by
      simp [WilsonFamily.smear, add_mul, Finset.sum_add_distrib, mul_add]) (mesh _ _ ha)
  have smul (c : ℂ) (t) : z (c • t) = c • z t := by
    apply tendsto_nhds_unique (vol (c • t))
    apply ((vol t).const_smul c).congr'
    filter_upwards [suitable t, suitable (c • t)] with j ht ha
    have eq (N) : c • C.smear N (order j) v t = C.smear N (order j) v (c • t) := by
      have scale (y : Points k) : (c • t) y = c * t y := rfl
      simp only [WilsonFamily.smear, smul_eq_mul, scale, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    exact tendsto_nhds_unique (((mesh t _ ht).const_smul c).congr eq) (mesh _ _ ha)
  exact ⟨⟨⟨z,add⟩,smul⟩,fun _ => rfl⟩

/-- Every test of a given word has one common density in the ordered limit. -/
private theorem word_density {slope : ℝ} (hs : 0 < slope)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (order : ℕ → ℕ)
    (v : Fin k → RavelTraceToken)
    (row : WilsonFamily.SeparatedTest k → ℕ → ℂ)
    (z : WilsonFamily.SeparatedTest k → ℂ)
    (suitable : ∀ t : WilsonFamily.SeparatedTest k, ∀ᶠ j in atTop,
      (actionTraceFamily g slope).suitable (order j) t)
    (mesh : ∀ t p, (actionTraceFamily g slope).suitable p t →
      Tendsto (fun N => (actionTraceFamily g slope).smear (φ N) p v t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (order j)) atTop (𝓝 (z t))) :
    ∃ G : Points k → ℂ, AEStronglyMeasurable G volume ∧
      ∀ t : WilsonFamily.SeparatedTest k, Integrable (fun x => t x * G x) volume ∧
        z t = ∫ x, t x * G x := by
  obtain ⟨F,hF⟩ := limit_is_linear (refineWilsonMesh (actionTraceFamily g slope) φ hφ)
    order v row z suitable mesh vol
  obtain ⟨K,hK,bound⟩ := actionSmear_control (g := g) hs v
  have b (t : WilsonFamily.SeparatedTest k) : ‖F t‖ ≤ (∫ x, ‖t x‖) * K := by
    rw [hF]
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
  obtain ⟨G,hm,h⟩ := smear_density F hK b
  exact ⟨G,hm,fun t => ⟨(h t).1,(hF t).symm.trans (h t).2⟩⟩

/-- Full Wilson convergence for the action-scale trace family, with
measurable densities at every order on the same mesh and volume refinement. -/
theorem actionTraceFamily_converges {slope : ℝ} (hs : 0 < slope) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      let C := refineWilsonMesh (actionTraceFamily g slope) φ hφ
      WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ G : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ,
          C.Converges (p ∘ q) G ∧
          ∀ n (v : Fin n → C.Token), AEStronglyMeasurable (G v) volume ∧
            ∀ t : WilsonFamily.SeparatedTest n, Integrable (fun x => t x * G v x) volume := by
  obtain ⟨φ,hφ,reg,limit⟩ := actionSmear_limits (g := g) hs
  refine ⟨φ,hφ,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,h⟩ := limit p hp
  refine ⟨q,hq,?_⟩
  choose row z mesh vol using fun n v t => (h n v t).2
  choose G hm hd using fun n v => word_density (g := g) hs hφ (p ∘ q) v
    (row n v) (z n v) (fun t => (h n v t).1) (mesh n v) (vol n v)
  refine ⟨fun {n} v => G n v,?_,fun n v => ⟨hm n v,fun t => (hd n v t).1⟩⟩
  intro n v t
  exact ⟨(h n v t).1,row n v t,mesh n v t,(hd n v t).2 ▸ vol n v t⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.smear_density

#print axioms Foundations.Substitutions.WilsonTick.actionTraceFamily_converges
