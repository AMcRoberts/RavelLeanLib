import research.CausalCylinderOrbit

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {d : ℕ}

def channel (u : ℝ) : Letter → ℂ
  | some none => u
  | _ => 1

def relative (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  traceNormalization g slope N / scale g slope N p

theorem factor_smear (hg : g.IsSimple) (hs : 0 < slope) (a : Letters d) :
    ∀ᶠ N in atTop, ∀ p, ∀ t : WilsonFamily.SeparatedTest d,
      full g slope (basis ∘ a) t N p =
      (∏ i, channel (relative g slope N p) (a i)) *
        full g slope (basis ∘ (promote ∘ a)) t N p := by
  obtain ⟨_,_,bd⟩ := scale_bounds hg hs
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  filter_upwards [bd,e] with N b z p t
  have hz := z.2.2.1
  have pos := hz.trans_le (b p).2.2.1
  let C := family g slope
  rw [full_sum,full_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (∏ i, channel (relative g slope N p) (a i))]
  apply congrArg (Recut.testWeights g slope t N p x * ·)
  unfold WilsonFamily.finiteMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rcases a i with _|(_|u)
  · simp [channel,promote]
  · change _ = ((traceNormalization g slope N / scale g slope N p : ℝ) : ℂ) *
      ((factor g slope N p : ℂ) * C.insertion N p (basis (some none)) (x i) U)
    rw [← mul_assoc,← Complex.ofReal_mul,factor,div_mul_div_cancel₀ pos.ne',div_self hz.ne',
      Complex.ofReal_one,one_mul]
  · simp [channel,promote]

theorem joint_limit {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d}
    {H : Points d → ℂ} (h : ReadLimit g slope m o v H t) :
    Tendsto (fun a : ℕ × ℕ => full g slope v t (m a.2) (o a.1))
      CloverSplit.nested (𝓝 (∫ x, t x * H x)) := by
  obtain ⟨_,fit,row,mesh,outer⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  rw [eventually_curry_iff]
  filter_upwards [fit,Metric.tendsto_nhds.mp outer _ (half_pos ep)] with l box close
  filter_upwards [Metric.tendsto_nhds.mp (mesh _ box) _ (half_pos ep)] with j inner
  exact lt_of_le_of_lt (dist_triangle _ (row (o l)) _) ((add_lt_add inner close).trans_eq
    (add_halves ε))

def SameChannel (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (u : ℝ) :=
  ∀ d, ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
    ∀ H J : Points d → ℂ, ReadLimit g slope m o (basis ∘ a) H t →
      ReadLimit g slope m o (basis ∘ (promote ∘ a)) J t →
      (∫ x, t x * H x) = (∏ i, channel u (a i)) * (∫ x, t x * J x)

/-- A single real factor simultaneously identifies all converging words.
The two read limits are on the original mesh and volume orders. -/
theorem shared_channel (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (o : ℕ → ℕ) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, SameChannel g slope m o u := by
  let U := Ultrafilter.of CloverSplit.nested
  have fine : (U : Filter _) ≤ CloverSplit.nested := Ultrafilter.of_le _
  let R := fun a : ℕ × ℕ => relative g slope (m a.2) (o a.1)
  have top := (hm.tendsto_atTop.comp CloverSplit.nested_mesh).mono_left fine
  obtain ⟨_,_,bd⟩ := scale_bounds hg hs
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  obtain ⟨u,mem,lim⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).ultrafilter_le_nhds
    (U.map R) (by
      change Filter.map R (U : Filter _) ≤ 𝓟 _
      rw [le_principal_iff]
      apply eventually_map.mpr
      filter_upwards [top.eventually bd,top.eventually e] with a b h
      have lo := h.2.2.1
      have hi := (b (o a.1)).2.2.1
      exact ⟨div_nonneg lo.le (lo.trans_le hi).le,(div_le_one (lo.trans_le hi)).mpr hi⟩)
  have conv : Tendsto R (U : Filter _) (𝓝 u) := lim
  refine ⟨u,mem,fun d a t H J left right => ?_⟩
  have one (j : Fin d) : Tendsto (fun z => channel (R z) (a j)) (U : Filter _)
      (𝓝 (channel u (a j))) := by
    rcases a j with _|(_|b)
    · exact tendsto_const_nhds
    · exact (Complex.continuous_ofReal.tendsto u).comp conv
    · exact tendsto_const_nhds
  have prod := tendsto_finsetProd Finset.univ fun i _ => one i
  apply tendsto_nhds_unique ((joint_limit left).mono_left fine)
  apply (prod.mul ((joint_limit right).mono_left fine)).congr'
  filter_upwards [top.eventually (factor_smear hg hs a)] with z eq
  exact (eq (o z.1) t).symm


variable (S : Row g slope m o hm F)

def pairDensity (g : GaugeGroup) (P : Points 2 → ℂ) (a : Letters 2) (x : Points 2) : ℂ :=
  if ∀ i, a i = none then P x else bareValue g a

theorem pair_reading (hg : g.IsSimple) (hs : 0 < slope)
    (a : Letters 2) (t : WilsonFamily.SeparatedTest 2)
    (canonical : ∀ i, a i = none ∨ ∃ u, a i = plaq u) :
    ReadLimit g slope m o (basis ∘ a) (pairDensity g S.kernel a) t := by
  by_cases all : ∀ i, a i = none
  · have eq : basis ∘ a = labels 1 := by funext i; rw [Function.comp_apply,all]; rfl
    rw [eq,show pairDensity g S.kernel a = S.kernel from funext fun _ => if_pos all]
    exact S.pair.smeared.2 t
  rw [show pairDensity g S.kernel a = (fun _ => bareValue g a)
      from funext fun _ => if_neg all]
  by_cases plain : ∃ f : Fin 2 → Directions, a = plaq ∘ f
  · rw [bareValue,if_pos plain]
    obtain ⟨f,rfl⟩ := plain
    obtain ⟨fit,row,mesh,outer⟩ := ravel_converges (g := g) hs o S.order 2 f t
    refine ⟨(t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).mul_const _,
      fit,row,fun p box => ?_,outer⟩
    apply ((mesh p box).comp hm.tendsto_atTop).congr
    exact fun j => (bare_smear g slope f t (m j) p).symm
  rw [bareValue,if_neg plain]
  have desc : ![a 0,a 1] = a := by funext i; fin_cases i <;> rfl
  rcases canonical 0 with z|⟨u,h⟩ <;> rcases canonical 1 with o'|⟨w,l⟩
  · exact (all (by intro i; fin_cases i; exact z; exact o')).elim
  · exact mixed_read_zero hg hs hm S.order w t a
      (Or.inr (by rw [← desc,z,l]))
  · exact mixed_read_zero hg hs hm S.order u t a
      (Or.inl (by rw [← desc,h,o']))
  · exact (plain ⟨![u,w],by funext i; fin_cases i; exact h; exact l⟩).elim

def pairEntry (g : GaugeGroup) (P : Points 2 → ℂ) (u : ℝ) (a : Letters 2)
    (x : Points 2) :=
  (∏ i, channel u (placeLetter (a i))) *
    pairDensity g P (promote ∘ (placeLetter ∘ a)) x

theorem pair_identification (hg : g.IsSimple) (hs : 0 < slope)
    {u : ℝ} (same : SameChannel g slope m o u)
    (a : Letters 2) (t : WilsonFamily.SeparatedTest 2) :
    (∫ x, t x * centeredAnswers S.answers 2 a x) =
      ∫ x, t x * pairEntry g S.kernel u a x := by
  have safe (j : Fin 2) : promote ((placeLetter ∘ a) j) ≠ traceLetter := by
    rw [Function.comp_apply]
    rcases a j with _|(_|(_|b)) <;> simp [placeLetter,promote,traceLetter]
  have can (j : Fin 2) : (promote ∘ (placeLetter ∘ a)) j = none ∨
      ∃ v, (promote ∘ (placeLetter ∘ a)) j = plaq v := by
    simp only [Function.comp_apply]
    rcases a j with _|(_|(_|b))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    exact Or.inr ⟨b,rfl⟩
  have h := same 2 (placeLetter ∘ a) t _ _
    ((S.recover 2 _).2 t (tight_quiet (axis_tight hg hs hm S.order _ t safe)))
    (pair_reading S hg hs _ t can)
  simp_rw [pairEntry,mul_left_comm (t _) (∏ i, channel u (placeLetter (a i))),integral_const_mul]
  exact h

theorem all_pairs (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, SameChannel g slope m o u ∧
      ∀ a : Letters 2, ∀ t : WilsonFamily.SeparatedTest 2,
      (∫ x, t x * centeredAnswers S.answers 2 a x) =
        ∫ x, t x * pairEntry g S.kernel u a x := by
  obtain ⟨u,mem,same⟩ := shared_channel hg hs hm o
  exact ⟨u,mem,same,pair_identification S hg hs same⟩


theorem visible_test (vis : S.VisiblePair) :
    ∃ t : WilsonFamily.SeparatedTest 2, (∫ x, t x * S.kernel x) ≠ 0 := by
  obtain ⟨x,y,hx,hy,ne⟩ := vis
  have nz : ∃ z, genericPair z ∧ S.kernel z ≠ 0 := by
    by_cases h : S.kernel x = 0
    · exact ⟨y,hy,fun zero => ne (h.trans zero.symm)⟩
    exact ⟨x,hx,h⟩
  obtain ⟨z,hz,n⟩ := nz
  obtain ⟨r,rp,close⟩ := S.pair.localRead.localized z hz _ (norm_pos_iff.mpr n)
  obtain ⟨w⟩ := PhaseDifference.local_test_exists (CloverNative.separated hz) rp
  refine ⟨w.test,fun zero => ?_⟩
  have h := close r le_rfl w
  rw [CloverNative.average,zero,dist_zero_left] at h
  exact (lt_irrefl _ h)

theorem ratio_converges (hg : g.IsSimple) (hs : 0 < slope)
    {u : ℝ} (same : SameChannel g slope m o u)
    (t : WilsonFamily.SeparatedTest 2) (nz : (∫ x, t x * S.kernel x) ≠ 0) :
    Tendsto (fun z : ℕ × ℕ => relative g slope (m z.2) (o z.1))
      CloverSplit.nested (𝓝 u) := by
  let a : Letters 2 := ![some none,none]
  have safe (i : Fin 2) : promote (a i) ≠ traceLetter := by
    fin_cases i <;> simp [a,promote,traceLetter]
  have left := (S.recover 2 a).2 t (tight_quiet (axis_tight hg hs hm S.order a t safe))
  have right : ReadLimit g slope m o (basis ∘ (promote ∘ a)) S.kernel t := by
    have eq : basis ∘ (promote ∘ a) = labels 1 := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact S.pair.smeared.2 t
  have prod (b : ℝ) : (∏ i, channel b (a i)) = (b:ℂ) := by
    rw [Fin.prod_univ_two]
    exact mul_one _
  have ratio := (joint_limit left).div (joint_limit right) nz
  rw [same 2 a t _ _ left right,prod,mul_div_cancel_right₀ _ nz] at ratio
  have lim := (Complex.continuous_re.tendsto _).comp ratio
  apply lim.congr'
  filter_upwards [(hm.tendsto_atTop.comp CloverSplit.nested_mesh).eventually
    (factor_smear hg hs a),(joint_limit right).eventually_ne nz] with z eq nonzero
  dsimp only [Function.comp_apply,Pi.div_apply] at eq ⊢
  rw [eq _ t,prod,mul_div_cancel_right₀ _ nonzero,Complex.ofReal_re]

theorem unique_visible (hg : g.IsSimple) (hs : 0 < slope) (vis : S.VisiblePair) :
    ∃! u, u ∈ Set.Icc (0:ℝ) 1 ∧ SameChannel g slope m o u := by
  obtain ⟨u,mem,same⟩ := shared_channel hg hs hm o
  obtain ⟨t,nz⟩ := visible_test S vis
  exact ⟨u,⟨mem,same⟩,fun v h => tendsto_nhds_unique
    (ratio_converges S hg hs h.2 t nz) (ratio_converges S hg hs same t nz)⟩

end
end NativePisotInterface.Singular.Past.Wilson.Orbit
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.factor_smear
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.shared_channel
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.pair_identification
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.all_pairs
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.visible_test
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.ratio_converges
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.unique_visible
