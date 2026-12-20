import Foundations.Substitutions.WilsonTick.RavelTraceSmear
import Foundations.Substitutions.WilsonTick.RavelTraceThermalBounds

/-! # Common mesh and volume limits for smeared Wilson moments -/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory Filter Topology
noncomputable section

variable {g : GaugeGroup}

def actionTraceScale (slope : ℝ) (N : ℕ) := slope * Real.log ((N : ℝ) + 2) / 2

def actionTraceFamily (g : GaugeGroup) (slope : ℝ) :=
  ravelTraceWilsonFamily g slope (actionTraceScale slope)

theorem actionMoment_bound {slope : ℝ} (hs : 0 < slope)
    {k : ℕ} (v : Fin k → RavelTraceToken) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ p x,
      ‖(actionTraceFamily g slope).finiteMoment N p v x‖ ≤ K := by
  obtain ⟨K,bound⟩ := ravel_mixed_trace_moments g slope
  refine ⟨(∏ i, traceTokenScale g 2 1 (v i)) * K k, ?_⟩
  have hmesh : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hcoupling : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hmesh).const_mul_atTop hs
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, Function.comp_apply] using (hsmall.comp hmesh).const_mul slope
  filter_upwards [hcoupling.eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds zero_lt_one)] with
    N hN hr p x
  have hβ : slope * Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 2 :=
    (div_le_one (by positivity)).1 hr.le
  let C := ravelWilsonFamily g slope
  have hlen : (N : ℝ) + 2 ≤ ((ravelLattice g slope N p).val : ℝ) := by
    change (N : ℝ) + 2 ≤ ((C.period p * C.denominator N).val : ℝ)
    have hcp : 1 ≤ (C.period p).val := (C.period p).pos
    have hdn : (C.denominator N).val = N + 2 := rfl
    rw [PNat.mul_coe, hdn]
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (N + 2)) hcp
  have scale (w : RavelTraceToken) :
      traceTokenScale g ((ravelWilsonFamily g slope).beta N p) (actionTraceScale slope N) w =
        traceTokenScale g 2 1 w := by
    cases w with
    | trace c =>
      have h : 0 < slope * Real.log ((N : ℝ) + 2) / 2 := by linarith
      simp [traceTokenScale, actionTraceScale, ravelWilsonFamily, abs_of_pos h, div_self h.ne']
    | _ => rfl
  have b := bound (actionTraceScale slope) N p hN (hβ.trans hlen) k v x
  simp_rw [scale] at b
  exact b


theorem actionSmear_control {slope : ℝ} (hs : 0 < slope)
    {k : ℕ} (v : Fin k → RavelTraceToken) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : WilsonFamily.SeparatedTest k) (p : ℕ),
      (actionTraceFamily g slope).suitable p t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ‖(actionTraceFamily g slope).smear N p v t‖ ≤
        (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + ε) * K := by
  obtain ⟨K,hK⟩ := actionMoment_bound (g := g) hs v
  refine ⟨|K|, abs_nonneg _, fun t p hp ε hε => ?_⟩
  let c := ‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + ε
  let P : ℕ+ := ⟨2*p + 2, by omega⟩
  let C := actionTraceFamily g slope
  have htc : Continuous t := t.continuous
  have hsupp : ∀ x, ((‖t x‖ : ℝ) : ℂ) ≠ 0 → ∀ i a,
      -((P : ℝ) / 2) < x i a ∧ x i a < (P : ℝ) / 2 := fun x hx =>
    hp (subset_tsupport _ (show t x ≠ 0 by intro h; apply hx; simp [h]))
  let B (N : ℕ) := (C.mesh N : ℂ) ^ (4*k) * ∑ x : Fin k → Site (C.period p * C.denominator N),
    ((‖t (WithLp.toLp 2 fun i => C.place N p (x i))‖ : ℝ) : ℂ)
  have hB : Tendsto B atTop (𝓝 (∫ x, ((‖t x‖ : ℝ) : ℂ))) := by
    have a := (riemann_tendsto P (fun x => ((‖t x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp htc.norm) hsupp).comp (tendsto_add_atTop_nat 1)
    simp only [Complex.ofReal_pow] at a
    exact a
  filter_upwards [hK, hB.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hN hb
  let f (x : Fin k → Site (C.period p * C.denominator N)) :=
    t (WithLp.toLp 2 fun i => C.place N p (x i))
  have e : ‖B N‖ = ‖(C.mesh N : ℂ) ^ (4*k)‖ * ∑ x, ‖f x‖ := by
    unfold B f
    rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  change ‖(C.mesh N : ℂ) ^ (4*k) * ∑ x, f x * C.finiteMoment N p v x‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖(C.mesh N : ℂ) ^ (4*k)‖ * ∑ x, ‖f x‖ * |K| := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hN p x).trans (le_abs_self _)) (norm_nonneg _)
    _ = ‖B N‖ * |K| := by rw [e, ← Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb.le (abs_nonneg K)


/-- The limiting bound uses the test integral and has no volume factor. -/
theorem actionSmear_bound {slope : ℝ} (hs : 0 < slope)
    {k : ℕ} (v : Fin k → RavelTraceToken) (t : WilsonFamily.SeparatedTest k) :
    ∃ K : ℝ, ∀ p, (actionTraceFamily g slope).suitable p t →
      ∀ᶠ N : ℕ in atTop, ‖(actionTraceFamily g slope).smear N p v t‖ ≤ K := by
  obtain ⟨K,_,bound⟩ := actionSmear_control (g := g) hs v
  exact ⟨_,fun p hp => bound t p hp 1 zero_lt_one⟩

theorem common_complex_subsequence {ι : Type*} [Countable ι] (A : ℕ → ι → ℂ)
    (bound : ∀ i, ∃ K : ℝ, ∀ᶠ n in atTop, ‖A n i‖ ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : ι → ℂ, ∀ i,
      Tendsto (fun n => A (φ n) i) atTop (𝓝 (b i)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have each (i : ι) : ∃ z : ℂ, Tendsto (fun n => A n i) (U : Filter ℕ) (𝓝 z) := by
    obtain ⟨K,hK⟩ := bound i
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) K).ultrafilter_le_nhds
      (U.map (fun n => A n i)) (by
        change Filter.map (fun n => A n i) (U : Filter ℕ) ≤ 𝓟 (Metric.closedBall 0 K)
        rw [le_principal_iff]
        exact eventually_map.mpr (hu (hK.mono fun n hn => by simpa using hn)))
    exact ⟨z,hz⟩
  choose b hb using each
  have h : Tendsto A (U : Filter ℕ) (𝓝 b) := tendsto_pi_nhds.mpr hb
  have ne : NeBot (𝓝 b ⊓ Filter.map A atTop) :=
    Filter.neBot_of_le (le_inf h (Filter.map_mono hu))
  obtain ⟨φ,hφ,lim⟩ := Filter.subseq_tendsto_of_neBot ne
  exact ⟨φ,hφ,b,fun i => tendsto_pi_nhds.mp lim i⟩

/-- One regular family for any prescribed countable collection of smeared
observables of arbitrary orders. Each suitable volume has a full mesh limit
in that family. Only the subsequent volume refinement can depend on the order. -/
theorem actionSmear_common_limits {ι : Type*} [Countable ι] {slope : ℝ} (hs : 0 < slope)
    (k : ι → ℕ) (v : ∀ i, Fin (k i) → RavelTraceToken)
    (t : ∀ i, WilsonFamily.SeparatedTest (k i)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      let C := refineWilsonMesh (actionTraceFamily g slope) φ hφ
      WilsonRegularity C ∧ ∃ row : ι → ℕ → ℂ,
        (∀ i p, C.suitable p (t i) →
          Tendsto (fun N => C.smear N p (v i) (t i)) atTop (𝓝 (row i p))) ∧
        ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ L : ι → ℂ,
          ∀ i, Tendsto (fun j => row i (p (q j))) atTop (𝓝 (L i)) := by
  classical
  let C := actionTraceFamily g slope
  choose K hK using fun i => actionSmear_bound (g := g) hs (v i) (t i)
  let A (N : ℕ) (a : ι × ℕ) : ℂ := if C.suitable a.2 (t a.1) then
    C.smear N a.2 (v a.1) (t a.1) else 0
  have hA (a : ι × ℕ) : ∀ᶠ N in atTop, ‖A N a‖ ≤ |K a.1| := by
    by_cases h : C.suitable a.2 (t a.1)
    · filter_upwards [hK a.1 a.2 h] with N hn
      simpa only [A, if_pos h] using hn.trans (le_abs_self _)
    · simp [A,h]
  obtain ⟨φ,hφ,b,hb⟩ := common_complex_subsequence A (fun a => ⟨_, hA a⟩)
  refine ⟨φ,hφ,refineWilsonMesh_regular (ravelTraceWilsonFamily_regular hs _) hφ,
    fun i p => b (i,p), ?_, ?_⟩
  · intro i p hp
    have h : C.suitable p (t i) := hp
    exact (hb (i,p)).congr fun n => if_pos h
  · intro p hp
    apply common_complex_subsequence (fun j i => b (i,p j))
    intro i
    refine ⟨|K i|, Eventually.of_forall fun j => ?_⟩
    exact le_of_tendsto (hb (i,p j)).norm (hφ.tendsto_atTop.eventually (hA (i,p j)))


private def testL1 {k : ℕ} (t : WilsonFamily.SeparatedTest k) : Points k →₁[volume] ℂ :=
  (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).toL1 t

private theorem testL1_dist {k : ℕ} (s t : WilsonFamily.SeparatedTest k) :
    dist (testL1 s) (testL1 t) = ‖∫ x, ((‖(s-t) x‖ : ℝ) : ℂ)‖ := by
  have hi : Integrable (fun x => s x - t x) volume :=
    (s.continuous.sub t.continuous).integrable_of_hasCompactSupport
      (s.hasCompactSupport.sub t.hasCompactSupport)
  rw [dist_eq_norm, integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  change ‖hi.toL1 _‖ = ∫ x, ‖s x - t x‖
  rw [Integrable.norm_toL1_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]

private theorem dense_suitable (C : WilsonFamily g) (k p : ℕ) :
    ∃ S : Set (WilsonFamily.SeparatedTest k), S.Countable ∧
      ∀ t : WilsonFamily.SeparatedTest k, C.suitable p t → ∀ δ : ℝ, 0 < δ →
        ∃ s ∈ S, C.suitable p s ∧ dist (testL1 t) (testL1 s) < δ := by
  classical
  let T := {t : WilsonFamily.SeparatedTest k // C.suitable p t}
  let f (t : T) := testL1 t.val
  have : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : MeasurableSpace.CountablyGenerated (Points k) := BorelSpace.countablyGenerated
  have : SigmaFinite (volume : Measure (Points k)) := by infer_instance
  have : MeasureTheory.IsSeparable (volume : Measure (Points k)) :=
    isSeparable_of_sigmaFinite _
  have : SecondCountableTopology (Points k →₁[volume] ℂ) := Lp.SecondCountableTopology
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Set.range f)
  choose pick hpick using fun y : Set.range f => y.property
  refine ⟨(fun y => (pick y).val) '' D, hD.image _, fun t ht δ hδ => ?_⟩
  obtain ⟨y,hyδ,hy⟩ := Metric.dense_iff.mp hd ⟨f ⟨t,ht⟩,Set.mem_range_self _⟩ δ hδ
  refine ⟨(pick y).val, ⟨y,hy,rfl⟩,(pick y).property,?_⟩
  change dist (f ⟨t,ht⟩) (f (pick y)) < δ
  rw [hpick]
  exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp hyδ)

theorem complex_limit_by_approximation (a : ℕ → ℂ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ → ℂ, CauchySeq b ∧
      ∀ᶠ n in atTop, dist (a n) (b n) ≤ ε) :
    ∃ z, Tendsto a atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨b,hb,h⟩ := approx (ε/4) (by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp hb (ε/2) (by positivity)
  refine ⟨max n m,fun i hi j hj => ?_⟩
  have h₁ := hn i (by omega)
  have h₂ := hn j (by omega)
  have h₃ := hm i (by omega) j (by omega)
  linarith [dist_triangle (a i) (b i) (b j), dist_triangle (a i) (a j) (b j),
    dist_triangle (a i) (b j) (a j), dist_comm (a j) (b j)]

private theorem actionSmear_close {slope : ℝ} (hs : 0 < slope)
    {k : ℕ} (v : Fin k → RavelTraceToken) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t s : WilsonFamily.SeparatedTest k), dist (testL1 t) (testL1 s) < δ →
      ∀ p, (actionTraceFamily g slope).suitable p t → (actionTraceFamily g slope).suitable p s →
        ∀ᶠ N in atTop, dist ((actionTraceFamily g slope).smear N p v t)
          ((actionTraceFamily g slope).smear N p v s) ≤ ε := by
  obtain ⟨K,hK,bound⟩ := actionSmear_control (g := g) hs v
  let δ := ε / (2 * (K + 1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun t s hts p ht hs => ?_⟩
  have hsub : (actionTraceFamily g slope).suitable p (t-s) := by
    intro x hx
    have h : x ∈ tsupport (fun x => t x - s x) := hx
    rcases tsupport_sub t s h with h | h
    · exact ht h
    · exact hs h
  filter_upwards [bound (t-s) p hsub δ hd] with N hn
  rw [dist_eq_norm]
  have e : (actionTraceFamily g slope).smear N p v t -
      (actionTraceFamily g slope).smear N p v s = (actionTraceFamily g slope).smear N p v (t-s) := by
    simp [WilsonFamily.smear, sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [e]
  apply hn.trans
  rw [← testL1_dist]
  have hprod : δ * (2 * (K+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith


private theorem actionSuitable {slope : ℝ} (hs : 0 < slope) {k : ℕ}
    (t : WilsonFamily.SeparatedTest k) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∀ᶠ j in atTop, (actionTraceFamily g slope).suitable (p j) t :=
  (ravel_converges (g := g) hs p hp k (fun _ => ⟨(0,1),by decide⟩) t).1

/-- One mesh and one volume refinement work for all separated test functions
simultaneously, including tests outside the dense family used for extraction. -/
theorem actionSmear_all_tests {ι : Type*} [Countable ι] {slope : ℝ} (hs : 0 < slope)
    (k : ι → ℕ) (v : ∀ i, Fin (k i) → RavelTraceToken) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      let C := refineWilsonMesh (actionTraceFamily g slope) φ hφ
      WilsonRegularity C ∧ ∃ row : ∀ i, WilsonFamily.SeparatedTest (k i) → ℕ → ℂ,
        (∀ i t p, C.suitable p t →
          Tendsto (fun N => C.smear N p (v i) t) atTop (𝓝 (row i t p))) ∧
        ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
          ∀ i t, ∃ z, Tendsto (fun j => row i t (p (q j))) atTop (𝓝 z) := by
  classical
  let C := actionTraceFamily g slope
  choose S hS hd using fun i p => dense_suitable C (k i) p
  have (i : ι) (p : ℕ) : Countable (S i p) := (hS i p).to_subtype
  let J := Σ i : ι, Σ p : ℕ, S i p
  obtain ⟨φ,hφ,reg,r,m,vol⟩ := actionSmear_common_limits (g := g) hs
    (fun a : J => k a.1) (fun a => v a.1) (fun a => a.2.2.val)
  have existsRow (i : ι) (t : WilsonFamily.SeparatedTest (k i)) (p : ℕ) :
      ∃ z : ℂ, C.suitable p t →
        Tendsto (fun n => C.smear (φ n) p (v i) t) atTop (𝓝 z) := by
    by_cases ht : C.suitable p t
    · suffices ∃ z, Tendsto (fun n => C.smear (φ n) p (v i) t) atTop (𝓝 z) by
        exact this.imp fun _ h _ => h
      apply complex_limit_by_approximation
      intro ε hε
      obtain ⟨δ,hδ,hclose⟩ := actionSmear_close (g := g) hs (v i) hε
      obtain ⟨s,hmem,hsp,hst⟩ := hd i p t ht δ hδ
      refine ⟨fun n => C.smear (φ n) p (v i) s, ?_,
        hφ.tendsto_atTop.eventually (hclose t s hst p ht hsp)⟩
      exact (m ⟨i,p,s,hmem⟩ p hsp).cauchySeq
    · exact ⟨0,fun h => (ht h).elim⟩
  choose row hrow using existsRow
  refine ⟨φ,hφ,reg,row,hrow,fun p hp => ?_⟩
  obtain ⟨q,hq,L,hL⟩ := vol p hp
  refine ⟨q,hq,fun i t => ?_⟩
  apply complex_limit_by_approximation
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := actionSmear_close (g := g) hs (v i) hε
  obtain ⟨p₀,h₀⟩ := (actionSuitable (g := g) hs t strictMono_id).exists
  obtain ⟨s,hmem,_,hst⟩ := hd i p₀ t h₀ δ hδ
  let b : J := ⟨i,p₀,s,hmem⟩
  refine ⟨fun j => r b (p (q j)), (hL b).cauchySeq, ?_⟩
  filter_upwards [actionSuitable (g := g) hs t (hp.comp hq),
    actionSuitable (g := g) hs s (hp.comp hq)] with j ht hsp
  have lm : Tendsto (fun n => C.smear (φ n) (p (q j)) (v i) s) atTop
      (𝓝 (r b (p (q j)))) := m b _ hsp
  exact le_of_tendsto ((hrow i t _ ht).dist lm)
    (hφ.tendsto_atTop.eventually (hclose t s hst _ ht hsp))


/-- Six plaquette directions and the centered trace span the insertion values
at every mesh. Zero tags may belong to any degree. -/
def traceBasis : Option Directions → RavelTraceToken
  | none => .trace 1
  | some d => .plaquette (fun e => if e = d then 1 else 0)

def traceCoefficient : RavelTraceToken → Option Directions → ℂ
  | .trace c, none => c
  | .plaquette c, some d => c d
  | _, _ => 0

private theorem trace_basis_expansion (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ) (v : RavelTraceToken)
    (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) :
    (ravelTraceWilsonFamily g slope Z).insertion N p v x U =
      ∑ d, traceCoefficient v d *
        (ravelTraceWilsonFamily g slope Z).insertion N p (traceBasis d) x U := by
  rw [Fintype.sum_option]
  cases v <;> simp [traceCoefficient, traceBasis, ravelTraceWilsonFamily]

def traceWordCoefficient {n : ℕ} (v : Fin n → RavelTraceToken)
    (a : Fin n → Option Directions) : ℂ :=
  ∏ i, traceCoefficient (v i) (a i)

/-- An exact change of basis under the original Wilson integral. -/
theorem trace_moment_expansion {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ)
    (N p : ℕ) {n : ℕ} (v : Fin n → RavelTraceToken)
    (x : Fin n → Site (ravelLattice g slope N p)) :
    let C := ravelTraceWilsonFamily g slope Z
    C.finiteMoment N p v x =
      ∑ a : Fin n → Option Directions, traceWordCoefficient v a *
        C.finiteMoment N p (traceBasis ∘ a) x := by
  let C := ravelTraceWilsonFamily g slope Z
  have : IsProbabilityMeasure C.haar := C.probability
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let F (a : Fin n → Option Directions) (U : Configuration g (ravelLattice g slope N p)) :=
    ∏ i, C.insertion N p (traceBasis (a i)) (x i) U
  have h (a) : Integrable (fun U => traceWordCoefficient v a * F a U) μ := by
    have hc : Continuous (F a) := continuous_finsetProd _ fun i _ =>
      (ravelTraceWilsonFamily_regular hs Z).continuous N p (traceBasis (a i)) (x i)
    exact (hc.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (U : Configuration g (ravelLattice g slope N p)) :
      ∏ i, C.insertion N p (v i) (x i) U = ∑ a, traceWordCoefficient v a * F a U := by
    calc
      _ = ∏ i, ∑ d, traceCoefficient (v i) d * C.insertion N p (traceBasis d) (x i) U :=
        Finset.prod_congr rfl fun i _ => trace_basis_expansion slope Z N p (v i) (x i) U
      _ = _ := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib
  change (∫ U, ∏ i, C.insertion N p (v i) (x i) U ∂μ) = _
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => h a]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _


theorem trace_smear_expansion {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ)
    (N p : ℕ) {n : ℕ} (v : Fin n → RavelTraceToken) (t : WilsonFamily.SeparatedTest n) :
    let C := ravelTraceWilsonFamily g slope Z
    C.smear N p v t =
      ∑ a : Fin n → Option Directions, traceWordCoefficient v a *
        C.smear N p (traceBasis ∘ a) t := by
  let C := ravelTraceWilsonFamily g slope Z
  let X := Fin n → Site (ravelLattice g slope N p)
  let w (x : X) := (C.mesh N : ℂ) ^ (4*n) * t (WithLp.toLp 2 fun i => C.place N p (x i))
  have e (u : Fin n → RavelTraceToken) :
      C.smear N p u t = ∑ x : X, w x * C.finiteMoment N p u x := by
    unfold WilsonFamily.smear
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  let c := traceWordCoefficient v
  let M (a : Fin n → Option Directions) (x : X) := C.finiteMoment N p (traceBasis ∘ a) x
  calc
    _ = ∑ x : X, w x * C.finiteMoment N p v x := e v
    _ = ∑ x : X, ∑ a, c a * (w x * M a x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have ex : C.finiteMoment N p v x = ∑ a, c a * M a x := trace_moment_expansion hs Z N p v x
      exact (congrArg (w x * ·) ex).trans ((Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _))
    _ = ∑ a, ∑ x : X, c a * (w x * M a x) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (Finset.mul_sum _ _ _).symm.trans (congrArg (c a * ·) (e (traceBasis ∘ a)).symm)

/-- The Wilson family is fixed before every choice of volume order.
The resulting complex numbers are limits of actual smears at every order. -/
theorem actionSmear_limits {slope : ℝ} (hs : 0 < slope) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      let C := refineWilsonMesh (actionTraceFamily g slope) φ hφ
      WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ n (v : Fin n → RavelTraceToken) (t : WilsonFamily.SeparatedTest n),
          (∀ᶠ j : ℕ in atTop, C.suitable (p (q j)) t) ∧
          ∃ (row : ℕ → ℂ) (z : ℂ),
            (∀ l, C.suitable l t → Tendsto (fun N => C.smear N l v t) atTop (𝓝 (row l))) ∧
            Tendsto (fun j => row (p (q j))) atTop (𝓝 z) := by
  classical
  let J := Σ n : ℕ, Fin n → Option Directions
  obtain ⟨φ,hφ,reg,row,mesh,vol⟩ := actionSmear_all_tests (g := g) hs
    (fun i : J => i.1) (fun i => traceBasis ∘ i.2)
  refine ⟨φ,hφ,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,lim⟩ := vol p hp
  refine ⟨q,hq,fun n v t => ⟨actionSuitable (g := g) hs t (hp.comp hq),?_⟩⟩
  choose L hL using fun a : Fin n → Option Directions => lim ⟨n,a⟩ t
  refine ⟨fun l => ∑ a, traceWordCoefficient v a * row ⟨n,a⟩ t l,
    ∑ a, traceWordCoefficient v a * L a, fun l hl => ?_, ?_⟩
  · have h := tendsto_finsetSum Finset.univ fun a _ =>
      (mesh ⟨n,a⟩ t l hl).const_mul (traceWordCoefficient v a)
    exact h.congr fun N => (trace_smear_expansion (g := g) hs (actionTraceScale slope)
      (φ N) l v t).symm
  · exact tendsto_finsetSum Finset.univ fun a _ => (hL a).const_mul (traceWordCoefficient v a)

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.actionSmear_common_limits

#print axioms Foundations.Substitutions.WilsonTick.actionSmear_all_tests

#print axioms Foundations.Substitutions.WilsonTick.actionSmear_limits
