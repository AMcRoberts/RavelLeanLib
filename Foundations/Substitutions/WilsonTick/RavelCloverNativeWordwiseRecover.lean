import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseTail

/-! # Both orders of Wilson convergence from wordwise tail control -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

def level (H : Densities) (v : Letters d) (K : ℕ) := H ⟨d,v,K⟩

def mismatch (g : GaugeGroup) (slope : ℝ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) (K N p : ℕ) :=
  dist (full g slope (basis ∘ v) t N p) (kernelSmear (clip g slope v K) N p (probe t))

def Quiet (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  (∀ p, (family g slope).suitable p t → ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop,
    ∀ᶠ j in atTop, mismatch g slope v t K (m j) p ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ l in atTop, ∀ᶠ j in atTop,
    mismatch g slope v t K (m j) (o l) ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ K ≥ k, ∀ L ≥ k,
    ∀ u : Points d → ℂ, ∀ c : Continuous u, (∀ x, ‖u x‖ ≤ 1) →
      ∀ᶠ l in atTop, ∀ᶠ j in atTop,
        ‖kernelSmear (clip g slope v K) (m j) (o l) (rotate t u c) -
          kernelSmear (clip g slope v L) (m j) (o l) (rotate t u c)‖ ≤ ε)

theorem tight_quiet {v : Letters d} {t : WilsonFamily.SeparatedTest d}
    (h : Tight g slope m o v t) : Quiet g slope m o v t := by
  refine ⟨fun p hp ε ep => ?_,fun ε ep => ?_,fun ε ep => ?_⟩
  · filter_upwards [h.1 p hp ε ep] with K q
    exact q.mono fun _ b => (clip_error _ _ _ _ _ _ _).trans b
  · filter_upwards [h.2 ε ep] with K q
    exact q.mono fun _ b => b.mono fun _ e => (clip_error _ _ _ _ _ _ _).trans e
  obtain ⟨k,bd⟩ := (h.2 ε ep).exists
  exact ⟨k,fun _ hk _ hl u c hu => bd.mono fun _ b => b.mono fun _ e =>
    (clip_compare g slope v t u c hu hk hl _ _).trans e⟩

theorem remove_clip (ho : StrictMono o) (resolved : Recorded g slope m o r H)
    {v : Letters d} {t : WilsonFamily.SeparatedTest d} (small : Quiet g slope m o v t)
    {G : Points d → ℂ} (ig : Integrable (fun x => t x * G x) volume)
    (lim : Tendsto (fun K => ∫ x, t x * level H v K x) atTop (𝓝 (∫ x, t x * G x))) :
    ReadLimit g slope m o (basis ∘ v) G t := by
  have fit : ∀ᶠ a in atTop, (family g slope).suitable (o a) t :=
    (box_eventually (probe t) ho).mono fun a h => (box_iff g slope t _).mpr h
  let R := fun K => r ⟨d,v,K⟩ (probe t)
  have fixed (p) (hp : (family g slope).suitable p t) (K : ℕ) :
      Tendsto (fun j => kernelSmear (clip g slope v K) (m j) p (probe t)) atTop (𝓝 (R K p)) :=
    ((resolved d v K).2 (probe t)).2.1 p ((box_iff g slope t p).mp hp)
  have outer (K : ℕ) :
      Tendsto (fun a => R K (o a)) atTop (𝓝 (∫ x, t x * level H v K x)) :=
    ((resolved d v K).2 (probe t)).2.2
  have rows (p : ℕ) : ∃ z, (family g slope).suitable p t →
      Tendsto (fun j => full g slope (basis ∘ v) t (m j) p) atTop (𝓝 z) := by
    by_cases hp : (family g slope).suitable p t
    · suffices ∃ z, Tendsto (fun j => full g slope (basis ∘ v) t (m j) p) atTop (𝓝 z) from
        this.imp (fun _ h _ => h)
      apply complex_limit_by_approximation
      intro ε ep
      obtain ⟨K,hK⟩ := (small.1 p hp ε ep).exists
      refine ⟨_,(fixed p hp K).cauchySeq,?_⟩
      exact hK
    · exact ⟨0,fun h => (hp h).elim⟩
  choose row hrow using rows
  have bound (p) (hp : (family g slope).suitable p t) (K : ℕ) {ε : ℝ}
      (a : ∀ᶠ j in atTop, mismatch g slope v t K (m j) p ≤ ε) :
      dist (row p) (R K p) ≤ ε := by
    apply le_of_tendsto ((hrow p hp).dist (fixed p hp K))
    exact a
  have close (ε : ℝ) (ep : 0 < ε) : ∀ᶠ K in atTop, ∀ᶠ a in atTop,
      dist (row (o a)) (R K (o a)) ≤ ε := by
    filter_upwards [small.2.1 ε ep] with K h
    filter_upwards [h,fit] with a b f
    exact bound _ f K b
  obtain ⟨z,hz⟩ := complex_limit_by_approximation (fun a => row (o a)) (by
    intro ε ep
    obtain ⟨K,b⟩ := (close ε ep).exists
    exact ⟨_,(outer K).cauchySeq,b⟩)

  have last : Tendsto (fun K => ∫ x, t x * level H v K x) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [close (ε/2) (half_pos ep)] with K h
    rw [dist_comm]
    exact (le_of_tendsto (hz.dist (outer K)) h).trans_lt (half_lt_self ep)


  rw [tendsto_nhds_unique last lim] at hz
  exact ⟨ig,fit,row,hrow,hz⟩

private theorem read_cauchy (h : Recorded g slope m o r H)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (cauchy : ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ L ≥ K₀,
      (∫ x, ‖t x * level H v K x - t x * level H v L x‖) < ε) :
    ∃ u : Patch d, LocalRead (level H v) t u := by
  let f := fun k x => t x * level H v k x
  have hi (k) : Integrable (f k) volume := ((h d v k).2 (probe t)).1
  let A := fun k => (hi k).toL1 (f k)
  have cau : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε ep
    obtain ⟨k,hk⟩ := cauchy ε ep
    refine ⟨k,fun i ij j jj => ?_⟩
    rw [dist_eq_norm]
    have p := (hi i).sub (hi j)
    change ‖p.toL1 _‖ < ε
    rw [Integrable.norm_toL1_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm p.aestronglyMeasurable]
    exact hk i ij j jj
  obtain ⟨u,lim⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨u,(tendstoInMeasure_of_tendsto_Lp lim).congr_left (fun i => (hi i).coeFn_toL1),?_⟩
  have z : Tendsto (fun n => ∫ x, A n x) atTop (𝓝 (∫ x, u x)) :=
    continuous_integral.continuousAt.tendsto.comp lim
  exact z.congr fun i => integral_congr_ae (hi i).coeFn_toL1


theorem local_quiet (ho : StrictMono o) (h : Recorded g slope m o r H)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) (small : Quiet g slope m o v t) :
    ∃ u : Patch d, LocalRead (level H v) t u := by
  apply read_cauchy h v t
  intro ε ep
  obtain ⟨k,bd⟩ := small.2.2 (ε/2) (half_pos ep)
  refine ⟨k,fun K hk L hl => lt_of_le_of_lt ?_ (half_lt_self ep)⟩
  have base (j : ℕ) : Integrable (fun x => t x * level H v j x) volume :=
    ((h d v j).2 (probe t)).1
  apply continuous_phase_bound ((base K).sub (base L))
  intro u c hu
  let w := rotate t u c
  have lim (k : ℕ) := ((h d v k).2 w).2
  have eq : (fun x => u x * ((fun x => t x * level H v K x) -
      (fun x => t x * level H v L x)) x) =
      (fun x => w x * level H v K x - w x * level H v L x) := by
    funext x
    simp only [Pi.sub_apply,mul_sub,← mul_assoc]
    rfl
  rw [eq]
  unfold level
  rw [integral_sub ((h d v K).2 w).1 ((h d v L).2 w).1]
  apply le_of_tendsto (((lim K).2.sub (lim L).2).norm)
  filter_upwards [bd K hk L hl u c hu,box_eventually w ho] with a ha ok
  apply le_of_tendsto (((lim K).1 _ ok).sub ((lim L).1 _ ok)).norm
  exact ha

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
