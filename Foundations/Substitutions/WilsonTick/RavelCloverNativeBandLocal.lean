import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandCauchy

/-! # Local L¹ limits and agreement on overlaps of test supports -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}

abbrev Patch (d : ℕ) := Points d →₁[volume] ℂ

def LocalRead (F : ℕ → Points d → ℂ) (t : WilsonFamily.SeparatedTest d) (u : Patch d) :=
    TendstoInMeasure volume (fun k x => t x * F k x) atTop u ∧
    Tendsto (fun k => ∫ x, t x * F k x) atTop (𝓝 (∫ x, u x))

theorem read_of_cauchy (h : Resolved g slope m o r H)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (cauchy : ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ L ≥ K₀,
      (∫ x, ‖t x * combine H v K x - t x * combine H v L x‖) < ε) :
    ∃ u : Patch d, LocalRead (combine H v) t u := by
  let f := fun k x => t x * combine H v k x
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

theorem local_read (hs : 0 < slope) (ho : StrictMono o) (h : Resolved g slope m o r H)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (good : ¬ Concentration g slope m o t) :
    ∃ u : Patch d, LocalRead (combine H v) t u := by
  exact read_of_cauchy h v t (level_cauchy hs ho h v t good)

theorem patch_eq {F : ℕ → Points d → ℂ} {t s : WilsonFamily.SeparatedTest d}
    {u v : Patch d} (x : LocalRead F t u) (y : LocalRead F s v) :
    ∀ᵐ a ∂volume, t a * v a = s a * u a := by
  obtain ⟨i,hi,li⟩ := x.1.exists_seq_tendsto_ae
  obtain ⟨j,hj,lj⟩ := (y.1.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [li,lj] with a p q
  apply tendsto_nhds_unique (q.const_mul (t a))
  refine ((p.comp hj.tendsto_atTop).const_mul (s a)).congr fun k => ?_
  exact mul_left_comm _ _ _

theorem outside_patch {F : ℕ → Points d → ℂ} {t : WilsonFamily.SeparatedTest d}
    {u : Patch d} (h : LocalRead F t u) : ∀ᵐ x ∂volume, t x = 0 → u x = 0 := by
  obtain ⟨i,_,lim⟩ := h.1.exists_seq_tendsto_ae
  filter_upwards [lim] with x e hx
  simp only [hx,zero_mul] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
