import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPanelTransfer

/-! # Recovery of the spectral difference by Wilson interval insertions -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


section
variable {N p A B m o : ℕ → ℕ} {r d : ℕ → ℝ}
variable {G : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {ρ ν : Measure ℝ}

/-- The field normalization stays at the original radius for every insertion. -/
def insertion (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ → ℕ)
    (r d : ℕ → ℝ) (n i : ℕ) :=
  let s := r i*((n:ℝ)+1)
  zoomWeight (r i) / zoomWeight s *
    panelMean g slope (N i) (p i) (A i) (B i) s (d i)

theorem insertion_error (hg : g.IsSimple) (hs : 0 < slope)
    (run : Run g slope N p r) (ge : ∀ i, N i ≤ A i)
    (dp : ∀ i, 0 < d i) (thin : Tendsto d atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => residual g slope N p A B r n i -
        insertion g slope N p A B r d n i) atTop (𝓝 0) := by
  let t := (n:ℝ)+1
  have tp : 0 < t := by unfold t; positivity
  have rp (i) := (run.domain i).1
  have sm := run.small.mul_const t
  rw [zero_mul] at sm
  have wide : Tendsto (fun i => resolution (N i) (r i*t)) atTop atTop := by
    refine (run.wide.atTop_mul_const tp).congr fun i => ?_
    unfold resolution
    ring
  have law := common_smear (p := p) (B := B) hg hs run.fine ge
    (fun i => mul_pos (rp i) tp) sm wide dp thin
  have z : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨run.small,Eventually.of_forall rp⟩
  have e := ((zoom_ratio tp).comp z).mul law
  rw [mul_zero] at e
  refine e.congr' ?_
  filter_upwards [sm.eventually (gt_mem_nhds zero_lt_one)] with i small
  have h := (zoomWeight_pos (mul_pos (rp i) tp) small).ne'
  simp only [Function.comp_apply,pairedRead,residual,profile,insertion,show (n:ℝ)+1=t from rfl,
    mul_comm t (r i)]
  rw [mul_sub,← mul_assoc,div_mul_cancel₀ _ h,mul_sub]

theorem panel_spectrum (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (run : Run g slope N p r)
    (tan : Tangent g slope N p r ν) :
    ∃ u v : ℕ → ℕ, (∀ i, N i < m (u i) ∧ p i < o (v i)) ∧
      Finer g slope G r (m ∘ u) (o ∘ v) ∧
      ∃ μ, LimitMeasure G μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ d : ℕ → ℝ, (∀ i, 0 < d i) → Tendsto d atTop (𝓝 0) →
        (∀ n, Tendsto (insertion g slope N p (m ∘ u) (o ∘ v) r d n ∘ φ) atTop
          (𝓝 (energyRead ν ((n:ℝ)+1) - energyRead μ ((n:ℝ)+1)))) ∧
        (μ = ν ↔ ∀ n, Tendsto (insertion g slope N p (m ∘ u) (o ∘ v) r d n ∘ φ)
          atTop (𝓝 0)) := by
  obtain ⟨u,v,gt,fine,μ,phys,φ,mono,reads,detect⟩ := compare hg hs L R run tan
  refine ⟨u,v,gt,fine,μ,phys,φ,mono,?_⟩
  intro d dp thin
  have err (n) := (insertion_error (A := m ∘ u) (B := o ∘ v) hg hs run
    (fun i => (gt i).1.le) dp thin n).comp mono.tendsto_atTop
  have pass (n) := (reads n).sub (err n)
  simp only [Function.comp_def,sub_sub_cancel,sub_zero] at pass
  refine ⟨pass,?_,?_⟩
  · intro eq n
    simpa only [eq,sub_self,Function.comp_def] using pass n
  intro van
  rcases detect with eq|⟨n,ε,ep,sep⟩
  · exact eq
  have z := (err n).add (van n)
  simp only [Function.comp_def,sub_add_cancel,zero_add] at z
  obtain ⟨i,hi,lo⟩ := (sep.and (z.eventually (Metric.ball_mem_nhds _ ep))).exists
  rw [Real.dist_eq,sub_zero] at lo
  exact False.elim (hi.not_ge lo.le)

end

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.panel_spectrum
