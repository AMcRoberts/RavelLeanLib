import Foundations.Substitutions.WilsonTick.RavelCloverNativeSparseCost

/-! # Removing geometrically sparse terms before taking mesh limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


variable {N p b R d : ℕ} {s : ℝ}

abbrev Coefficients (g : GaugeGroup) (slope : ℝ) (d : ℕ) :=
  ∀ N p : ℕ, Sites g slope N p d → ℂ

def testWeights (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest d) :
    Coefficients g slope d := fun N p x =>
  ((family g slope).mesh N : ℂ)^(4*d) *
    t (WithLp.toLp 2 fun i => (family g slope).place N p (x i))

def response (g : GaugeGroup) (slope : ℝ) (w : Coefficients g slope d) (N p : ℕ) :=
  ∑ x, w N p x * moment g slope N p x

theorem original_response (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest d)
    (N p : ℕ) :
    (family g slope).smear N p (fun _ => Sum.inr 1) t =
      response g slope (testWeights g slope t) N p := by
  unfold WilsonFamily.smear response testWeights moment
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  rfl

def Sparse (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (n b R : ℕ) (s : ℝ) (w : Coefficients g slope d) :=
  (∀ᶠ a in nested, ∀ x, w (m a.2) (o a.1) x ≠ 0 →
    CutAt g slope (m a.2) (o a.1) n b R s x) ∧
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ a in atTop, Tendsto (fun k =>
    (∑ x, ‖w (m k) (o a) x‖)^r * ((m k:ℝ)+2)) atTop (𝓝 0)

theorem sparse_response (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (sm : s < 1) (n b R : ℕ) :
    WidthLoss g slope m o n R s ∨ WidthLoss g slope m o b R s ∨
    ∀ d, ∀ w : Coefficients g slope d, Sparse g slope m o n b R s w →
      ∀ᶠ a in atTop, Tendsto (fun k => ∑ x, ‖w (m k) (o a) x *
        moment g slope (m k) (o a) x‖) atTop (𝓝 0) := by
  rcases placed_moments hg hs L sp sm n b R with bad|bad|ok
  · exact .inl bad
  · exact .inr (.inl bad)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine .inr (.inr ?_)
  rintro d w ⟨geom,r,rp,small⟩
  have bd := ((ok r).and geom).and (far.eventually env)
  rw [eventually_curry_iff] at bd
  filter_upwards [bd,small] with a both lim
  apply sparse_zero (r := r) (fun _ => by positivity) _ lim
  filter_upwards [both] with k h
  apply sum_power _ _ rp
  intro x hx
  exact h.1.1 _ (cut_placement h.2.2.2.1 (h.1.2 x hx))

theorem smear_remainder (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (sm : s < 1) (n b R : ℕ) :
    WidthLoss g slope m o n R s ∨ WidthLoss g slope m o b R s ∨
    ∀ d, ∀ t : WilsonFamily.SeparatedTest d, ∀ w : Coefficients g slope d,
      Sparse g slope m o n b R s (testWeights g slope t - w) →
      ∀ᶠ a in atTop, ∀ z : ℂ,
       Tendsto (fun k => (family g slope).smear (m k) (o a) (fun _ => Sum.inr 1) t)
         atTop (𝓝 z) ↔ Tendsto (fun k => response g slope w (m k) (o a)) atTop (𝓝 z) := by
  rcases sparse_response hg hs L sp sm n b R with bad|bad|ok
  · exact .inl bad
  · exact .inr (.inl bad)
  refine .inr (.inr fun d t w hw => ?_)
  filter_upwards [ok d _ hw] with a lim z
  have e : Tendsto (fun k => (family g slope).smear (m k) (o a) (fun _ => Sum.inr 1) t -
      response g slope w (m k) (o a)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ lim)
    intro k
    rw [original_response,response,response,← Finset.sum_sub_distrib]
    simp only [Pi.sub_apply,sub_mul]
    exact norm_sum_le _ _
  constructor
  · intro h
    simpa using h.sub e
  · intro h
    simpa using e.add h

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.smear_remainder
