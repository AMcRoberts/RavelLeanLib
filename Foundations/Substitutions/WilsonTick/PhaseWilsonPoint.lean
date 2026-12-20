import Foundations.Substitutions.WilsonTick.RavelNestedBand
import Foundations.Substitutions.WilsonTick.PhaseWilsonLocalize

/-! # Pointwise recovery in the physical order of the Wilson limits -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {n : ℕ}


open CloverSplit (nested nested_limit)
variable (T : Hierarchy C)

theorem tokens (h : T.Reconstructed) (v : Fin n → T.Tag) :
    ∃ a : Fin n → C.Token, T.project ∘ a = v := by
  choose a ha using fun i => h.represents (v i)
  exact ⟨a,funext ha⟩

theorem point_limit (h : T.Properties o) (a : Fin n → C.Token)
    {x : Points n} (hx : x ∈ WilsonFamily.separated n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ w : LocalTest x r,
      ∀ᶠ z in nested, dist (C.smear z.2 (o z.1) a w.test)
        (T.correlation none (T.project ∘ a) x) < ε := by
  let f := T.correlation none (T.project ∘ a)
  have cf : ContinuousOn f (WilsonFamily.separated n) :=
    (h.reconstruction.smooth none _).continuousOn
  have cfx : ContinuousAt f x :=
    (cf x hx).continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds hx)
  obtain ⟨δ,hd,small⟩ := Metric.continuousAt_iff.mp cfx _ (half_pos he)
  refine ⟨δ,hd,fun r _ le w => ?_⟩
  obtain ⟨ok,row,mesh,vol⟩ := h.wilson n a w.test
  let A := ∫ y, w.test y * f y
  have lim : Tendsto (fun z : ℕ × ℕ => C.smear z.2 (o z.1) a w.test) nested (𝓝 A) := by
    rw [Metric.tendsto_nhds]
    intro η hp
    rw [eventually_curry_iff]
    filter_upwards [ok,Metric.tendsto_nhds.mp vol _ (half_pos hp)] with j hj v
    filter_upwards [Metric.tendsto_nhds.mp (mesh _ hj) _ (half_pos hp)] with i b
    exact lt_of_le_of_lt (dist_triangle _ (row (o j)) _) ((add_lt_add b v).trans_eq (add_halves η))
  have est : dist A (f x) ≤ ε/2 :=
    w.estimate cf (half_pos he) fun y hy => (small (Metric.mem_ball.mp hy |>.trans_le le)).le
  filter_upwards [Metric.tendsto_nhds.mp lim _ (half_pos he)] with z b
  exact lt_of_le_of_lt (dist_triangle _ A _) ((add_lt_add_of_lt_of_le b est).trans_eq (add_halves ε))

/-- There is no common lower bound required on the distances between
different configurations in a list. Each actual tuple must be separated. -/
structure Point (T : Hierarchy C) where
  arity : ℕ
  labels : Fin arity → T.Tag
  x : Points arity
  distinct : x ∈ WilsonFamily.separated arity
  coeff : ℂ

def Point.eval (p : Point T) (i : Option T.Character) :=
  p.coeff * T.correlation i p.labels p.x

structure Placement (p : Point T) (r : ℝ) where
  tokens : Fin p.arity → C.Token
  project : T.project ∘ tokens = p.labels
  localTest : LocalTest p.x r

def Placement.eval {p : Point T} {r : ℝ} (u : Placement T p r)
    (o : ℕ → ℕ) (z : ℕ × ℕ) :=
  p.coeff * C.smear z.2 (o z.1) u.tokens u.localTest.test

theorem place (h : T.Reconstructed) (p : Point T) {r : ℝ} (hr : 0 < r) :
    Nonempty (Placement T p r) := by
  obtain ⟨a,e⟩ := tokens T h p.labels
  obtain ⟨w⟩ := local_test_exists p.distinct hr
  exact ⟨⟨a,e,w⟩⟩

theorem point_recovered (h : T.Properties o) (p : Point T) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ v : Placement T p r,
      ∀ᶠ z in nested, dist (v.eval T o z) (p.eval T none) < ε := by
  let f := T.correlation none p.labels
  have cfx : ContinuousAt f p.x :=
    ((h.reconstruction.smooth none p.labels).continuousOn p.x p.distinct).continuousAt
      ((WilsonFamily.separated _).isOpen.mem_nhds p.distinct)
  let η := ε/(‖p.coeff‖+1)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨δ,hd,small⟩ := Metric.continuousAt_iff.mp cfx _ (half_pos hp)
  refine ⟨δ,hd,fun r _ le v => ?_⟩
  obtain ⟨ok,row,mesh,vol⟩ := h.wilson _ v.tokens v.localTest.test
  dsimp only at vol
  rw [v.project] at vol
  let A := ∫ y, v.localTest.test y * f y
  have est : dist A (f p.x) ≤ η/2 :=
    v.localTest.estimate (h.reconstruction.smooth none p.labels).continuousOn
      (half_pos hp) fun y hy => (small (Metric.mem_ball.mp hy |>.trans_le le)).le
  rw [eventually_curry_iff]
  filter_upwards [ok,Metric.tendsto_nhds.mp vol _ (show 0 < η/4 by positivity)] with j hj b
  filter_upwards [Metric.tendsto_nhds.mp (mesh _ hj) _ (show 0 < η/4 by positivity)] with i d
  have hv : dist (C.smear i (o j) v.tokens v.localTest.test) (f p.x) < η := by
    have a := dist_triangle (C.smear i (o j) v.tokens v.localTest.test) (row (o j)) A
    have c := dist_triangle (C.smear i (o j) v.tokens v.localTest.test) A (f p.x)
    change dist (row (o j)) A < η/4 at b
    linarith only [a,c,d,b,est]
  unfold Placement.eval Point.eval
  rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
    ((mul_lt_mul_of_pos_right (lt_add_one _) hp).trans_eq (by unfold η; field_simp))

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
