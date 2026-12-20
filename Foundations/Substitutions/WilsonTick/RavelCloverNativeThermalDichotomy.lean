import Foundations.Substitutions.WilsonTick.RavelCloverNativeThermalLimit

/-! # Physical consequences of a nonzero short-distance coefficient -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

variable {j : ℕ}

theorem action_cs (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (T : Family g slope) (i j : ℕ) :
    ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
      |thermalRead T N p i j|^2 ≤ |thermalRead T N p i i| * |thermalRead T N p j j| := by
  filter_upwards [mixed_cs hg hs L T i j,(L.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (factor_word hg hs)] with a h e
  let N := m a.2
  let p := o a.1
  let r := factorRatio g slope N p
  have fact (u v) : ‖readWord T N p u v‖ =
      r^((T u).arity+(T v).arity) * |thermalRead T N p u v| :=
    (e p _ (join (advance ((T u).sites N p) 1) ((T v).sites N p))).2
  have rp : 0 < r := (e p _ ((T i).sites N p)).1
  change ‖readWord T N p i j‖^2 ≤ ‖readWord T N p i i‖ * ‖readWord T N p j j‖ at h
  rw [fact,fact,fact,mul_pow,← pow_mul,mul_mul_mul_comm (r^_) _ (r^_),← pow_add,
    show (T i).arity+(T i).arity+((T j).arity+(T j).arity) =
      ((T i).arity+(T j).arity)*2 by omega] at h
  exact le_of_mul_le_mul_left h (pow_pos rp _)

theorem mixed_decay (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (si : Function.Injective (T i).time) (ni : 0 < (T i).arity)
    (dj : Distinct (T j) m o)
    (rise : Tendsto (fun a : ℕ × ℕ => factorRatio g slope (m a.2) (o a.1)) nested atTop) :
    Tendsto (fun a : ℕ × ℕ => thermalRead T (m a.2) (o a.1) i j) nested (𝓝 0) := by
  obtain ⟨B,bp,b⟩ := action_bound hg hs L dj
  have d := (diagonal_decay hg hs L si (n := (T i).arity-1) (by omega) rise).mul_const B
  rw [zero_mul] at d
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [action_cs hg hs L T i j,b,d.eventually (gt_mem_nhds (sq_pos_of_pos ep))]
    with a e bound small
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun bad => small.not_ge ((pow_le_pow_left₀ ep.le bad 2).trans
    (e.trans (mul_le_mul_of_nonneg_left bound (abs_nonneg _))))

theorem uv_action_decay (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {a : ℝ} (ap : 0 < a) (law : Tendsto (fun t => zoomWeight t * G t) (𝓝[>] 0) (𝓝 a))
    (si : Function.Injective (T i).time) (ni : 0 < (T i).arity) (dj : Distinct (T j) m o) :
    Tendsto (fun z : ℕ × ℕ => thermalRead T (m z.2) (o z.1) i j) nested (𝓝 0) :=
  mixed_decay hg hs L si ni dj (required_ratio hg hs L ap law)

theorem loss_action_decay (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {row base : ℕ → Law} {ν P : Law} (h : Built T m o row base ν P)
    (di : Distinct (T i) m o) (lost : slack ν (i+1) = 0)
    (S : Family g slope) {u v : ℕ} (su : Function.Injective (S u).time)
    (nu : 0 < (S u).arity) (dv : Distinct (S v) m o) :
    Tendsto (fun z : ℕ × ℕ => thermalRead S (m z.2) (o z.1) u v) nested (𝓝 0) :=
  mixed_decay hg hs L su nu dv (loss_ratio hg hs L h di lost)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.uv_action_decay
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.loss_action_decay
