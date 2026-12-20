import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutProjection

/-! # A least failing arity, with no assumption on lower moments -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def ControlledArity (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n : ℕ) :=
  ∀ s : ℝ, 0 < s → s < 1 → ∀ R : ℕ, ∃ A : ℝ, 0 < A ∧
    ∀ᶠ a in nested, ∀ x : Sites g slope (m a.2) (o a.1) n,
      Window g slope (m a.2) (o a.1) n R s x → diag g slope (m a.2) (o a.1) x ≤ A

theorem zero_control (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ControlledArity g slope m o 0 := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  intro s sp sm R
  refine ⟨1,one_pos,?_⟩
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually env] with a e x _
  have := law_prob g slope (m a.2) (o a.1)
  have hz : 0 < traceNormalization g slope (m a.2) := e.2.2.1
  rw [diag,field_integral hz,Complex.ofReal_re]
  simp [field]

theorem one_control (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ControlledArity g slope m o 1 := by
  intro s sp sm R
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine ⟨ceiling s,zero_lt_one.trans_le (ceiling_one _),?_⟩
  filter_upwards [far.eventually (singleton_cost hg hs),far.eventually (cutoff (g := g) hg hs s sp),
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm)),
    (L.volumeMono.tendsto_atTop.comp nested_volume).eventually_ge_atTop (2*R)]
      with a value bound large big x hx
  let N := m a.2
  let p := o a.1
  change 2*R ≤ p at big
  have room : 2*(R*(N+2)) ≤ (p+1)*(N+2) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have e := hx.1 0
  change oddScale s N ≤ siteTime (x 0) ∧ siteTime (x 0)+oddScale s N+1 ≤ R*(N+2) at e
  have fit : 2*siteTime (x 0)+1 ≤ (p+1)*(N+2) := by omega
  have q := (read_order (g := g) hs.le N p (k := oddScale s N) large.1 e.1 fit).2
  have cost : diag g slope N p x = _ := value p x
  exact cost.trans_le (q.trans ((le_abs_self _).trans ((bound p
    (by linarith [Nat.cast_nonneg (α := ℝ) p])).trans
      (le_add_of_nonneg_left one_pos.le))))

theorem loss_forces_failure (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) : ¬ ControlledArity g slope m o (T i).arity := by
  intro h
  obtain ⟨s,sp,sm,R,win⟩ := windows L (T i) sep
  obtain ⟨A,_,small⟩ := h s sp sm R
  have huge := ((v.alternative i).resolve_left (not_lt.mpr lost.le)).2
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  obtain ⟨a,⟨fit,hd,x,y⟩,bd,big,e⟩ := ((win 0).and (small.and
    ((huge.eventually_gt_atTop A).and
    ((L.meshMono.tendsto_atTop.comp nested_mesh).eventually env)))).exists
  obtain ⟨z,w,le⟩ := choose_cut hs.le e.2.2.1 fit hd x y
  exact big.not_ge (((Complex.re_le_norm _).trans le).trans (bd z w))

theorem least_failure (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (h : ¬ ControlledArity g slope m o n) :
    ∃ r : ℕ, 1 ≤ r ∧ 1+r ≤ n ∧ (∀ j ≤ r, ControlledArity g slope m o j) ∧
      ¬ ControlledArity g slope m o (1+r) := by
  classical
  have e : ∃ j, ¬ ControlledArity g slope m o j := ⟨n,h⟩
  let k := Nat.find e
  have bad : ¬ ControlledArity g slope m o k := Nat.find_spec e
  have le : k ≤ n := Nat.find_min' e h
  have nz : k ≠ 0 := fun z => bad (z.symm ▸ zero_control hg hs L)
  have ne : k ≠ 1 := fun z => bad (z.symm ▸ one_control hg hs L)
  refine ⟨k-1,by omega,by omega,fun j hj => ?_,by rw [show 1+(k-1)=k by omega]; exact bad⟩
  exact not_not.mp (Nat.find_min e (show j < k by omega))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
