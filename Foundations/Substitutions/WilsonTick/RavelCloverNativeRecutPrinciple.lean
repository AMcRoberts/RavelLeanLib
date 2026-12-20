import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutColumn

/-! # The first escape must be carried by a repeated single spatial column -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def ColumnGrowth (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : ℕ) :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ k : ℕ, ∀ γ : ℝ, 0 < γ → ∃ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      2^k * (R*(N+2)) ≤ half N p ∧
        ColumnWitness g slope N p r (oddScale s N) (R*(N+2)) k A γ

theorem forced_column (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (bad : ¬ ControlledArity g slope m o n) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ n ∧ (∀ j ≤ r, ControlledArity g slope m o j) ∧
      ColumnGrowth g slope m o r := by
  obtain ⟨r,rp,siz,lower,fail⟩ := least_failure hg hs L bad
  unfold ControlledArity at fail
  obtain ⟨s,f⟩ := not_forall.mp fail
  obtain ⟨sp,f⟩ := Classical.not_imp.mp f
  obtain ⟨sm,f⟩ := Classical.not_imp.mp f
  obtain ⟨R,f⟩ := not_forall.mp f
  obtain ⟨B,_,bound⟩ := lower r le_rfl s sp sm R
  let A := max B (ceiling s)
  have ha : 1 ≤ A := (ceiling_one s).trans (le_max_right _ _)
  have ap := zero_lt_one.trans_le ha
  refine ⟨r,rp,siz,lower,s,sp,sm,R,A,ha,fun k γ gp => ?_⟩
  have huge : ∃ᶠ a in nested, ∃ x : Sites g slope (m a.2) (o a.1) (1+r),
      Window g slope (m a.2) (o a.1) (1+r) R s x ∧
        A^2+γ+A*γ < diag g slope (m a.2) (o a.1) x := by
    intro h
    apply f
    refine ⟨A^2+γ+A*γ,by positivity,?_⟩
    filter_upwards [h] with a no x w
    exact le_of_not_gt fun h => no ⟨x,w,h⟩
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  apply huge.mp
  filter_upwards [far.eventually env,bound,far.eventually (singleton_cost hg hs),
    far.eventually (cutoff (g := g) hg hs s sp),
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm)),
    (L.volumeMono.tendsto_atTop.comp nested_volume).eventually_ge_atTop (2^k*R)]
      with a h small cost cut wide high ev
  obtain ⟨x,w,large⟩ := ev
  have fit : 2^k*(R*(m a.2+2)) ≤ half (m a.2) (o a.1) := by
    change 2^k*R ≤ o a.1 at high
    unfold half
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨fit,certify hs.le h.2.2.1 w.1 w.2 wide.1 fit ap gp
    (fun y sy ay => (small y ⟨sy,ay⟩).trans (le_max_left _ _)) ?_ large⟩
  intro z ez
  have ident := cost (o a.1) z
  rw [ident,ez]
  refine le_trans ?_ (le_max_right B (ceiling s))
  exact ((le_abs_self _).trans (cut (o a.1) (by linarith [Nat.cast_nonneg (α := ℝ) (o a.1)]))).trans
    (le_add_of_nonneg_left one_pos.le)

theorem history_column (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧
      (∀ j ≤ r, ControlledArity g slope m o j) ∧ ColumnGrowth g slope m o r :=
  forced_column hg hs L (loss_forces_failure hg hs L v sep lost)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.history_column
