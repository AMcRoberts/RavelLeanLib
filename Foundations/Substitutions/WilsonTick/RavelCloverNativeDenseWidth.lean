import Foundations.Substitutions.WilsonTick.RavelCloverNativeDenseSplit

/-! # A common placement and starting tick for a positive proportion of physical widths -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


variable {s : ℝ} {R : ℕ}

def DenseBlocks (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s : ℝ) :=
  ∀ J : ℝ, 0 < J → ∃ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∃ X : Placement g slope N p n, X.valid R s ∧ ∃ i ≤ N+2, ∃ S : Finset ℕ,
      N+2 ≤ 16*S.card ∧ ∀ t ∈ S, N+2 ≤ 8*t ∧ 2*t ≤ N+2 ∧
        J < blockRead g slope N p X.offset t i X.site X.tail

def WidthLoss (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s : ℝ) :=
  FixedBlocks g slope m o n R s ∧ DenseBlocks g slope m o n R s

theorem dense_or_primitive (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (sp : 0 < s) (sm : s < 1) (n R : ℕ) :
    WidthLoss g slope m o n R s ∨
      UniformPrimitive g slope m o n R s := by
  classical
  by_cases h : UniformPrimitive g slope m o n R s
  · exact .inr h
  refine .inl ⟨(fixed_or_primitive hg hs L sp sm n R).resolve_right h,?_⟩
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  intro J jp
  obtain ⟨B,above⟩ := exists_nat_gt (Real.sqrt J)
  have jb := (Real.sqrt_lt (le_of_lt jp) (Nat.cast_nonneg B)).mp above
  unfold UniformPrimitive at h
  have bad := not_exists.mp h B
  apply (not_eventually.mp bad).mp
  filter_upwards [far.eventually env,vol.eventually_ge_atTop (2*R+2),
    far.eventually_ge_atTop 6,
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm))]
    with a e big large wide fail
  let N := m a.2
  let p := o a.1
  change 6 ≤ N at large
  change ¬ ∀ X, Admissible g slope N p n R s X → PrimitiveBound g slope N p X B at fail
  push Not at fail
  obtain ⟨_,⟨c,hc,x,y,hx,hy,rfl⟩,miss⟩ := fail
  let X : Placement g slope N p n := ⟨c,x,y⟩
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  obtain ⟨i,j,hij,hj,hit⟩ := dense_split hs.le X.cont (Nat.cast_nonneg B) miss
  obtain ⟨S,size,widths,all⟩ := many_widths (by omega : 8 ≤ N+2) hj
    (fun t => (B:ℝ)^2 < cost g slope N p (smoothHalf g slope N p X.read t (i+j)))
    (fun t => (B:ℝ)^2 < cost g slope N p (smoothHalf g slope N p X.read t i)) hit
  have pick : ∃ u ≤ N+2, ∀ t ∈ S,
      (B:ℝ)^2 < cost g slope N p (smoothHalf g slope N p X.read t u) := by
    rcases all with left|right
    · exact ⟨i+j,hij,left⟩
    · exact ⟨i,by omega,right⟩
  obtain ⟨u,hu,high⟩ := pick
  refine ⟨X,⟨hc,hx,hy⟩,u,hu,S,size,fun t ht => ?_⟩
  obtain ⟨a₁,a₂⟩ := widths t ht
  refine ⟨a₁,a₂,(jb.trans (high t ht)).trans_eq ?_⟩
  exact block_identity (x := x) (y := y) (i := u) (t := t) hz
    (fun l hl => range_fit big wide.1 hc hx hy.1 (by omega))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
