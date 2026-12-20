import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroControl

/-! # The alternatives at a fixed physical duration -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def Source (g : GaugeGroup) (slope : ℝ) (N p n R c : ℕ) (s A : ℝ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) :=
  c ≤ R*(N+2) ∧ Strip (oddScale s N) c (fun _ : Fin 1 => x) ∧
    Window g slope N p n R s y ∧ diag g slope N p y ≤ A ∧
    ‖moment g slope N p (attach c (fun _ : Fin 1 => x) y)‖ ≤ A

def Persistent (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s A : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    Tendsto (fun N => (oddScale r N:ℝ)*(family g slope).mesh N) atTop (𝓝 (r/2)) ∧
    ∀ J : ℝ, 0 < J → ∃ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∃ c, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
        Source g slope N p n R c s A x y ∧
        J < firstMass g slope N p c x y ∧
        firstMass g slope N p c x y ≤ 4 * blockRead g slope N p c (oddScale r N) 0 x y

def Spikes (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s A : ℝ) :=
  ∀ K : ℝ, 0 < K → ∀ J : ℝ, 0 < J → ∃ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∃ c, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
      Source g slope N p n R c s A x y ∧
      J < firstMass g slope N p c x y ∧
      K * firstMass g slope N p c x y ^ 2 < secondMass g slope N p c x y

theorem macro_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (lower : ControlledArity g slope m o n)
    (h : ColumnGrowth g slope m o n) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
      (Persistent g slope m o n R s A ∨ Spikes g slope m o n R s A) := by
  classical
  obtain ⟨s,sp,sm,R,A,ap,grow⟩ := h
  refine ⟨s,sp,sm,R,A,ap,?_⟩
  by_cases spike : Spikes g slope m o n R s A
  · exact .inr spike
  unfold Spikes at spike
  obtain ⟨K,b⟩ := not_forall.mp spike
  obtain ⟨kp,b⟩ := Classical.not_imp.mp b
  obtain ⟨J₀,b⟩ := not_forall.mp b
  obtain ⟨jp,b⟩ := Classical.not_imp.mp b
  have calm := not_frequently.mp b
  obtain ⟨r,rp,sm',control⟩ := fixed_width hg hs L lower sp sm kp R
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine .inl ⟨r,rp,sm',duration_limit g slope rp,fun J positive => ?_⟩
  apply (grow 0 (J+J₀) (by positivity)).mp
  filter_upwards [calm,control,far.eventually env,far.eventually
    (oddScale_eventually sp (p := 0) (by simpa using sm))] with a ok est e wide w
  let N := m a.2
  let p := o a.1
  let H := R*(N+2)
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  have fit : H ≤ half N p := by simpa [H,N,p] using w.1
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  obtain ⟨c,hc,u,y,hx,hy,ay,_,small,mean,high,_⟩ := w.2
  have f := strip_fit (g := g) (slope := slope) (N := N) (p := p) wide.1
    (strip_mono (hx.attach hy hc (fit.trans hl)) fit)
  have eq : (fun _ : Fin 1 => u 0) = u := funext fun i => congrArg u (Subsingleton.elim _ _)
  have src : Source g slope N p n R c s A (u 0) y :=
    ⟨hc,fun _ => hx 0,⟨strip_mono hy (Nat.sub_le _ _),ay⟩,small,by rw [eq]; exact mean⟩
  have large : J+J₀ < firstMass g slope N p c (u 0) y := by
    rw [firstMass,eq,diag]
    rw [link_center hz f f] at high
    exact high.trans_le (sub_le_self _ (mul_self_nonneg _))
  refine ⟨c,u 0,y,src,(lt_add_of_pos_right J jp).trans large,est c hc _ y src.2.1 src.2.2.1 ?_⟩
  exact le_of_not_gt (fun z => ok ⟨c,u 0,y,src,(lt_add_of_pos_left J₀ positive).trans large,z⟩)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
