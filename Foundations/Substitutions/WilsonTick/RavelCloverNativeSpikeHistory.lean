import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpikeLaw

/-! # The alternatives for loss on the constructed history law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def SuperSpikes (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s A : ℝ) :=
  ∀ k : ℕ, ∀ K : ℝ, 0 < K → ∀ J : ℝ, 0 < J → ∃ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∃ c, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
      Source g slope N p n R c s A x y ∧
      J < firstMass g slope N p c x y ∧
      K * firstMass g slope N p c x y ^ (k+2) < secondMass g slope N p c x y


theorem history_spike_law (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ n, 1 ≤ n ∧ 1+n ≤ (T i).arity ∧ (∀ j ≤ n, ControlledArity g slope m o j) ∧
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
      (FixedBlocks g slope m o n R s ∨
       (Subpower g slope m o n R s ∧ SuperSpikes g slope m o n R s A ∧
        Concentrated g slope m o n R s A)) := by
  obtain ⟨n,np,ar,low,s,sp,sm,R,A,ap,grow⟩ := history_column hg hs L v sep lost
  refine ⟨n,np,ar,low,s,sp,sm,R,A,ap,?_⟩
  have ctrl := low n le_rfl
  rcases width_or_subpower hg hs L sp sm R with b|sub
  · exact .inl b
  rcases fixed_or_primitive hg hs L sp sm n R with b|pr
  · exact .inl b
  right
  refine ⟨sub,?_⟩
  suffices sup : SuperSpikes g slope m o n R s A from
    ⟨sup,concentrate_spikes hg hs L sp sm (sup 0)⟩
  intro k K kp J positive
  obtain ⟨C,cp,J₀,jp,control⟩ := spike_growth hg hs L ctrl sp sm pr (Nat.succ_pos k)
  let M := J+J₀+C*K
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  apply (grow 0 M (by unfold M; positivity)).mp
  filter_upwards [control,far.eventually env,far.eventually
    (oddScale_eventually sp (p := 0) (by simpa using sm))] with a est e wide w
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
  have large : M < firstMass g slope N p c (u 0) y := by
    rw [firstMass,eq,diag]
    rw [link_center hz f f] at high
    exact high.trans_le (sub_le_self _ (mul_self_nonneg _))

  let X := firstMass g slope N p c (u 0) y
  have big : J+J₀+C*K < X := large
  have xp : 0 < X := by linarith only [big,positive,jp,mul_pos cp kp]
  refine ⟨c,u 0,y,src,show J < X by linarith only [big,jp,mul_pos cp kp],?_⟩
  have h : X^(k+1+2) ≤ C * secondMass g slope N p c (u 0) y :=
    est c hc _ y src.2.1 src.2.2.1 (show J₀ < X by linarith only [big,positive,mul_pos cp kp])
  apply lt_of_mul_lt_mul_left _ cp.le
  refine lt_of_lt_of_le ?_ h
  rw [show k+1+2 = k+2+1 by omega,pow_succ' X (k+2),← mul_assoc C K]
  exact mul_lt_mul_of_pos_right (show C*K < X by linarith only [big,positive,jp]) (pow_pos xp (k+2))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.history_spike_law
