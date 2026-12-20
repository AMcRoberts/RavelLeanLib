import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodCarrier

/-! # From a missing history coordinate to unbounded positive gain in one column -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def SpectralGrowth (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ K : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ γ : ℝ, 0 < γ →
      ∃ᶠ a in nested,
        let N := m a.2
        let p := o a.1
        let H := R*(N+2)
        let d := oddScale s N
        (2*(K+1)+1)*H ≤ half N p ∧
        ∃ c ≤ H, ∃ x : Site (ravelLattice g slope N p), ∃ y : Chain (ravelLattice g slope N p),
          y.count = r ∧ Strip d c (fun _ : Fin 1 => x) ∧ Strip d (H-c) y.sites ∧
          Apart (2*d+1) y.sites ∧ c = siteTime x + d + 1 ∧
          ‖moment g slope N p (walk c x y 1).sites‖ ≤ A ∧
          Excursion g slope N p c r K R s A γ B x y

theorem amplify_column (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (lower : ∀ j ≤ n, ControlledArity g slope m o j)
    (h : ColumnGrowth g slope m o n) : SpectralGrowth g slope m o n := by
  obtain ⟨s,sp,sm,R,A,ap,growth⟩ := h
  refine ⟨s,sp,sm,R,A,ap,fun K => ?_⟩
  obtain ⟨B,bp,bd⟩ := lower_bound_uniform lower sp sm ((K+1)*R)
  refine ⟨B,bp,fun γ gp => ?_⟩
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have big := L.volumeMono.tendsto_atTop.comp nested_volume
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have pa := zero_lt_one.trans_le ap
  apply (growth 0 (A*(2*γ)) (by positivity)).mp
  filter_upwards [far.eventually env,bd,far.eventually (oddScale_eventually sp (p := 0)
    (by simpa using sm)),big.eventually_ge_atTop ((2*(K+1)+1)*R)] with a e bound wide high witness
  let N := m a.2
  let p := o a.1
  let H := R*(N+2)
  let d := oddScale s N
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  change (2*(K+1)+1)*R ≤ p at high
  have fit : (2*(K+1)+1)*R*(N+2) ≤ half N p :=
    Nat.mul_le_mul_right _ (high.trans (Nat.le_succ _))
  have room : H ≤ half N p := by simpa [H,N,p] using witness.1
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  obtain ⟨c,hc,u,v,hu,hv,av,clock,tail,mean,excess,_⟩ := witness.2
  have hx : Strip d c (fun _ : Fin 1 => u 0) := fun _ => hu 0
  have eq : (fun _ : Fin 1 => u 0) = u := funext fun i => congrArg u (Subsingleton.elim _ _)
  let y : Chain (ravelLattice g slope N p) := ⟨n,v⟩
  have f := strip_fit (g := g) (slope := slope) (N := N) (p := p) wide.1
    (strip_mono (hu.attach hv hc (room.trans hl)) room)
  have large : A*(2*γ) < diag g slope N p (attach c (fun _ : Fin 1 => u 0) v) := by
    rw [eq,diag]
    rw [link_center hz f f] at excess
    exact excess.trans_le (sub_le_self _ (mul_self_nonneg _))
  refine ⟨by rw [← mul_assoc]; exact fit,c,hc,u 0,y,rfl,hx,hv,av,clock,?_,?_⟩
  · change ‖moment g slope N p (attach c (fun _ : Fin 1 => u 0) v)‖ ≤ A
    rw [eq]
    exact mean
  · exact assemble_excursion hs.le hz pa gp wide.1 hc hx
      (strip_mono hv (Nat.sub_le _ _)) fit tail large bound

theorem necessary_gain (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧ SpectralGrowth g slope m o r := by
  obtain ⟨r,rp,size,low,col⟩ := history_column hg hs L v sep lost
  exact ⟨r,rp,size,amplify_column hg hs L low col⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.necessary_gain
