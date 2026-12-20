import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonPropagation

/-! # Uniform fifth differences at every first failing arity -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def MotionBound (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n : ℕ) (s : ℝ) (R : ℕ)
    (B : ℝ) :=
  ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∀ c ≤ R*(N+2), ∀ x : Site (ravelLattice g slope N p),
      Strip (oddScale s N) c (fun _ : Fin 1 => x) →
      ∀ y : Sites g slope N p n, Window g slope N p n R s y →
        cost g slope N p (traceDiff (inserted g slope N p c x y) 5 0) ≤ B / ((N:ℝ)+2)

theorem uniform_five (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (h : ControlledArity g slope m o n) {s : ℝ} (sp : 0 < s) (sm : s < 1) (R : ℕ) :
    ∃ B > 0, MotionBound g slope m o n s R B := by
  obtain ⟨B,bp,control⟩ := h (s/16) (by positivity) (by linarith) (2*R)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  let K := 2*(budgetDepth n 1+1)
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have big := L.volumeMono.tendsto_atTop.comp nested_volume
  refine ⟨(64/s)^10*(2*B)+1024,by positivity,?_⟩
  filter_upwards [control,far.eventually env,far.eventually (packet_estimate hg hs),
    far.eventually (shrink_steps sp sm),far.eventually_ge_atTop 1,
    big.eventually_ge_atTop ((K+2)*R)] with a bd e hpack step large high
  intro N p c hc x hx y hy
  let H := R*(N+2)
  let r := oddScale (s/16) N
  change (K+2)*R ≤ p at high
  change 1 ≤ N at large
  have fit : K*H+2*H ≤ half N p := by
    unfold half H
    rw [← add_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have room : K*c+2*H ≤ half N p :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left K hc) _).trans fit
  have bigp : 3 ≤ half N p :=
    (by omega : 3 ≤ N+2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have le : r ≤ oddScale s N := (Nat.le_mul_of_pos_left r (by decide : 0 < 16)).trans step.2.1
  have hx' : Strip r c (fun _ : Fin 1 => x) := by
    intro i
    obtain ⟨a,b⟩ := hx i
    exact ⟨le.trans a, (Nat.add_le_add_right (Nat.add_le_add_left le _) _).trans b⟩
  have pop : PacketEstimate g slope N p c r (2*H) n 1 x :=
    hpack p c r (2*H) n 1 x step.1 hx' room
  refine five_bound hs.le e.2.2.1 sp bigp step.1 step.2.1 ((Nat.le_add_left _ _).trans fit) step.2.2.2
    hy.1 hy.2 pop ?_
  intro z st gap
  exact bd z ⟨by rw [mul_assoc]; exact st,gap⟩

theorem motion_on_loss (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧ SpectralGrowth g slope m o r ∧
      PreObstruction g slope m o r ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ R, ∃ B > 0, MotionBound g slope m o r s R B := by
  obtain ⟨r,rp,sz,lower,col⟩ := history_column hg hs L v sep lost
  have high := amplify_column hg hs L lower col
  exact ⟨r,rp,sz,high,obstructed hg hs L lower high,fun _ sp sm R =>
    uniform_five hg hs L (lower r le_rfl) sp sm R⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.motion_on_loss
