import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonComparison

/-! # A test entirely on the shorter word side of the cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def SeparatedFromShort (g : GaugeGroup) (slope : ℝ) (N p d H q : ℕ)
    (C M : ℝ) (y : Chain (ravelLattice g slope N p)) : Prop :=
  ∀ (J : Type) [Fintype J] (Y : J → Chain (ravelLattice g slope N p)),
    (∀ i, Strip d H (Y i).sites) → ∀ i, Y i = y →
    ∀ v : J → ℝ, (∀ j, v j ≠ 0 → (Y j).count < y.count ∧ Apart (2*d+1) (Y j).sites) →
    (∑ j, |v j|) ≤ M →
    ∀ L : ℝ, 0 < L → unitCost g slope C N p ^ 2 ≤ L^q →
      M < L^(q+1) * before g slope N p Y i v

theorem pre_separation {N p c d H q : ℕ} {B C M : ℝ} (bp : 0 < B)
    {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}
    (gap : Apart (2*d+1) y.sites)
    (compare : Comparisons g slope N p c d H y.count q C B x)
    (big : 2*B*M^2+2*M+1 < profile g slope N p c x y 1) :
    SeparatedFromShort g slope N p d H q C M y := by
  intro J inst Y strip z e v support coeff L lp pay
  subst y
  have h := compare J Y strip z rfl gap v support L lp pay
  have norm := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) coeff 2)
      (by positivity : 0 ≤ 2*B)
  linarith only [norm,h,big]

def PreObstruction (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∃ C > 0,
    ∀ q : ℕ, ∀ M : ℝ, 0 < M →
    ∃ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let H := R*(N+2)
      let d := oddScale s N
      ∃ y : Chain (ravelLattice g slope N p),
        y.count = n ∧ Strip d H y.sites ∧ Apart (2*d+1) y.sites ∧
        diag g slope N p y.sites ≤ A ∧ SeparatedFromShort g slope N p d H q C M y

theorem obstructed (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (lower : ∀ j ≤ n, ControlledArity g slope m o j)
    (h : SpectralGrowth g slope m o n) : PreObstruction g slope m o n := by
  obtain ⟨s,sp,sm,R,A,ap,grow⟩ := h
  obtain ⟨C,cp,cap⟩ := common_estimate hg hs
  obtain ⟨B,bp,short⟩ := lower_bound_uniform lower sp sm (2*R)
  refine ⟨s,sp,sm,R,A,ap,C,cp,fun q M mp => ?_⟩
  let K := comparisonDepth q n
  have kp : 0 < K := Nat.succ_pos _
  let γ := 2*B*M^2+2*M+1
  have gp : 0 < γ := by unfold γ; positivity
  obtain ⟨_,_,witness⟩ := grow K
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  apply (witness γ gp).mp
  filter_upwards [far.eventually cap,short,
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm))] with a estimate sh wide w
  let N := m a.2
  let p := o a.1
  let H := R*(N+2)
  let d := oddScale s N
  obtain ⟨room,c,hc,x,y,sz,hx,hy,ay,_,_,small,gain,_⟩ := w
  have fit : 2*K*c+H ≤ half N p := by
    change (2*(K+1)+1)*H ≤ half N p at room
    rw [Nat.succ_mul] at room
    exact (Nat.add_le_add_right (Nat.mul_le_mul (show 2*K ≤ 2*(K+1) by omega) hc) _).trans room
  have compare : Comparisons g slope N p c d H y.count q C B x := by
    rw [sz]
    apply estimate p c d H n q x wide.1 hx fit B bp.le
    intro z size strip apart
    have le : c+H ≤ 2*R*(N+2) := by rw [mul_assoc, two_mul]; exact Nat.add_le_add_right hc _
    exact sh z size ⟨strip_mono strip le,apart⟩
  have high : γ < profile g slope N p c x y 1 := by
    have b := (gain 0 kp).2
    rw [pow_one] at b
    exact lt_of_le_of_lt ((by linarith : γ ≤ 2*γ).trans
      (le_mul_of_one_le_left (by positivity) ap)) b
  exact ⟨y,sz,strip_mono hy (Nat.sub_le _ _),ay,small,pre_separation bp ay compare high⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.obstructed
