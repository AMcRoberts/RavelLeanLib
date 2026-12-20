import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonSpread

/-! # An escaping history forces a dense family of high-gain overlaps -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def SharedGrowth (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n : ℕ) :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ M : ℕ, 1 ≤ M → ∀ γ : ℝ, 0 < γ →
    ∃ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let H := R*(N+2)
      let d := oddScale s N
      ∃ c ≤ H, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
        Strip d c (fun _ : Fin 1 => x) ∧ Window g slope N p n R s y ∧
        ∀ t : ℕ, 25*t ≤ N+2 → (5*(t:ℝ))^10*B ≤ (N:ℝ)+2 →
          Shared g slope N p c M t A γ x y

theorem force_shared (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (lower : ControlledArity g slope m o n)
    (h : ColumnGrowth g slope m o n) : SharedGrowth g slope m o n := by
  obtain ⟨s,sp,sm,R,A₀,_,grow⟩ := h
  obtain ⟨A,ap,control⟩ := lower s sp sm (R+1)
  obtain ⟨B,bp,motion⟩ := uniform_five hg hs L lower sp sm (R+1)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  refine ⟨s,sp,sm,R,A,B,ap,bp,fun M hm γ gp => ?_⟩
  apply (grow 0 (4+128*γ*A) (by positivity)).mp
  filter_upwards [control,motion,far.eventually env,
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm)),
    vol.eventually_ge_atTop ((2*M+1)*(R+1))] with a cap shift e wide big witness
  let N := m a.2
  let p := o a.1
  let H := R*(N+2)
  let H' := (R+1)*(N+2)
  let d := oddScale s N
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  change (2*M+1)*(R+1) ≤ p at big
  have room : 2*M*H'+H' ≤ half N p := by
    rw [← Nat.succ_mul]
    unfold H' half
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (big.trans (Nat.le_succ _))
  have bigH : H' ≤ half N p := (Nat.le_add_left _ _).trans room
  have hH : H ≤ H' := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  obtain ⟨c,hc,u,v,hu,hv,av,_,_,_,high,_⟩ := witness.2
  have hc' : c ≤ H' := hc.trans hH
  have fit : 2*M*c + H' ≤ half N p := (Nat.add_le_add_right
    (Nat.mul_le_mul_left (2*M) hc') H').trans room
  have xstrip : Strip d c (fun _ : Fin 1 => u 0) := fun _ => hu 0
  have win : Window g slope N p n R s v := ⟨strip_mono hv (Nat.sub_le _ _),av⟩
  have high' : 4 + 128*γ*A < cost g slope N p (inserted g slope N p c (u 0) v 0) := by
    have f := strip_fit (g := g) (slope := slope) (N := N) (p := p) wide.1
      (strip_mono (hu.attach hv hc (hH.trans (bigH.trans hl))) (hH.trans bigH))
    rw [link_center hz f f] at high
    have eq : (fun _ : Fin 1 => u 0) = u := funext fun i => congrArg u (Subsingleton.elim _ _)
    have zero : advance v 0 = v := by
      funext i
      simp only [advance,tsite,Nat.cast_zero,Pi.single_zero,add_zero]
    unfold inserted cost
    rw [zero,eq,← diag_eq hz f]
    exact high.trans_le (sub_le_self _ (mul_self_nonneg _))
  refine ⟨c,hc,u 0,v,xstrip,win,fun t ht st => ?_⟩
  have shifted (j) (hj : j ≤ 25*t) := shifted_tail win (hj.trans ht) bigH
  apply spread_finite hs.le hz gp.le (by positivity : 0 ≤ B/((N:ℝ)+2)) hm
    wide.1 xstrip fit (fun i => (shifted i.val (by omega)).1)
    (fun i => cap _ (shifted i.val (by omega))) high' ap.le
  · rw [← mul_div_assoc,div_le_one (by positivity)]
    exact st
  · intro j hj
    rw [motion_translated]
    exact shift c hc' (u 0) xstrip _ (shifted j hj)

theorem escape_spread (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧ SharedGrowth g slope m o r := by
  obtain ⟨r,rp,sz,lower,col⟩ := history_column hg hs L v sep lost
  exact ⟨r,rp,sz,force_shared hg hs L (lower r le_rfl) col⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.escape_spread
