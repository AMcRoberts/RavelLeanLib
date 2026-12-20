import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonSigned

/-! # Signed block obstruction on the original ordered mesh and volume limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def SignedGrowth (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n : ℕ) :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ J : ℝ, 0 < J → ∀ t₀ : ℕ, ∃ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let H := R*(N+2)
      let d := oddScale s N
      ∃ c ≤ H, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
        Strip d c (fun _ : Fin 1 => x) ∧ Window g slope N p n R s y ∧
        6*t₀ ≤ N+2 ∧ (t₀:ℝ)^10*B ≤ (N:ℝ)+2 ∧
        ∀ t : ℕ, 0 < t → 6*t ≤ N+2 → (t:ℝ)^10*B ≤ (N:ℝ)+2 →
          ∃ i ≤ 5*t, J < blockRead g slope N p c t i x y

theorem force_signed (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (lower : ControlledArity g slope m o n)
    (h : SharedGrowth g slope m o n) : SignedGrowth g slope m o n := by
  obtain ⟨s,sp,sm,R,A,B₀,ap,_,share⟩ := h
  obtain ⟨B,bp,motion⟩ := uniform_five hg hs L lower sp sm (R+1)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  refine ⟨s,sp,sm,R,B,bp,fun J jp t₀ => ?_⟩
  let γ := (4+4096*J)/A
  apply (share 1 le_rfl γ (by unfold γ; positivity)).mp
  filter_upwards [motion,far.eventually env,far.eventually (oddScale_eventually sp (p := 0)
    (by simpa using sm)),vol.eventually_ge_atTop (2*(R+1)),far.eventually_ge_atTop (6*t₀),
    (tendsto_natCast_atTop_atTop.comp far).eventually_ge_atTop ((t₀:ℝ)^10*B)]
    with a shift e wide big size bnd witness
  let N := m a.2
  let p := o a.1
  let H := (R+1)*(N+2)
  let d := oddScale s N
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  change 2*(R+1) ≤ p at big
  have fit : H+H ≤ half N p := by
    rw [← two_mul]
    unfold half H
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (big.trans (Nat.le_succ _))
  have room : H ≤ half N p := (Nat.le_add_right _ _).trans fit
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  obtain ⟨c,hc,x,y,hx,hy,all⟩ := witness
  have hc' : c ≤ H := hc.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have plus : c+H ≤ half N p := (Nat.add_le_add_right hc' _).trans fit
  have shifted (j) (hj : j ≤ N+2) := shifted_tail hy hj room
  let X := inserted g slope N p c x y
  have fx (j) (hj : j ≤ N+2) : Fits g slope N p
      (attach c (fun _ : Fin 1 => x) (advance y j)) := by
    have st := hx.attach (H := c+H) (y := advance y j)
      (by simpa using (shifted j hj).1) (Nat.le_add_right _ _) (plus.trans hl)
    exact strip_fit wide.1 (strip_mono st plus)
  have large : 4+4096*J < cost g slope N p (X 0) := by
    obtain ⟨D,r,u,q,_,high,_⟩ := all 0 (by omega) (by simp; positivity)
    have z := mixed_walk (x := x) (c := c) (Y := shifts y 0) hz 0 0
      (a := 1) (b := 1) (k := 1) (by decide)
    have eq : columnKernel g slope N p c x (shifts y 0) 0 0 1 = cost g slope N p (X 0) :=
      z.symm.trans (diag_eq hz (fx 0 (by omega)))
    have g : γ*A = 4+4096*J := div_mul_cancel₀ _ ap.ne'
    change 128*γ*A < columnKernel _ _ N p _ _ _ 0 0 1 at high
    rw [eq] at high
    linarith
  refine ⟨c,hc,x,y,hx,hy,size.trans (Nat.le_add_right _ _),
    bnd.trans (le_add_of_nonneg_right (by norm_num)),fun t tp ht st => ?_⟩
  have small : (t:ℝ)^10 * (B/((N:ℝ)+2)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact st
  have cx (j) : Continuous (X j) := word_cont _ _ _ _ _
  have mov (j) (hj : j ≤ 5*t) : cost g slope N p (traceDiff X 5 j) ≤ B/((N:ℝ)+2) := by
    unfold X
    rw [motion_translated]
    exact shift c hc' x hx _ (shifted j (by omega))
  obtain ⟨i,hi,hi'⟩ := signed_block hs.le cx tp (by linarith) (by positivity) small mov
  refine ⟨i,hi,?_⟩
  have eq := block_identity (x := x) (y := y) (i := i) (t := t) hz
    (fun j hj => fx _ (by omega))
  rw [← eq]
  unfold X at hi' large
  linarith only [large,hi']

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.force_signed
