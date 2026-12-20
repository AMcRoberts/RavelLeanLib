import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthAbel

/-! # From fixed widths to all bounded-variation smears of a Wilson cut -/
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

def Admissible (g : GaugeGroup) (slope : ℝ) (N p n R : ℕ) (s : ℝ)
    (X : ℕ → HalfRead g slope N p) :=
  ∃ c ≤ R*(N+2), ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
    Strip (oddScale s N) c (fun _ : Fin 1 => x) ∧ Window g slope N p n R s y ∧
    X = inserted g slope N p c x y

def FixedBlocks (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s : ℝ) :=
  ∃ r ∈ Ioo (0:ℝ) 1,
    Tendsto (fun N => (oddScale r N:ℝ)*(family g slope).mesh N) atTop (𝓝 (r/2)) ∧
    ∀ J : ℝ, 0 < J → ∃ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∃ c ≤ R*(N+2), ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
        Strip (oddScale s N) c (fun _ : Fin 1 => x) ∧ Window g slope N p n R s y ∧
        ∃ i ≤ N+2, J < blockRead g slope N p c (oddScale r N) i x y

def UniformPrimitive (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s : ℝ) :=
  ∃ A : ℕ, ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∀ X, Admissible g slope N p n R s X → PrimitiveBound g slope N p X A

theorem range_fit {N p c d : ℕ} {x : Site (ravelLattice g slope N p)}
    {y : Sites g slope N p n} (hp : 2*R+2 ≤ p) (dp : 1 ≤ d)
    (hc : c ≤ R*(N+2)) (hx : Strip d c (fun _ : Fin 1 => x)) (hy : Strip d (R*(N+2)) y)
    {j : ℕ} (hj : j ≤ 2*(N+2)) :
    Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y j)) := by
  let H := R*(N+2)
  have fit : 2*H+2*(N+2) ≤ half N p := by
    unfold H half
    rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  change c ≤ H at hc
  have moved : Strip d (half N p-c) (advance y j) := by
    intro i
    have e := hy i
    change d ≤ siteTime (y i) ∧ siteTime (y i)+d+1 ≤ H at e
    rw [advance,forward_time _ (by omega)]
    omega
  exact strip_fit dp (hx.attach moved (by omega) hl)

theorem fixed_or_primitive (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (sp : 0 < s) (sm : s < 1) (n R : ℕ) :
    FixedBlocks g slope m o n R s ∨ UniformPrimitive g slope m o n R s := by
  classical
  by_cases b : FixedBlocks g slope m o n R s
  · exact .inl b
  right
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  refine primitive_uniform (m := m) (o := o) hs.le
    (fun N p => Admissible g slope N p n R s) ?_ ?_
  · rintro N p X ⟨c,_,x,y,_,_,rfl⟩ i
    exact word_cont _ _ _ _ _
  intro r hr
  by_contra! fail
  apply b
  refine ⟨r,hr,duration_limit g slope hr.1,fun J jp => ?_⟩
  obtain ⟨B,above⟩ := exists_nat_gt (Real.sqrt J)
  have jb := (Real.sqrt_lt (le_of_lt jp) (Nat.cast_nonneg B)).mp above
  have bad := fail B
  apply bad.mp
  filter_upwards [far.eventually env,vol.eventually_ge_atTop (2*R+2),
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm)),
    far.eventually (oddScale_eventually hr.1 (p := 0) (by simpa using hr.2))]
    with a e big wide t no
  obtain ⟨X,⟨c,hc,x,y,hx,hy,rfl⟩,miss⟩ := no
  unfold BoxBound at miss
  push Not at miss
  obtain ⟨j,hj,ex⟩ := miss
  refine ⟨c,hc,x,y,hx,hy,j,hj,?_⟩
  have hz : 0 < traceNormalization g slope (m a.2) := e.2.2.1
  have time : 2*oddScale r (m a.2)+1 ≤ (0+1)*(m a.2+2) := t.2
  have id := block_identity (x := x) (y := y) (i := j) (t := oddScale r (m a.2)) hz
    (fun l hl => range_fit big wide.1 hc hx hy.1 (by omega))
  exact (jb.trans ex).trans_eq id
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
