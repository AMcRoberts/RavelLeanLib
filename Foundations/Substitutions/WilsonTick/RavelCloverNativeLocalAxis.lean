import Foundations.Substitutions.WilsonTick.RavelCloverNativeSurvival

/-! # Local uniform control from the axial spectral law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

def radialGap {l : ℕ+} (N : ℕ) (i : Axis) (x : Site l) :=
  (axisTicks x i:ℝ)/((N:ℝ)+2)

private theorem address_inside {s t δ : ℝ} (sp : 0 < s) (tp : 0 < t)
    {N k : ℕ} (fine : 2 ≤ δ*((N:ℝ)+2))
    (lo : s+δ ≤ (k:ℝ)/((N:ℝ)+2))
    (hi : (k:ℝ)/((N:ℝ)+2) ≤ (s+t)/2-δ) :
    2*oddScale s N+1 ≤ k ∧ k ≤ oddScale s N + oddScale t N + 1 := by
  have a := oddScale_bounds sp.le N
  have b := oddScale_bounds tp.le N
  have dp : 0 < (N:ℝ)+2 := by positivity
  rw [le_div_iff₀ dp] at lo
  rw [div_le_iff₀ dp] at hi
  push_cast at a b
  constructor
  · exact_mod_cast (by linarith : 2*(oddScale s N:ℝ)+1 ≤ k)
  · exact_mod_cast (by linarith : (k:ℝ) ≤ (oddScale s N:ℝ) + oddScale t N + 1)

theorem axis_modulus (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ a in nested, ∀ i : Axis,
      ∀ x y : Site (ravelLattice g slope (m a.2) (o a.1)),
      (∀ j, j ≠ i → x j = y j) →
      |radialGap (m a.2) i x-r| ≤ δ → |radialGap (m a.2) i y-r| ≤ δ →
      |pair g slope (m a.2) (o a.1) x 0 - pair g slope (m a.2) (o a.1) y 0| < ε := by
  obtain ⟨cut,hn,_,_,eq,_⟩ := R
  have cg : ContinuousAt G r := (energyRead_continuous hn cut hr).congr
    ((lt_mem_nhds hr : ∀ᶠ x in 𝓝 r, 0 < x).mono fun x hx => (eq x hx).symm)
  have low : Tendsto (fun d : ℝ => r-2*d) (𝓝 0) (𝓝 r) := by
    simpa using (show ContinuousAt (fun d : ℝ => r-2*d) 0 by fun_prop).tendsto
  have high : Tendsto (fun d : ℝ => r+6*d) (𝓝 0) (𝓝 r) := by
    simpa using (show ContinuousAt (fun d : ℝ => r+6*d) 0 by fun_prop).tendsto
  have left := cg.tendsto.comp low
  have right := cg.tendsto.comp high
  have van := left.mul ((left.sub right).const_mul 2)
  rw [sub_self,mul_zero,mul_zero] at van
  have good := (low.eventually (lt_mem_nhds hr)).and (van.eventually
    (gt_mem_nhds (sq_pos_of_pos he)))
  obtain ⟨δ,hd,sp,small⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (good.filter_mono nhdsWithin_le_nhds)).exists
  let s := r-2*δ
  let t := r+6*δ
  change 0 < s at sp
  have tp : 0 < t := by unfold t; positivity
  have limit := (time_limit L s sp).mul (((time_limit L s sp).sub (time_limit L t tp)).const_mul 2)
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have large := L.volumeMono.tendsto_atTop.comp nested_volume
  have D : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp far
  have big : Tendsto (fun a : ℕ × ℕ => (o a.1:ℝ)+1) nested atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp large
  refine ⟨δ,hd,?_⟩
  filter_upwards [limit.eventually (gt_mem_nhds small),big.eventually_ge_atTop (t+5),
    (D.const_mul_atTop sp).eventually_ge_atTop 2,(D.const_mul_atTop hd).eventually_ge_atTop 2]
      with a tiny room wide fine i x y agree hx hy
  let N := m a.2
  let p := o a.1
  have hk : 1 ≤ oddScale s N := Nat.le_floor (by
    change 2 ≤ s*((N:ℝ)+2) at wide
    push_cast
    linarith)
  have fit : 2*oddScale t N+5 ≤ (p+1)*(N+2) := by
    have q := (oddScale_bounds tp.le N).2
    change t+5 ≤ (p:ℝ)+1 at room
    have b := mul_le_mul_of_nonneg_right room (by positivity : 0 ≤ (N:ℝ)+2)
    push_cast at q
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) N] :
      2*(oddScale t N:ℝ)+5 ≤ ((p:ℝ)+1)*((N:ℝ)+2))
  have addr (z : Site (ravelLattice g slope N p)) (h : |radialGap N i z-r| ≤ δ) :
      2*oddScale s N+1 ≤ axisTicks z i ∧ axisTicks z i ≤ oddScale s N + oddScale t N+1 := by
    obtain ⟨l,u⟩ := abs_le.mp h
    unfold radialGap at l u
    apply address_inside sp tp fine
    · unfold s; linarith only [l]
    · unfold s t; linarith only [u]
  have q := axis_change hs.le hk fit i x y agree (addr x hx) (addr y hy)
  exact (sq_lt_sq₀ (abs_nonneg _) he.le).mp (by rw [sq_abs]; exact q.trans_lt tiny)

end
end Foundations.Substitutions.WilsonTick.CloverNative
