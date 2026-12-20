import Foundations.Substitutions.WilsonTick.RavelCloverNativePlateau

/-! # A finite spatial distinction forces a nonzero axial drop -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

/-- The displacement is bounded away from the four coordinate
hyperplanes and remains in a fixed physical box. -/
def interior {N p : ℕ} (s t : ℝ) (x : Site (ravelLattice g slope N p)) : Prop :=
  ∀ i, 2*s*((N:ℝ)+2) ≤ (axisTicks x i:ℝ) ∧
    (axisTicks x i:ℝ) ≤ t/2*((N:ℝ)+2)

theorem inside {N p : ℕ} {s t : ℝ} (sp : 0 < s) (tp : 0 < t)
    (fit : 1 ≤ s*((N:ℝ)+2))
    {x : Site (ravelLattice g slope N p)}
    (hx : interior (g := g) (slope := slope) (N := N) (p := p) s t x) :
    box (oddScale s N) (oddScale t N) x := by
  intro i
  have a := (oddScale_bounds sp.le N).2
  have b := (oddScale_bounds tp.le N).1
  push_cast at a b
  constructor
  · have h : 2*(oddScale s N:ℝ)+1 ≤ (axisTicks x i:ℝ) := by linarith [(hx i).1]
    exact_mod_cast h
  · have h : (axisTicks x i:ℝ) ≤ (oddScale t N:ℝ)+1 := by linarith [(hx i).2]
    have j : axisTicks x i ≤ oddScale t N+1 := by exact_mod_cast h
    omega

/-- No choice of a fixed pair is needed. The witnesses may move at every
mesh and volume. -/
def Distinction (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (s t δ : ℝ) : Prop :=
  ∃ᶠ a in nested, ∃ x y : Site (ravelLattice g slope (m a.2) (o a.1)),
    interior (g := g) (slope := slope) (N := m a.2) (p := o a.1) s t x ∧
    interior (g := g) (slope := slope) (N := m a.2) (p := o a.1) s t y ∧
    δ ≤ |pair g slope (m a.2) (o a.1) x 0 - pair g slope (m a.2) (o a.1) y 0|

theorem distinction_bound (hs : 0 < slope) (L : Joint g slope m o F G)
    {s t δ : ℝ} (sp : 0 < s) (st : s < t) (h : Distinction g slope m o s t δ) :
    δ ≤ 4 * Real.sqrt (G s * (2*(G s - G t))) := by
  have tp := sp.trans st
  have a := time_limit L s sp
  have b := time_limit L t tp
  have lim := ((a.mul ((a.sub b).const_mul 2)).sqrt).const_mul 4
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have large := L.volumeMono.tendsto_atTop.comp nested_volume
  have D : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp far
  have big : Tendsto (fun a : ℕ × ℕ => (o a.1:ℝ)+1) nested atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp large
  by_contra! low
  have f := lim.eventually (gt_mem_nhds low)
  obtain ⟨i,⟨x,y,hx,hy,hδ⟩,small,room,wide⟩ :=
    (h.and_eventually (f.and ((big.eventually_ge_atTop (t+5)).and
      ((D.const_mul_atTop sp).eventually_ge_atTop 2)))).exists
  let N := m i.2
  let p := o i.1
  have hk : 1 ≤ oddScale s N := Nat.le_floor (by
    change 2 ≤ s*((N:ℝ)+2) at wide
    push_cast
    linarith)
  have fit : 2*oddScale t N+5 ≤ (p+1)*(N+2) := by
    have q := (oddScale_bounds tp.le N).2
    change t+5 ≤ (p:ℝ)+1 at room
    have b := mul_le_mul_of_nonneg_right room (by positivity : 0 ≤ (N:ℝ)+2)
    push_cast at q
    have h' : 2*(oddScale t N:ℝ)+5 ≤ ((p:ℝ)+1)*((N:ℝ)+2) := by
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h'
  have largeD : 1 ≤ s*((N:ℝ)+2) := le_trans (by norm_num : (1:ℝ) ≤ 2) wide
  exact small.not_ge (hδ.trans (box_change hs.le hk fit x y
    (inside sp tp largeD hx) (inside sp tp largeD hy)))

theorem strict_drop (hs : 0 < slope) (L : Joint g slope m o F G)
    {s t δ : ℝ} (sp : 0 < s) (st : s < t) (hp : 0 < δ)
    (h : Distinction g slope m o s t δ) : G t < G s := by
  have p := hp.trans_le (distinction_bound hs L sp st h)
  have q := Real.sqrt_pos.mp (pos_of_mul_pos_right p (by norm_num))
  have n := (limit_order L hs sp le_rfl).1
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right q n) (by norm_num))

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.strict_drop
