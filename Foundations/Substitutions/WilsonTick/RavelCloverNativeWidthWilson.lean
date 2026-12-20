import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthExtract

/-! # Signed tests of the original Wilson moments on two independent time intervals -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

variable {N p b R : ℕ} {s : ℝ}

structure Placement (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) where
  offset : ℕ
  site : Site (ravelLattice g slope N p)
  tail : Sites g slope N p n

def Placement.valid (X : Placement g slope N p n) (R : ℕ) (s : ℝ) :=
  X.offset ≤ R*(N+2) ∧ Strip (oddScale s N) X.offset (fun _ : Fin 1 => X.site) ∧
    Window g slope N p n R s X.tail

def Placement.atTick (X : Placement g slope N p n) (j : ℕ) :=
  attach X.offset (fun _ : Fin 1 => X.site) (advance X.tail j)

def Placement.read (X : Placement g slope N p n) :=
  inserted g slope N p X.offset X.site X.tail

theorem Placement.cont (X : Placement g slope N p n) (j : ℕ) :
    Continuous (X.read j) := word_cont _ _ _ _ _

theorem Placement.admits {X : Placement g slope N p n} (h : X.valid R s) :
    Admissible g slope N p n R s X.read := ⟨_,h.1,_,_,h.2.1,h.2.2,rfl⟩

def productTable (X : Placement g slope N p n) (Y : Placement g slope N p b) (i j : ℕ) :=
  (moment g slope N p (join (X.atTick i) (Y.atTick j))).re

theorem product_grid (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (large : 14 ≤ N) (hp : 2*R+2 ≤ p) (dp : 1 ≤ oddScale s N)
    {X : Placement g slope N p n} {Y : Placement g slope N p b}
    (hx : X.valid R s) (hy : Y.valid R s)
    {A B : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B)
    (px : PrimitiveBound g slope N p X.read A)
    (py : PrimitiveBound g slope N p Y.read B) :
    ControlledGrid N (productTable X Y) (4*A*B) := by
  intro z
  have hl : 8*cut N z.1 ≤ N+2 :=
    (Nat.mul_le_mul_left 8 (cut_le _ _)).trans (cells_fit large)
  have hr : 8*cut N z.2 ≤ N+2 :=
    (Nat.mul_le_mul_left 8 (cut_le _ _)).trans (cells_fit large)
  have eq : rectangle (productTable X Y) (cut N z.1) (cut N z.2) =
      rectangle (fun i j => pairing g slope N p (X.read (0+i)) (Y.read (0+j)))
        (cut N z.1) (cut N z.2) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have a : Fits g slope N p (X.atTick i) :=
      range_fit hp dp hx.1 hx.2.1 hx.2.2.1 (by have := Finset.mem_range.mp hi; omega)
    have c : Fits g slope N p (Y.atTick j) :=
      range_fit hp dp hy.1 hy.2.1 hy.2.2.1 (by have := Finset.mem_range.mp hj; omega)
    simp only [productTable,joined_moment hz a c,Complex.ofReal_re,zero_add]
    rfl
  rw [grid,eq,abs_div,abs_of_nonneg (sq_nonneg ((N:ℝ)+2)),div_le_iff₀ (by positivity)]
  exact (rectangle_bound hs X.cont Y.cont ap bp px py (by omega : 0+cut N z.1 ≤ N+2)
    (by omega : 0+cut N z.2 ≤ N+2) hl hr).trans_eq (by ring)

def Panels (g : GaugeGroup) (slope : ℝ) (n : ℕ) :=
  ∀ N p : ℕ, ℕ → Placement g slope N p n

def observations (X : Panels g slope n) (Y : Panels g slope b) : Tables :=
  fun N p i => productTable (X N p i) (Y N p i)

def Located (m o : ℕ → ℕ) (X : Panels g slope n) (R : ℕ) (s : ℝ) :=
  ∀ᶠ a in nested, ∀ i, (X (m a.2) (o a.1) i).valid R s

theorem panel_bound (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {X : Panels g slope n} {Y : Panels g slope b}
    (locX : Located m o X R s) (locY : Located m o Y R s)
    (bx : UniformPrimitive g slope m o n R s) (by' : UniformPrimitive g slope m o b R s)
    (sp : 0 < s) (sm : s < 1) :
    ∃ B : ℕ, ∀ᶠ a in nested, ∀ i,
      ControlledGrid (m a.2) (observations X Y (m a.2) (o a.1) i) B := by
  obtain ⟨A,hA⟩ := bx
  obtain ⟨B,hB⟩ := by'
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  refine ⟨4*A*B,?_⟩
  filter_upwards [hA,hB,locX,locY,top.eventually env,top.eventually_ge_atTop 14,
    vol.eventually_ge_atTop (2*R+2),top.eventually (oddScale_eventually sp (p := 0)
      (by simpa using sm))] with a f g' x y e h p d i
  push_cast
  exact product_grid hs.le e.2.2.1 h p d.1 (x i) (y i) (Nat.cast_nonneg A) (Nat.cast_nonneg B)
    (f _ (Placement.admits (x i))) (g' _ (Placement.admits (y i)))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.panel_bound
