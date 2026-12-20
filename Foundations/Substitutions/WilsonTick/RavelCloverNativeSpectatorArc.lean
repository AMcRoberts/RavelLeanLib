import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorPlace

/-! # From an isolated physical insertion to a common bound on the uncut word -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


variable {v : Letters d} {i : Fin d} {t : WilsonFamily.SeparatedTest d}

theorem arc_bound (hg : g.IsSimple) (hs : 0 < slope) (single : SingleScale v i)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ A : ℝ, ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      HalfArc i p r (locate (family g slope) N p z) → ‖entry g slope v N p z‖ ≤ A := by
  obtain ⟨B,_,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨2 * max ((((g.n:ℝ)+1)^(d-1))^2) (B/(r/2)^8),?_⟩
  filter_upwards [cap,env,(far.atTop_mul_const rp).eventually_ge_atTop 4]
    with N h e wide p z placed
  obtain ⟨w,y,hy,iy,gap,others⟩ := arc_place rp wide placed
  have q := h p y iy (v i) single.1 (r/2) (half_pos rp) ((half_lt_self rp).le.trans fit) gap
  have eq : entry g slope v N p (fun j => z j + w) = entry g slope v N p z :=
    moment_translate hs N p (basis ∘ v) z w
  rw [← eq]
  exact product_cap hs.le e.2.2.1 single (z := fun j => z j+w) hy iy others q

def InArc (i : Fin d) (t : WilsonFamily.SeparatedTest d) (p : ℕ) (r : ℝ) :=
  ∀ y ∈ tsupport t, HalfArc i p r y

def ArcCover (g : GaugeGroup) (slope : ℝ) (o : ℕ → ℕ) (i : Fin d)
    (t : WilsonFamily.SeparatedTest d) :=
  (∀ p, (family g slope).suitable p t → ∃ r, 0 < r ∧ r ≤ traceRadius ∧ InArc i t p r) ∧
    ∃ r, 0 < r ∧ r ≤ traceRadius ∧ ∀ᶠ j in atTop, InArc i t (o j) r

theorem arc_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (single : SingleScale v i) (cover : ArcCover g slope o i t) :
    Tight g slope m o v t := by
  apply support_tight hm v t (InArc i t) cover.1 cover.2
  intro r rp fit
  obtain ⟨B,b⟩ := arc_bound hg hs single rp fit
  refine ⟨B,?_⟩
  filter_upwards [b] with N h p hp z nz
  apply h p z
  apply hp
  apply subset_tsupport
  intro e
  exact nz (mul_eq_zero_of_right _ e)

def EndSlot (i : Fin d) (r R : ℝ) (y : Points d) :=
  (∀ j ≠ i, 2*r ≤ y j timeAxis - y i timeAxis ∧ y j timeAxis - y i timeAxis ≤ R) ∨
  (∀ j ≠ i, 2*r ≤ y i timeAxis - y j timeAxis ∧ y i timeAxis - y j timeAxis ≤ R)

theorem end_arc {i : Fin d} {r R : ℝ} (fit : r ≤ traceRadius) (large : R ≤ (p:ℝ)+1)
    {y : Points d} (endpt : EndSlot i r R y) : HalfArc i p r y := by
  have halfRadius : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have pn := Nat.cast_nonneg (α := ℝ) p
  rcases endpt with e|e
  · refine ⟨r,le_rfl,by linarith,fun j ne => ⟨0,?_⟩⟩
    obtain ⟨a,b⟩ := e j ne
    push_cast
    constructor <;> linarith
  · refine ⟨(p:ℝ)+1-r,by linarith,by linarith,fun j ne => ⟨1,?_⟩⟩
    obtain ⟨a,b⟩ := e j ne
    push_cast
    constructor <;> linarith

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
