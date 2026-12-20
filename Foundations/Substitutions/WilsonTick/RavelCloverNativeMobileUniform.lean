import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileSigns

/-! # All four choices of the common cut, uniformly over the supported words -/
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


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


def along (a : Axis) (y : Points d) : Points d :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun b => y j (Equiv.swap timeAxis a b)

theorem along_time (a : Axis) (y : Points d) (j : Fin d) :
    along a y j timeAxis = y j a := by
  change y j (Equiv.swap timeAxis a timeAxis) = _
  simp

theorem along_self (y : Points d) : along timeAxis y = y := by
  ext j a
  change y j (Equiv.swap timeAxis timeAxis a) = _
  simp

theorem along_locate (a : Axis) (z : Sites g slope N p d) :
    along a (locate (family g slope) N p z) =
      locate (family g slope) N p (fun j => permuteSite (Equiv.swap timeAxis a) (z j)) := by
  ext j b
  simp only [along,locate,WilsonFamily.place,WithLp.ofLp_toLp]
  rfl

def Available (v : Letters d) (i : Fin d) (a : Axis) := a = timeAxis ∨ v i = none

def AnyCut (v : Letters d) (i : Fin d) (p : ℕ) (r : ℝ) (y : Points d) :=
  ∃ a : Axis, Available v i a ∧ HalfArc i p r (along a y)

theorem rotated_bound (hg : g.IsSimple) (hs : 0 < slope) (single : SingleScale v i)
    (anchor : v i = none) {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ A : ℝ, ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      ∀ a : Axis, HalfArc i p r (along a (locate (family g slope) N p z)) →
        ‖entry g slope v N p z‖ ≤ A := by
  obtain ⟨B,_,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨2 * max ((((g.n:ℝ)+1)^(d-1))^2) (B/(r/2)^8),?_⟩
  filter_upwards [cap,env,(far.atTop_mul_const rp).eventually_ge_atTop 4]
    with N h e wide p z a placed
  rw [along_locate] at placed
  let σ := Equiv.swap timeAxis a
  obtain ⟨w,y,hy,iy,gap,others⟩ := arc_place (z := fun j => permuteSite σ (z j)) rp wide placed
  have q := h p y iy none (.inl rfl) (r/2) (half_pos rp) ((half_lt_self rp).le.trans fit) gap
  exact signed_product hs e.2.2.1 single anchor σ z w hy iy others q

theorem any_bound (hg : g.IsSimple) (hs : 0 < slope) (single : SingleScale v i)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ A : ℝ, ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      AnyCut v i p r (locate (family g slope) N p z) → ‖entry g slope v N p z‖ ≤ A := by
  by_cases anchor : v i = none
  · obtain ⟨A,b⟩ := rotated_bound hg hs single anchor rp fit
    exact ⟨A,b.mono fun N h p z ⟨a,_,q⟩ => h p z a q⟩
  obtain ⟨A,b⟩ := arc_bound hg hs single rp fit
  refine ⟨A,b.mono fun N h p z ⟨a,ha,q⟩ => ?_⟩
  rw [ha.resolve_right anchor,along_self] at q
  exact h p z q

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
