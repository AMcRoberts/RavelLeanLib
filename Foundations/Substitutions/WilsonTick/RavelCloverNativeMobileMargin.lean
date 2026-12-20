import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorOutcome

/-! # A physical margin at the insertion and a mesh margin at the spectators -/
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


def Mobile (i : Fin d) (p : ℕ) (r δ : ℝ) (y : Points d) :=
  ∃ a : ℝ, r ≤ a ∧ a+r ≤ (p:ℝ)+1 ∧
    ∀ j ≠ i, ∃ q : ℤ,
      a+δ ≤ y j timeAxis - y i timeAxis + q*(2*((p:ℝ)+1)) ∧
      y j timeAxis - y i timeAxis + q*(2*((p:ℝ)+1)) + δ ≤ a+((p:ℝ)+1)

def tickPad (N : ℕ) : ℝ := 4/((N:ℝ)+2)

theorem mobile_place {r : ℝ} (rp : 0 < r) (wide : 4 ≤ ((N:ℝ)+2)*r)
    {i : Fin d} {z : Sites g slope N p d} (hz : Mobile i p r (tickPad N) (locate (family g slope) N p z)) :
    ∃ w y : Site L, z i + w = reflSite y ∧ Interior (half N p) y ∧
      r/2 ≤ (tickDistance (y-reflSite y):ℝ)/(2*((N:ℝ)+2)) ∧
      ∀ j ≠ i, Interior (half N p) (z j + w) := by
  obtain ⟨a,lo,hi,rest⟩ := hz
  let D := (N:ℝ)+2
  let s := ⌊D*a⌋₊
  let y := tsite L s
  have dp : 0 < D := by unfold D; positivity
  have sz : (half N p:ℝ) = ((p:ℝ)+1)*D := by unfold half D; push_cast; ring
  have a0 := rp.trans_le lo
  have up : (s:ℝ) ≤ D*a := Nat.floor_le (by positivity)
  have low : D*a < (s:ℝ)+1 := Nat.lt_floor_add_one _
  change 4 ≤ D*r at wide
  have first := mul_le_mul_of_nonneg_left lo dp.le
  have last := mul_le_mul_of_nonneg_left hi dp.le
  have s1 : 1 ≤ s := by exact_mod_cast (by linarith : (1:ℝ) ≤ s)
  have s2 : s+2 ≤ half N p := by exact_mod_cast (by linarith : (s:ℝ)+2 ≤ half N p)
  have len : (L).val = 2*half N p := ravel_lattice_even slope N p
  have ty : siteTime y = s := siteTime_tsite (by omega)
  have iy : Interior (half N p) y := by unfold Interior; rw [ty]; exact ⟨s1,s2⟩
  refine ⟨reflSite y - z i,y,by abel,iy,?_,?_⟩
  · rw [mirror_ticks len y iy,ty,le_div_iff₀ (by positivity)]
    rw [Nat.cast_min,Nat.cast_sub (by omega)]
    push_cast
    change r/2*(2*D) ≤ _
    exact le_min (by linarith) (by linarith)
  intro j ne
  obtain ⟨q,hq,hq'⟩ := rest j ne
  have u := mul_le_mul_of_nonneg_left hq dp.le
  have v := mul_le_mul_of_nonneg_left hq' dp.le
  let b := (family g slope).place N p (z j) timeAxis -
    (family g slope).place N p (z i) timeAxis + q*(2*((p:ℝ)+1))
  change D*(a+tickPad N) ≤ D*b at u
  have four : D*tickPad N = 4 := by unfold tickPad D; field_simp
  change D*(b+tickPad N) ≤ D*(a+((p:ℝ)+1)) at v
  let t := (z j timeAxis).valMinAbs - (z i timeAxis).valMinAbs + q*(L).val
  have eq : D*b = (t:ℝ) := lifted_time (g := g) (slope := slope) (N := N) (p := p) _ _ q
  apply placed_spectator (g := g) (slope := slope) (N := N) (p := p) _ _ _ q
  · exact_mod_cast (by linarith : (s:ℝ)+2 ≤ (t:ℝ))
  · exact_mod_cast (by linarith : (t:ℝ)+1 ≤ (s:ℝ)+(half N p:ℝ))

theorem mobile_bound (hg : g.IsSimple) (hs : 0 < slope) (single : SingleScale v i)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ A : ℝ, ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      Mobile i p r (tickPad N) (locate (family g slope) N p z) → ‖entry g slope v N p z‖ ≤ A := by
  obtain ⟨B,_,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨2 * max ((((g.n:ℝ)+1)^(d-1))^2) (B/(r/2)^8),?_⟩
  filter_upwards [cap,env,(far.atTop_mul_const rp).eventually_ge_atTop 4]
    with N h e wide p z placed
  obtain ⟨w,y,hy,iy,gap,others⟩ := mobile_place rp wide placed
  have q := h p y iy (v i) single.1 (r/2) (half_pos rp) ((half_lt_self rp).le.trans fit) gap
  have eq : entry g slope v N p (fun j => z j + w) = entry g slope v N p z :=
    moment_translate hs N p (basis ∘ v) z w
  rw [← eq]
  exact product_cap hs.le e.2.2.1 single (z := fun j => z j+w) hy iy others q


end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
