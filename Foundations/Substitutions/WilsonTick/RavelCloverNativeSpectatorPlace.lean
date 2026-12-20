import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorProduct

/-! # Exact placement of a periodic physical half-box with both margins reserved -/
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


def HalfArc (i : Fin d) (p : ℕ) (r : ℝ) (y : Points d) :=
  ∃ a : ℝ, r ≤ a ∧ a+r ≤ (p:ℝ)+1 ∧
    ∀ j ≠ i, ∃ q : ℤ,
      a+r ≤ y j timeAxis - y i timeAxis + q*(2*((p:ℝ)+1)) ∧
      y j timeAxis - y i timeAxis + q*(2*((p:ℝ)+1)) + r ≤ a+((p:ℝ)+1)

theorem lifted_time (x y : Site L) (q : ℤ) :
    ((N:ℝ)+2) * ((family g slope).place N p x timeAxis -
      (family g slope).place N p y timeAxis + q*(2*((p:ℝ)+1))) =
    ((x timeAxis).valMinAbs - (y timeAxis).valMinAbs + q*(L).val : ℤ) := by
  have mesh : (family g slope).mesh N = ((N:ℝ)+2)⁻¹ := by
    change ((↑(N+2 : ℕ) : ℝ))⁻¹ = _
    push_cast
    rfl
  change ((N:ℝ)+2) * ((family g slope).mesh N * ((x timeAxis).valMinAbs:ℝ) -
    (family g slope).mesh N * ((y timeAxis).valMinAbs:ℝ) + _) = _
  have len : ((L).val:ℝ) = 2*(((p:ℝ)+1)*((N:ℝ)+2)) := by
    exact_mod_cast ravel_lattice_even (g := g) slope N p
  rw [mesh]
  push_cast at len ⊢
  rw [len]
  field_simp

theorem placed_spectator (x y : Site L) (s : ℕ) (q : ℤ)
    (lo : (s:ℤ)+2 ≤ (x timeAxis).valMinAbs - (y timeAxis).valMinAbs + q*(L).val)
    (hi : (x timeAxis).valMinAbs - (y timeAxis).valMinAbs + q*(L).val + 1 ≤
      (s:ℤ)+half N p) :
    Interior (half N p) (x + (reflSite (tsite L s)-y)) := by
  let u := (x timeAxis).valMinAbs - (y timeAxis).valMinAbs + q*(L).val - (s:ℤ) - 1
  have hu : 1 ≤ u := by unfold u; omega
  have huge : u + 2 ≤ (half N p:ℤ) := by unfold u; omega
  have len : (L).val = 2*half N p := ravel_lattice_even slope N p
  have eq : (x + (reflSite (tsite L s)-y)) timeAxis = ((u.toNat:ℕ) : ZMod (L).val) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ u)]
    simp only [u,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_natCast,
      ZMod.natCast_self,ZMod.coe_valMinAbs,Pi.add_apply,Pi.sub_apply,reflSite_tsite,
      Pi.single_eq_same]
    ring
  unfold Interior siteTime
  rw [eq,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem arc_place {r : ℝ} (rp : 0 < r) (wide : 4 ≤ ((N:ℝ)+2)*r)
    {i : Fin d} {z : Sites g slope N p d} (hz : HalfArc i p r (locate (family g slope) N p z)) :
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
  change D*(a+r) ≤ D*b at u
  change D*(b+r) ≤ D*(a+((p:ℝ)+1)) at v
  let t := (z j timeAxis).valMinAbs - (z i timeAxis).valMinAbs + q*(L).val
  have eq : D*b = (t:ℝ) := lifted_time (g := g) (slope := slope) (N := N) (p := p) _ _ q
  apply placed_spectator (g := g) (slope := slope) (N := N) (p := p) _ _ _ q
  · exact_mod_cast (by linarith : (s:ℝ)+2 ≤ (t:ℝ))
  · exact_mod_cast (by linarith : (t:ℝ)+1 ≤ (s:ℝ)+(half N p:ℝ))

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
