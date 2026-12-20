import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedOrbit

/-! # An axis selected directly from the compact separated support -/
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


def AxisFloor (t : WilsonFamily.SeparatedTest 2) (p : ℕ) (r : ℝ) :=
  ∀ y ∈ tsupport t, 4*(2*r)^8 < boxWeight p y

theorem axis_floor {t : WilsonFamily.SeparatedTest 2} (hp : (family g slope).suitable p t) :
    ∃ r, 0 < r ∧ r ≤ traceRadius ∧ AxisFloor t p r := by
  obtain ⟨b,bp,low⟩ := weight_floor t _ (Complex.continuous_ofReal.comp (boxWeight_cont p))
    (boxWeight_ne (g := g) (slope := slope) (p := p) (t := t) hp)
  have c : ContinuousAt (fun z : ℝ => 4*(2*z)^8) 0 := by fun_prop
  have near := (c.continuousWithinAt (s := Ioi 0)).tendsto.eventually
    (gt_mem_nhds (by simpa using bp : 4*(2*(0:ℝ))^8 < b))
  obtain ⟨r,⟨rp,h⟩,e⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioc 0 traceRadius from
    Ioc_mem_nhdsGT radius_pos).and near).exists
  refine ⟨r,rp,h,fun y hy => ?_⟩
  have q : b ≤ ‖(boxWeight p y : ℂ)‖ := low y hy
  rw [Complex.norm_real,Real.norm_of_nonneg (boxWeight_bounds p y).1] at q
  exact e.trans_le q

theorem axis_swap {l : ℕ+} (x y : Site l) (i : Axis) :
    axisTicks (x-y) i = axisTicks (y-x) i := by
  unfold axisTicks
  rw [← ZMod.valMinAbs_natAbs_eq_min,← ZMod.valMinAbs_natAbs_eq_min,← neg_sub y x,
    Pi.neg_apply,ZMod.natAbs_valMinAbs_neg]

theorem axis_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (v : Letters 2) (t : WilsonFamily.SeparatedTest 2)
    (safe : ∀ i, promote (v i) ≠ traceLetter) : Tight g slope m o v t := by
  by_contra bad
  obtain ⟨can,_⟩ := reduce_failure hg hs hm ho bad
  let a := promote ∘ v
  obtain ⟨i,hi⟩ := can.2.2.1
  have ci : a i = none := hi.resolve_right (safe i)
  obtain ⟨j,hj⟩ := can.2.2.2.1 rfl
  obtain ⟨u,hu⟩ := (canonical (can.2.1 j)).resolve_left
    (fun z => z.elim hj (safe j))
  have order : (a 0 = plaq u ∧ a 1 = none) ∨ (a 0 = none ∧ a 1 = plaq u) := by
    change a j = plaq u at hu
    have ne : i ≠ j := by intro h; rw [h,hu] at ci; contradiction
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact .inl ⟨hu,ci⟩ | exact .inr ⟨ci,hu⟩
  apply bad
  apply tight_mono hm (compression hg hs v)
  apply support_tight hm a t (AxisFloor t) (fun _ hp => axis_floor hp)
  · obtain ⟨r,rp,fit,low⟩ := test_gap t
    exact ⟨r,rp,fit,(boxWeight_stable t ho).mono fun _ h y hy => (low y hy).trans_eq (h y hy).symm⟩
  intro r rp fit
  obtain ⟨B,h⟩ := face_axis hg hs rp fit
  refine ⟨B,?_⟩
  filter_upwards [h] with N b p f z nz
  have ne : t (pairPlace (criticalFamily g slope) N p z) ≠ 0 := by
    intro zero
    exact nz (mul_eq_zero_of_right _ zero)
  obtain ⟨k,hk⟩ := support_axis (g := g) (slope := slope) (N := N) (p := p) z
    (f _ (subset_tsupport _ ne))
  have eq : entry g slope a N p z = duo g slope N p (a 0) (a 1) (z 0) (z 1) := by
    unfold duo
    rw [show ![a 0,a 1] = a by funext j; fin_cases j <;> rfl,
      show ![z 0,z 1] = z by funext j; fin_cases j <;> rfl]
  rw [eq]
  rcases order with ⟨u₀,u₁⟩|⟨u₀,u₁⟩
  · rw [u₀,u₁]
    rw [axis_swap] at hk
    exact b _ _ _ _ _ hk
  rw [u₀,u₁,duo_swap]
  exact b _ _ _ _ _ hk

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
