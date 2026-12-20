import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedGap

/-! # The equal-time plane is null for the full eight-dimensional quadrature -/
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


def box (p : ℕ) := {x : Points 2 | ∀ i a, -((p:ℝ)+1) < x i a ∧ x i a < (p:ℝ)+1}

theorem open_box (p : ℕ) : IsOpen (box p) := by
  have e : box p = ⋂ i : Fin 2, ⋂ a : Axis,
      {x : Points 2 | x i a ∈ Ioo (-((p:ℝ)+1)) ((p:ℝ)+1)} := by
    ext x
    simp [box]
  rw [e]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro a
  exact isOpen_Ioo.preimage (show Continuous fun x : Points 2 => x i a by fun_prop)

def Guard (t : WilsonFamily.SeparatedTest 2) (f : C(Points 2, ℝ)) :=
  EqOn f 1 (tsupport t) ∧ HasCompactSupport f ∧ ∀ x, 0 ≤ f x

theorem guard_in (t : WilsonFamily.SeparatedTest 2)
    (fit : (family g slope).suitable p t) :
    ∃ f : C(Points 2, ℝ), Guard t f ∧ tsupport f ⊆ box p := by
  obtain ⟨f,one,compact,sub,range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    t.hasCompactSupport.isCompact (open_box p)
      (show tsupport t ⊆ box p from fun x hx => (box_iff g slope t p).mp fit x hx)
  exact ⟨f,⟨one,compact,fun x => (range x).1⟩,sub⟩

def pad (f : C(Points 2, ℝ)) (J : ℕ) (x : Points 2) :=
  f x * (2 / (1 + (J:ℝ)*‖openClock x‖))

theorem pad_cont (f : C(Points 2, ℝ)) (J : ℕ) : Continuous (pad f J) :=
  f.continuous.mul (continuous_const.div
    (continuous_const.add (openClock_cont.norm.const_mul _)) (fun _ => by positivity))

theorem pad_limit {t : WilsonFamily.SeparatedTest 2} {f : C(Points 2, ℝ)}
    (h : Guard t f) : Tendsto (fun J => ∫ x, pad f J x) atTop (𝓝 0) := by
  rw [← integral_zero (α := Points 2) (μ := volume) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun x => f x * 2)
    (fun J => (pad_cont f J).aestronglyMeasurable)
    ((f.continuous.integrable_of_hasCompactSupport h.2.1).mul_const 2)
  · intro J
    filter_upwards with x
    have fx := h.2.2 x
    unfold pad
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ fx
    exact div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))
  filter_upwards [openClock_nonzero_ae] with x hx
  have top := tendsto_atTop_add_const_left atTop (1:ℝ)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hx))
  simpa only [pad,mul_zero] using
    (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop top).const_mul (f x)

theorem pad_large {t : WilsonFamily.SeparatedTest 2} {f : C(Points 2, ℝ)}
    (h : Guard t f) {J : ℕ} {x : Points 2} (hx : x ∈ tsupport t)
    (small : (J:ℝ)*‖openClock x‖ ≤ 1) : 1 ≤ pad f J x := by
  have eq : f x = 1 := h.1 hx
  rw [pad,eq,one_mul,le_div_iff₀ (by positivity)]
  linarith

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
