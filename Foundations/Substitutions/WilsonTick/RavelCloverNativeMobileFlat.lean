import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileEdge

/-! # A smooth test absorbs the loss of a few ticks at every extreme spectator -/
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


open scoped ContDiff

def edgeDerivative (t : WilsonFamily.SeparatedTest d) (j : Fin d) : ℕ → Points d → ℂ
  | 0 => t
  | k+1 => fun x => fderiv ℝ (edgeDerivative t j k) x (stepAt j)

theorem edge_smooth (t : WilsonFamily.SeparatedTest d) (j : Fin d) (k : ℕ) :
    ContDiff ℝ ∞ (edgeDerivative t j k) ∧ tsupport (edgeDerivative t j k) ⊆ tsupport t := by
  induction k with
  | zero => exact ⟨t.contDiff,Subset.rfl⟩
  | succ k ih =>
    rw [edgeDerivative]
    exact ⟨(contDiff_infty_iff_fderiv.mp ih.1).2.clm_apply contDiff_const,
      (tsupport_fderiv_apply_subset ℝ _).trans ih.2⟩

theorem edge_estimate (t : WilsonFamily.SeparatedTest d) :
    ∃ B > (0:ℝ), ∀ j : Fin d, ∀ y : Points d, ∀ a : ℝ,
      y+a • stepAt j ∉ tsupport t → ‖t y‖ ≤ B*|a|^8 := by
  have each (j : Fin d) : ∀ᶠ B : ℝ in atTop, ∀ y, ‖edgeDerivative t j 8 y‖ ≤ B := by
    obtain ⟨C,h⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (edge_smooth t j 8).1.continuous.continuousOn
    filter_upwards [eventually_ge_atTop C,eventually_ge_atTop 0] with B b pos y
    by_cases mem : y ∈ tsupport t
    · exact (h y mem).trans b
    rw [image_eq_zero_of_notMem_tsupport (fun h => mem ((edge_smooth t j 8).2 h)),norm_zero]
    exact pos
  obtain ⟨B,bp,all⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr each)).exists
  refine ⟨B,bp,fun j y a out => ?_⟩
  have vanish (k : ℕ) (_ : k < 8) : edgeDerivative t j k (y+a • stepAt j) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => out ((edge_smooth t j k).2 h))
  have q := jet_decay (edgeDerivative t j) (stepAt j)
    (fun k => (contDiff_infty_iff_fderiv.mp (edge_smooth t j k).1).1)
    (fun k x => by rw [edgeDerivative]) bp (all j) vanish 8 0 rfl (-a)
  simpa only [neg_smul,add_neg_cancel_right,abs_neg,edgeDerivative] using q

theorem mobile_flat (fit : (family g slope).suitable p t)
    (clear : ClearSlot i t) (safe : SafeSpan i p t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ ∃ B > (0:ℝ),
      ∀ᶠ N in atTop, ∀ y : Points d, ¬ Mobile i p r (tickPad N) y →
        ‖t y‖ ≤ B / ((N:ℝ)+2)^8 := by
  obtain ⟨r,rp,small,half,res⟩ := reserve_floor fit clear
  obtain ⟨B,bp,est⟩ := edge_estimate t
  refine ⟨r,rp,small,B*8^8,by positivity,?_⟩
  filter_upwards [pad_small rp] with N h y miss
  by_cases mem : y ∈ tsupport t
  · obtain ⟨j,_,out⟩ := boundary_jump h.1 h.2 half (res y mem) miss
    refine (est j y _ (fun hy => out (safe _ hy))).trans_eq ?_
    rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) h.1),tickPad]
    field_simp
    ring
  rw [image_eq_zero_of_notMem_tsupport mem,norm_zero]
  positivity

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
