import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedAbsorb

/-! # Eight derivatives normal to the equal-time plane suffice for uncut convergence -/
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


open scoped ContDiff

def direction : Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => if i = 1 ∧ a = timeAxis then 1 else 0

def jet (t : WilsonFamily.SeparatedTest 2) : ℕ → Points 2 → ℂ
  | 0 => t
  | k+1 => fun x => fderiv ℝ (jet t k) x direction

theorem jet_smooth (t : WilsonFamily.SeparatedTest 2) (k : ℕ) :
    ContDiff ℝ ∞ (jet t k) ∧ HasCompactSupport (jet t k) := by
  induction k with
  | zero => exact ⟨t.contDiff,t.hasCompactSupport⟩
  | succ k ih =>
    rw [jet]
    exact ⟨(contDiff_infty_iff_fderiv.mp ih.1).2.clm_apply contDiff_const,
      ih.2.fderiv_apply ℝ direction⟩

def FlatJet (t : WilsonFamily.SeparatedTest 2) :=
  ∀ y : Points 2, y 1 timeAxis = y 0 timeAxis → ∀ k : ℕ, k < 8 → jet t k y = 0

theorem jet_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → ℂ) (v : E) (diff : ∀ k, Differentiable ℝ (F k))
    (step : ∀ k x, F (k+1) x = fderiv ℝ (F k) x v) {y : E}
    {B : ℝ} (bp : 0 < B) (cap : ∀ x, ‖F 8 x‖ ≤ B)
    (vanish : ∀ k : ℕ, k < 8 → F k y = 0) (n k : ℕ) (total : k+n=8) (a : ℝ) :
    ‖F k (y + a • v)‖ ≤ B*|a|^n := by
  induction n generalizing k a with
  | zero =>
    rw [pow_zero,mul_one,show k = 8 by omega]
    exact cap _
  | succ n ih =>
    let f : ℝ → E := fun u => y + (u*a) • v
    have d (u : ℝ) : HasDerivAt f (a • v) u := by
      simpa only [id_eq,one_mul,f] using
        (((hasDerivAt_id' u).mul_const a).smul_const v).const_add y
    have hd (u : ℝ) :
        HasDerivAt (F k ∘ f) (a • F (k+1) (f u)) u := by
      have q := diff k (f u)
      simpa only [map_smul,step k] using q.hasFDerivAt.comp_hasDerivAt u (d u)
    have b (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
        ‖a • F (k+1) (f u)‖ ≤ B*|a|^(n+1) := by
      have small : |u*a| ≤ |a| := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le
      rw [norm_smul,Real.norm_eq_abs,pow_succ,← mul_assoc,mul_comm (B*_)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (ih (k+1) (by omega) (u*a)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) small n) bp.le)
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun u _ => (hd u).hasDerivWithinAt) b
    simpa only [Function.comp_apply,f,one_mul,zero_mul,zero_smul,add_zero,vanish k (by omega),sub_zero] using h

theorem flat_eighth {t : WilsonFamily.SeparatedTest 2} (h : FlatJet t) : Eighth t := by
  obtain ⟨C₀,cap⟩ := (jet_smooth t 8).2.isCompact.exists_bound_of_continuousOn
    (jet_smooth t 8).1.continuous.continuousOn
  let B := |C₀|+1
  have bp : 0 < B := by unfold B; positivity
  have top (x) : ‖jet t 8 x‖ ≤ B := by
    by_cases mem : x ∈ tsupport (jet t 8)
    · exact (cap x mem).trans (by unfold B; linarith [le_abs_self C₀])
    rw [image_eq_zero_of_notMem_tsupport mem,norm_zero]
    exact bp.le
  obtain ⟨M,mp,mass⟩ := Recut.test_bounded t
  have rp := radius_pos
  refine ⟨max (B*2^8) (M/traceRadius^8),by positivity,fun x => ?_⟩
  let a := x 1 timeAxis - x 0 timeAxis
  let y := x - a • direction
  have plane : y 1 timeAxis = y 0 timeAxis := by
    change x 1 timeAxis - a * direction 1 timeAxis = x 0 timeAxis - a * direction 0 timeAxis
    simp [direction,a]
  have est := jet_decay (jet t) direction (fun k => (contDiff_infty_iff_fderiv.mp (jet_smooth t k).1).1)
    (fun k x => by rw [jet]) bp top (h y plane) 8 0 rfl a
  rw [show y+a • direction=x by unfold y; abel,jet] at est
  rw [openClock,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases le_total traceRadius (clockDistance x/2) with far|near
  · rw [min_eq_left far]
    exact (mass x).trans ((div_le_iff₀ (by positivity : 0 < traceRadius^8)).mp (le_max_right _ _))
  rw [min_eq_right near]
  refine est.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  change B * |a|^8 ≤ B * 2^8 * (|a|/2)^8
  exact le_of_eq (by ring)

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
