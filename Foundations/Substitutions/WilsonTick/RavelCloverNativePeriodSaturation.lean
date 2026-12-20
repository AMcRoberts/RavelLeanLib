import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodCeiling

/-! # Escape requires divergence of the native-to-thermal scale ratio -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

variable {j : ℕ}

def factorRatio (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  |scale g slope N p| / (slope * Real.log ((N:ℝ)+2))

def Distinct (X : Track g slope) (m o : ℕ → ℕ) :=
  ∀ᶠ a in nested, Function.Injective (X.sites (m a.2) (o a.1))

theorem distinct_of_times (L : Joint g slope m o F G) (X : Track g slope)
    (sep : Function.Injective X.time) : Distinct X m o := by
  obtain ⟨_,_,_,_,w⟩ := windows L X sep
  filter_upwards [w 0] with a data
  exact apart_injective (Nat.succ_pos _) data.2.2.1.2

theorem joined_distinct (L : Joint g slope m o F G) (X Y : Track g slope)
    (dx : Distinct X m o) (dy : Distinct Y m o) :
    ∀ᶠ a in nested, Function.Injective
      (join (advance (X.sites (m a.2) (o a.1)) 1) (Y.sites (m a.2) (o a.1))) := by
  filter_upwards [dx,dy,X.placed L,Y.fits L] with a ix iy placed fy
  apply join_injective _ fy _ iy
  · intro i
    obtain ⟨eq,fit⟩ := placed i
    have hl : siteTime (X.sites (m a.2) (o a.1) i) + 1 <
        (ravelLattice g slope (m a.2) (o a.1)).val := by
      rw [show (ravelLattice g slope (m a.2) (o a.1)).val = _ from
        ravel_lattice_even slope (m a.2) (o a.1)]
      omega
    rw [advance,forward_time _ hl]
    omega
  · exact fun _ _ e => ix (add_right_cancel e)

theorem cost_factor (C : ℝ) (N p : ℕ) :
    unitCost g slope C N p = C * factorRatio g slope N p := by
  rw [unitCost,factorRatio,mul_div_assoc]

theorem separated_bound (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ∃ C > 0, ∀ (T : Family g slope) i j, Distinct (T i) m o → Distinct (T j) m o →
      ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
        ‖readWord T N p i j‖ ≤
          (C * factorRatio g slope N p)^((T i).arity+(T j).arity) := by
  obtain ⟨C,cp,cap⟩ := moment_ceiling hg hs
  refine ⟨C,cp,fun T i j di dj => ?_⟩
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually cap,
    joined_distinct L _ _ di dj] with a cost inj
  dsimp only
  rw [← cost_factor]
  exact cost _ _ _ inj

theorem ratio_nn (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) :
    0 ≤ factorRatio g slope N p := div_nonneg (abs_nonneg _) (mul_nonneg hs.le
      (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le)

theorem loss_ratio (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {row base : ℕ → Law} {ν P : Law} (h : Built T m o row base ν P)
    (inj : Distinct (T i) m o) (lost : slack ν (i+1) = 0) :
    Tendsto (fun a : ℕ × ℕ => factorRatio g slope (m a.2) (o a.1)) nested atTop := by
  obtain ⟨C,cp,bd⟩ := separated_bound hg hs L
  have diverge := ((h.alternative i).resolve_left (not_lt.mpr lost.le)).2
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [bd T i i inj inj,
    diverge.eventually_gt_atTop ((C*R)^((T i).arity+(T i).arity))] with a small big
  apply le_of_not_gt
  intro lt
  exact big.not_ge (((Complex.re_le_norm _).trans small).trans
    (pow_le_pow_left₀ (mul_nonneg cp.le (ratio_nn g hs _ _)) (mul_le_mul_of_nonneg_left lt.le cp.le) _))

theorem recovery_of_recurrence (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {row base : ℕ → Law} {ν P : Law} (h : Built T m o row base ν P)
    (di : Distinct (T i) m o) (dj : Distinct (T j) m o)
    (bounded : ¬ Tendsto (fun a : ℕ × ℕ => factorRatio g slope (m a.2) (o a.1)) nested atTop) :
    Iterated m o (fun N p => readWord T N p i j)
      ((∫ x, readout ν (i+1) x * readout ν (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ) := by
  apply h.iterated hg hs L
  · exact (h.alternative i).resolve_right (fun z => bounded (loss_ratio hg hs L h di z.1))
  · exact (h.alternative j).resolve_right (fun z => bounded (loss_ratio hg hs L h dj z.1))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.loss_ratio
