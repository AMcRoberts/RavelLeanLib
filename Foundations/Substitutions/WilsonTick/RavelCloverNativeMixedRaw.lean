import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedGap

/-! # The coupling-dependent bound down to the innermost time ticks -/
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


theorem raw_read (hz : 0 < traceNormalization g slope N)
    (hs : traceNormalization g slope N ≤ scale g slope N p)
    (a : Letter) (ha : a ≠ some none) (x : Site L) (U : Configuration g L) :
    ‖(family g slope).insertion N p (basis a) x U‖ ≤
      max ((g.n:ℝ)+1) (24*scale g slope N p) := by
  have := law_prob g slope N p
  have mn : 0 ≤ sliceMean (law g slope N p) := integral_nonneg fun V => symE_nonnegative _ _
  have mean : sliceMean (law g slope N p) ≤ 24 := by
    have q := integral_mono (μ := law g slope N p)
      ((symE_continuous 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (24:ℝ)) (symE_bounded _)
    simpa [sliceMean] using q
  have sp := hz.trans_le hs
  rcases canonical ha with (rfl|rfl)|⟨u,rfl⟩
  · have q : (family g slope).insertion N p (basis none) x U =
        ((scale g slope N p * (cloverEnergy x U - sliceMean (law g slope N p)) : ℝ) : ℂ) :=
      insertion_exact hz x U
    rw [q,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos sp,mul_comm]
    obtain ⟨lo,hi⟩ := clover_range x U
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) sp.le).trans
      (le_max_right _ _)
  · rw [trace_eval,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hz,mul_comm]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (abs_le.mpr ⟨by linarith [symE_nonnegative x U],
      by linarith [symE_bounded x U]⟩) hs hz.le (by norm_num)
  · rw [face_value]
    exact (plaqTrace_norm_le _ _ _).trans (le_max_left _ _)

theorem raw_pair (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ A > (0:ℝ), ∀ᶠ N in atTop, ∀ p, ∀ a b : Letter, a ≠ some none → b ≠ some none →
      ∀ x y : Site (ravelLattice g slope N p),
        ‖duo g slope N p a b x y‖ ≤ A*((N:ℝ)+2)^8 := by
  obtain ⟨K,kp,cap⟩ := scale_bounds hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  let A := ((g.n:ℝ)+1)^2 + 24^2*K
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [cap,env] with N h e p a b ha hb x y
  have hz := e.2.2.1
  have sp := (h p).2.2.1
  let B := max ((g.n:ℝ)+1) (24*scale g slope N p)
  have bp : 0 ≤ B := (by positivity : 0 ≤ (g.n:ℝ)+1).trans (le_max_left _ _)
  have est : B^2 ≤ A*((N:ℝ)+2)^8 := by
    have u := one_le_pow₀ (n := 8) (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ (N:ℝ)+2)
    unfold B A
    rw [add_mul]
    rcases max_choice ((g.n:ℝ)+1) (24*scale g slope N p) with eq|eq
    · rw [eq]
      exact (le_mul_of_one_le_right (sq_nonneg _) u).trans (le_add_of_nonneg_right (by positivity))
    · rw [eq,mul_pow]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h p).2.2.2 (by positivity)
  rw [duo_integral]
  have := law_prob g slope N p
  refine le_trans ?_ est
  have aux (U : Configuration g (ravelLattice g slope N p)) : ‖(family g slope).insertion N p (basis a) x U *
      (family g slope).insertion N p (basis b) y U‖ ≤ B^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul (raw_read hz sp a ha x U) (raw_read hz sp b hb y U) (norm_nonneg _) bp
  simpa using norm_integral_le_of_norm_le_const (μ := law g slope N p) (Eventually.of_forall aux)

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
