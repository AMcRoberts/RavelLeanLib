import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedPermutation

/-! # The clover and a complex plaquette share a uniform bound in every direction -/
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


open scoped ComplexConjugate

def amplitude (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (y : Site (ravelLattice g slope N p))
    (U : Configuration g (ravelLattice g slope N p)) :=
  scale g slope N p * (cloverEnergy y U - sliceMean (law g slope N p))

theorem face_amplitude (hz : 0 < traceNormalization g slope N) (u : Directions) (x y : Site L) :
    duo g slope N p (plaq u) none x y =
      ∫ U, plaqTrace u x U * (amplitude g slope N p y U : ℂ) ∂law g slope N p := by
  rw [duo_integral]
  apply integral_congr_ae
  filter_upwards with U
  exact congrArg₂ (· * ·) (face_value u x U) (insertion_exact hz y U)

theorem reorient (hz : 0 < traceNormalization g slope N) (σ : Equiv.Perm Axis)
    (u : Directions) (x y : Site L) :
    ∃ w : Directions, ‖duo g slope N p (plaq u) none x y‖ =
      ‖duo g slope N p (plaq w) none (permuteSite σ x) (permuteSite σ y)‖ := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let F := fun U : Configuration g L => plaqTrace u x U * (amplitude g slope N p y U : ℂ)
  have cf : Continuous F := (plaqTrace_continuous _ _).mul
    (Complex.continuous_ofReal.comp (((clover_cont _).sub continuous_const).const_mul _))
  have h : ∫ U, F (permuteConf σ U) ∂law g slope N p = ∫ U, F U ∂law g slope N p :=
    permute_complex σ (W.beta N p) W.haar F cf
  obtain ⟨w,q⟩ := orient_trace (g := g) σ u x
  refine ⟨w,?_⟩
  rw [face_amplitude hz,face_amplitude hz]
  change ‖∫ U, F U ∂law g slope N p‖ = _
  rw [← h]
  rcases q with ok|rev
  · apply congrArg norm
    apply integral_congr_ae
    filter_upwards with U
    simp only [F,amplitude,ok,clover_permute]
  · rw [← Complex.norm_conj (∫ U, F (permuteConf σ U) ∂law g slope N p),← integral_conj]
    apply congrArg norm
    apply integral_congr_ae
    filter_upwards with U
    simp only [F,amplitude,rev,clover_permute,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

theorem face_axis (hg : g.IsSimple) (hs : 0 < slope) {r : ℝ}
    (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ p, ∀ u : Directions, ∀ x y : Site (ravelLattice g slope N p),
      ∀ i : Axis, r ≤ (axisTicks (x-y) i:ℝ)/(2*((N:ℝ)+2)) →
      ‖duo g slope N p (plaq u) none x y‖ ≤ B := by
  obtain ⟨B,_,bd⟩ := mixed_strip hg hs rp fit
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨B,?_⟩
  filter_upwards [bd,env] with N h e p u x y i hi
  let σ := Equiv.swap timeAxis i
  obtain ⟨w,hw⟩ := reorient e.2.2.1 σ u x y
  rw [hw]
  apply h p _ _ (by simp [plaq]) (.inl rfl)
  have q : tickDistance (permuteSite σ x - permuteSite σ y) = axisTicks (x-y) i := by
    have a : (permuteSite σ x - permuteSite σ y) timeAxis = (x-y) i := by
      change x (σ.symm timeAxis) - y (σ.symm timeAxis) = x i - y i
      simp [σ]
    simp only [tickDistance,siteTime,a,axisTicks]
  unfold Gap
  rw [q]
  exact (le_div_iff₀' (by positivity : 0 < 2*((N:ℝ)+2))).mp hi

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
