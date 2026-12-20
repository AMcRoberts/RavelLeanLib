import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedLimit

/-! # Axis changes transport a plaquette trace or its complex conjugate -/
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

theorem permute_complex {l : ℕ+} (σ : Equiv.Perm Axis) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (F : Configuration g l → ℂ)
    (c : Continuous F) :
    ∫ U, F (permuteConf σ U) ∂wilsonLaw g l β haar =
      ∫ U, F U ∂wilsonLaw g l β haar := by
  let μ := wilsonLaw g l β haar
  have i : Integrable F μ := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun U => F (permuteConf σ U)) μ :=
    (c.comp (permuteConf_continuous σ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · exact (integral_re j).symm.trans ((wilsonLaw_integral_permute σ β haar
      (fun U => (F U).re)).trans (integral_re i))
  · exact (integral_im j).symm.trans ((wilsonLaw_integral_permute σ β haar
      (fun U => (F U).im)).trans (integral_im i))

theorem orient_trace {l : ℕ+} (σ : Equiv.Perm Axis) (u : Directions) (x : Site l) :
    ∃ w : Directions, (∀ U : Configuration g l,
      plaqTrace u x (permuteConf σ U) = plaqTrace w (permuteSite σ x) U) ∨
      (∀ U : Configuration g l,
      plaqTrace u x (permuteConf σ U) = conj (plaqTrace w (permuteSite σ x) U)) := by
  have h (U : Configuration g l) :
      plaquette (permuteConf σ U) x u.val.1 u.val.2 =
      plaquette U (permuteSite σ x) (σ u.val.1) (σ u.val.2) := by
    simp only [plaquette,permuteConf,permuteSite_step]
  rcases lt_or_gt_of_ne (σ.injective.ne (ne_of_lt u.property)) with pos|neg
  · refine ⟨⟨(σ u.val.1,σ u.val.2),pos⟩,.inl fun U => ?_⟩
    rw [plaqTrace,h]
    rfl
  · refine ⟨⟨(σ u.val.2,σ u.val.1),neg⟩,.inr fun U => ?_⟩
    have inv : plaquette U (permuteSite σ x) (σ u.val.1) (σ u.val.2) =
        (plaquette U (permuteSite σ x) (σ u.val.2) (σ u.val.1))⁻¹ := by
      unfold plaquette
      group
    rw [plaqTrace,h,inv]
    let B := plaquette U (permuteSite σ x) (σ u.val.2) (σ u.val.1)
    change (star (gmat B)).trace = conj (gmat B).trace
    rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,Complex.star_def]

theorem face_value (u : Directions) (x : Site L) (U : Configuration g L) :
    (family g slope).insertion N p (basis (plaq u)) x U = plaqTrace u x U := by
  simp [basis,plaq,traceBasis,family,cloverFamily,criticalFamily,ravelTraceWilsonFamily]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
