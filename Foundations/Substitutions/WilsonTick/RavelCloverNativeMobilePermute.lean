import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileTight

/-! # Transporting all plaquette spectators without dropping reversed orientations -/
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


open scoped ComplexConjugate

def orient (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

theorem orient_norm (b : Bool) (z : ℂ) : ‖orient b z‖ = ‖z‖ := by
  cases b <;> simp [orient]

theorem oriented_shift (σ : Equiv.Perm Axis) (u : Directions) (x w : Site L) :
    ∃ b : Bool, ∃ f : Directions, ∀ U : Configuration g L,
      (family g slope).insertion N p (basis (plaq u)) x (permuteConf σ (shiftConf w U)) =
        orient b (plaqTrace f (permuteSite σ x + w) U) := by
  obtain ⟨f,eq|eq⟩ := orient_trace (g := g) σ u x
  · refine ⟨false,f,fun U => (face_value u x (permuteConf σ (shiftConf w U))).trans ?_⟩
    rw [eq]
    simp only [plaqTrace,plaquette_shift,orient,Bool.false_eq_true,if_false]
  · refine ⟨true,f,fun U => (face_value u x (permuteConf σ (shiftConf w U))).trans ?_⟩
    rw [eq]
    simp only [plaqTrace,plaquette_shift,orient,if_true]

theorem rotated_anchor (hz : 0 < traceNormalization g slope N)
    (σ : Equiv.Perm Axis) (x w : Site L) (U : Configuration g L) :
    (family g slope).insertion N p (basis none) x (permuteConf σ (shiftConf w U)) =
      (family g slope).insertion N p (basis none) (permuteSite σ x + w) U := by
  refine (insertion_exact hz x (permuteConf σ (shiftConf w U))).trans (Eq.trans ?_ (insertion_exact hz (permuteSite σ x+w) U).symm)
  exact congrArg (fun r => Complex.ofReal (scale g slope N p * (r - sliceMean (law g slope N p))))
    ((clover_permute σ x (shiftConf w U)).trans (clover_shift (permuteSite σ x) w U))

theorem rotate_shift_law (σ : Equiv.Perm Axis) (w : Site L)
    (F : Configuration g L → ℂ) (cont : Continuous F) :
    ∫ U, F (permuteConf σ (shiftConf w U)) ∂law g slope N p =
      ∫ U, F U ∂law g slope N p := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have eq : ∫ U, F (permuteConf σ U) ∂law g slope N p =
      ∫ U, F U ∂law g slope N p := permute_complex σ (W.beta N p) W.haar F cont
  refine Eq.trans ?_ eq
  let Q := F ∘ permuteConf σ
  have cq : Continuous Q := cont.comp (permuteConf_continuous σ)
  change ∫ U, Q (shiftConf w U) ∂law g slope N p = ∫ U, Q U ∂law g slope N p
  rw [← integral_map (shiftConf_continuous w).measurable.aemeasurable cq.aestronglyMeasurable]
  unfold law
  rw [wilsonLaw_map_shiftConf]

theorem moved_entry (hs : 0 < slope) (v : Letters d) (z : Sites g slope N p d)
    (σ : Equiv.Perm Axis) (w : Site L) :
    entry g slope v N p z =
      ∫ U, ∏ j, (family g slope).insertion N p (basis (v j)) (z j)
        (permuteConf σ (shiftConf w U)) ∂law g slope N p := by
  let F := fun U : Configuration g L =>
    ∏ j, (family g slope).insertion N p (basis (v j)) (z j) U
  have c : Continuous F := continuous_finsetProd _ fun j _ =>
    (regular g hs).continuous N p _ (z j)
  exact (rotate_shift_law σ w F c).symm

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
