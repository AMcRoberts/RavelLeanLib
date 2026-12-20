/- Ravel Project, various models
The critical volume bound on the actual right quotient, uniform in the
representative of either compact unipotent orbit. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.HaarShift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti NumberField Set
open scoped ENNReal
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

def rootChart (S : Set (Global F)) := thick (localRoot hv) (oppositePatch hv S)

variable [T2Space (Global F)]
theorem central_compact {S : Set (Global F)} (hs : IsCompact S) :
    IsCompact (centralPatch hv S) := by
  have e : centralPatch hv S = S ∩ ⋂ t : ℝ, {g | g * expand hv t = expand hv t * g} := by
    ext; simp [centralPatch]
  rw [e]
  exact hs.inter_right (isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))

theorem opposite_compact {S : Set (Global F)} (hs : IsCompact S) :
    IsCompact (oppositePatch hv S) :=
  thick_compact _ (reverse_cont hv) (central_compact hv hs)

theorem chart_compact {S : Set (Global F)} (hs : IsCompact S) :
    IsCompact (rootChart hv S) :=
  thick_compact _ (root_cont hv) (opposite_compact hv hs)

variable [LocallyCompactSpace (Global F)] [SecondCountableTopology (Global F)]
    [MeasurableSpace (Global F)] [BorelSpace (Global F)]
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    (dg : Measure (Global F)) [dg.IsHaarMeasure] [dg.InnerRegular]
    (m : Measure (Ambient F)) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    [SMulInvariantMeasure (Global F) (Ambient F) m]

set_option maxHeartbeats 600000 in
theorem adelic_volume (r : Parabolic) [CompactSpace (Orbit F r)]
    {S : Set (Global F)} (hs : IsCompact S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : Orbit F r,
      (dg.inv.restrict (rootChart hv S)).map
        (fun b => (b * expand hv (-Real.log n)) • embed F r u) ≤
          ((n:ℝ≥0∞)^4 * C) • m := by
  obtain ⟨C,fin,h⟩ := packed_volume (localRoot hv) (local_law hv) (Discrete.rationalCenter F)
    dg.inv m (root_cont hv) (fun n => expand hv (Real.log n)) (local_scale hv)
    (fun n _ x y z => right_preserved dg _ (by
      rw [map_mul,← expand_neg,expansion_character,root_character,one_mul]))
    (isCompact_range (embed_continuous F r)) (opposite_compact hv hs) (contracted hv S)
  refine ⟨C,fin,fun n hn u => ?_⟩
  rw [expand_neg]
  exact h n hn _ (mem_range_self u)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
