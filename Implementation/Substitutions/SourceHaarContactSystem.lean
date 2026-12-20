import Implementation.Substitutions.SourceHaarObservables
import Foundations.Substitutions.Geometry.ExactContactMeasure

/-! Exact contact refinement for the existing literal return witnesses.
The sign and global return phase are derived from the two definitions; the
forward overlap graph is not silently substituted for the incoming contact
graph. The same construction applies to every SourceData. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory
open scoped ENNReal

namespace SourcePairReturn

def seedContactDisplacement (p : SourceData) (s : SeedWitness p) : PQ p :=
  ⟨-(s.state.displacement+s.globalReturn), (sourceLocalizedGroup p).neg_mem
    ((sourceLocalizedGroup p).add_mem s.mem_return s.globalReturn_mem)⟩

theorem seed_phaseWindow_eq_contact (p : SourceData) (s : SeedWitness p) :
    phaseWindow p s.state s.globalReturn =
      (sourceTiling p).contact (seedContactDisplacement p s) s.plus.label s.minus.label := by
  ext z
  change (z ∈ ptile p s.plus.label ∧
      z + sourceArithmeticEmbedding p (s.state.displacement+s.globalReturn) ∈ ptile p s.minus.label) ↔
    (z ∈ ptile p s.plus.label ∧
      z - sourceArithmeticEmbedding p (-(s.state.displacement+s.globalReturn)) ∈ ptile p s.minus.label)
  rw [map_neg, sub_neg_eq_add]

/-- Exact overlap-volume equations, in the full Archimedean–adic carrier,
for a finite actual source seed. The incoming occurrences are all retained.
Neither a tiling conclusion nor null contact mass is assumed. -/
theorem seed_contact_mass_eq (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (s : SeedWitness p) :
    μ (phaseWindow p s.state s.globalReturn) =
      ∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = s.plus.label),
        ∑ j ∈ Finset.univ.filter (fun j : pE p => pletter p j = s.minus.label),
          ENNReal.ofReal p.domain.β⁻¹ * μ ((sourceTiling p).contact
            ((sourceTiling p).nbTarget (seedContactDisplacement p s) i j).1
            (pparent p i) (pparent p j)) := by
  rw [seed_phaseWindow_eq_contact]
  simpa only [sourceTiling, p.lam_eq] using
    (sourceTiling p).measure_contact_eq μ (seedContactDisplacement p s) s.plus.label s.minus.label

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
