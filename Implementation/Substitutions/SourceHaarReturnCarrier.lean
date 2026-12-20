import Implementation.Substitutions.SourcePairReturnMeasure
import Foundations.Substitutions.Geometry.ExactHaarBalance

/-!
# Haar windows retaining the global return phase

The internal separation of the two original-source occurrences is q + R,
where q is local physical separation and R is the GLOBAL return translation.
Setting R to zero before taking a justified limit would measure a different
pair. All indexed branches below retain it.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.Spectral
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

theorem source_haar_image_exact (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (U : Set (PT p)) (hU : MeasurableSet U) :
    μ (sourceΦ p '' U) = ENNReal.ofReal p.domain.β⁻¹ * μ U := by
  simpa only [sourceTiling, p.lam_eq] using (sourceTiling p).haar_image_exact μ U hU

theorem source_joint_inflate_measurePreserving (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun z : PT p × ℝ => (sourceΦ p z.1, p.domain.β * z.2))
      (μ.prod volume) (μ.prod volume) := by
  simpa only [sourceTiling, p.lam_eq] using
    (sourceTiling p).joint_inflate_measurePreserving μ

/-- The preceding Haar statements have an actual measure, constructed
uniformly from the existing completed return-carrier geometry. -/
theorem source_haar_return_geometry (p : SourceData) :
    ∃ μ : Measure (PT p), μ.IsAddHaarMeasure ∧
      (∀ U : Set (PT p), MeasurableSet U →
        μ (sourceΦ p '' U) = ENNReal.ofReal p.domain.β⁻¹ * μ U) ∧
      MeasurePreserving (fun z : PT p × ℝ => (sourceΦ p z.1, p.domain.β * z.2))
        (μ.prod volume) (μ.prod volume) := by
  obtain ⟨μ, hμ, _⟩ := (sourceTiling p).exists_haar_data
  letI := hμ
  exact ⟨μ, hμ, source_haar_image_exact p μ, source_joint_inflate_measurePreserving p μ⟩

namespace SourcePairReturn

theorem embedding_beta (p : SourceData) (q : QCoordinateState p.rel.length) :
    sourceArithmeticEmbedding p (rationalBetaMul p.ring q) =
      sourceΦ p (sourceArithmeticEmbedding p q) := by
  apply Subtype.ext
  change sourceGammaTranslation p (rationalBetaMul p.ring q) =
    sourceMTInflate p (sourceGammaTranslation p q)
  rw [rationalBetaMul_eq_ratAct, sourceGammaTranslation_ratAct]

/-- This is a window in the COMPLETED internal carrier, including its adic
coordinates, with the actual source phase separation q + R. -/
noncomputable def phaseWindow (p : SourceData) (s : State p)
    (globalReturn : QCoordinateState p.rel.length) : Set (PT p) :=
  {z | z ∈ ptile p s.plus ∧
    z + sourceArithmeticEmbedding p (s.displacement + globalReturn) ∈ ptile p s.minus}

theorem phaseWindow_isClosed (p : SourceData) (s : State p)
    (r : QCoordinateState p.rel.length) : IsClosed (phaseWindow p s r) :=
  (ptile_compact p s.plus).isClosed.inter
    ((ptile_compact p s.minus).isClosed.preimage (continuous_id.add continuous_const))

theorem phaseWindow_isCompact (p : SourceData) (s : State p)
    (r : QCoordinateState p.rel.length) : IsCompact (phaseWindow p s r) :=
  (ptile_compact p s.plus).of_isClosed_subset (phaseWindow_isClosed p s r)
    (fun _ h => h.1)

noncomputable def windowBranch (p : SourceData) (i : pE p) (z : PT p) : PT p :=
  sourceArithmeticEmbedding p (digitQ p ((pL p).get i)) + sourceΦ p z

theorem child_total_phase (p : SourceData) (s : State p)
    (r : QCoordinateState p.rel.length) (ij : pE p × pE p) :
    sourceArithmeticEmbedding p ((child p s ij).displacement + rationalBetaMul p.ring r) =
      sourceΦ p (sourceArithmeticEmbedding p (s.displacement + r)) +
        sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.2)) -
        sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.1)) := by
  have hq : (child p s ij).displacement + rationalBetaMul p.ring r =
      rationalBetaMul p.ring (s.displacement+r) +
        digitQ p ((pL p).get ij.2) - digitQ p ((pL p).get ij.1) := by
    dsimp only [child]
    rw [rationalBetaMul_add]
    abel
  rw [hq, map_sub, map_add, embedding_beta]

/-- Every existing indexed child transports the ENTIRE old internal window
into its new window, with the same global-return update as its literal seed.
The transported window is not silently replaced by the larger target window. -/
theorem windowBranch_subset (p : SourceData) (s : State p)
    (r : QCoordinateState p.rel.length) (ij : pE p × pE p) (hp : Parents s ij) :
    windowBranch p ij.1 '' phaseWindow p s r ⊆
      phaseWindow p (child p s ij) (rationalBetaMul p.ring r) := by
  rintro _ ⟨z, hz, rfl⟩
  constructor
  · apply (sourceTiling p).branch_sub ij.1
    refine ⟨z, ?_, rfl⟩
    change z ∈ ptile p (pparent p ij.1)
    rw [hp.1]
    exact hz.1
  · have hm : sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.2)) +
        sourceΦ p (z + sourceArithmeticEmbedding p (s.displacement+r)) ∈
          ptile p (pletter p ij.2) := by
      apply (sourceTiling p).branch_sub ij.2
      refine ⟨z + sourceArithmeticEmbedding p (s.displacement+r), ?_, rfl⟩
      change _ ∈ ptile p (pparent p ij.2)
      rw [hp.2]
      exact hz.2
    change windowBranch p ij.1 z +
      sourceArithmeticEmbedding p ((child p s ij).displacement + rationalBetaMul p.ring r) ∈ _
    rw [child_total_phase]
    have he : windowBranch p ij.1 z +
        (sourceΦ p (sourceArithmeticEmbedding p (s.displacement+r)) +
          sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.2)) -
          sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.1))) =
        sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.2)) +
          sourceΦ p (z + sourceArithmeticEmbedding p (s.displacement+r)) := by
      simp only [windowBranch, map_add]
      abel
    rw [he]
    exact hm

theorem windowBranch_measure (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (i : pE p) (U : Set (PT p)) (hU : MeasurableSet U) :
    μ (windowBranch p i '' U) = ENNReal.ofReal p.domain.β⁻¹ * μ U := by
  have he : windowBranch p i '' U =
      (fun z => sourceArithmeticEmbedding p (digitQ p ((pL p).get i)) + z) ''
        (sourceΦ p '' U) := by rw [Set.image_image]; rfl
  rw [he, Set.image_add_left, measure_preimage_add, source_haar_image_exact p μ U hU]

theorem seed_phase_identity (p : SourceData) (s : SeedWitness p) :
    s.state.displacement + s.globalReturn = wordQ p s.minus.pre - wordQ p s.plus.pre := by
  change (wordQ p s.minus.pre - wordQ p s.plus.pre - s.globalReturn) + s.globalReturn = _
  exact sub_add_cancel _ _

theorem seed_window_extend (p : SourceData) (s : SeedWitness p)
    (ij : pE p × pE p) (hp : Parents s.state ij) :
    windowBranch p ij.1 '' phaseWindow p s.state s.globalReturn ⊆
      phaseWindow p (s.extend ij hp).state (s.extend ij hp).globalReturn := by
  rw [SeedWitness.extend_state, SeedWitness.extend_globalReturn]
  exact windowBranch_subset p s.state s.globalReturn ij hp

/-- The overlap cell is rebased to (0,m). Its position is still recorded by
the original indexed edge, rather than discarded from the history. -/
def haarTube (p : SourceData) (U : Set (PT p)) (m : ℝ) : Set (PT p × ℝ) :=
  U ×ˢ Set.Ioo 0 m

theorem haarTube_measure (p : SourceData) (μ : Measure (PT p)) (U : Set (PT p)) (m : ℝ) :
    (μ.prod volume) (haarTube p U m) = μ U * ENNReal.ofReal m := by
  rw [haarTube, Measure.prod_prod, Real.volume_Ioo, sub_zero]

/-- Literal local occurrence indices use the same word-prefix embedding as
the existing global prefix/suffix edge table. -/
noncomputable def prefixWindowBranch (p : SourceData) (a : Fin p.N) (j : ℕ)
    (z : PT p) : PT p :=
  sourceArithmeticEmbedding p (wordQ p ((p.sigma a).take j)) + sourceΦ p z

theorem prefixWindowBranch_measure (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (a : Fin p.N) (j : ℕ) (U : Set (PT p)) (hU : MeasurableSet U) :
    μ (prefixWindowBranch p a j '' U) = ENNReal.ofReal p.domain.β⁻¹ * μ U := by
  have he : prefixWindowBranch p a j '' U =
      (fun z => sourceArithmeticEmbedding p (wordQ p ((p.sigma a).take j)) + z) ''
        (sourceΦ p '' U) := by rw [Set.image_image]; rfl
  rw [he, Set.image_add_left, measure_preimage_add, source_haar_image_exact p μ U hU]

private theorem list_ofReal_sum {X : Type*} (xs : List X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (xs.map (fun x => ENNReal.ofReal (f x))).sum = ENNReal.ofReal ((xs.map f).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs : 0 ≤ (xs.map f).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact hf x
    simp only [List.map_cons, List.sum_cons, ih, ENNReal.ofReal_add (hf x) hs]

/-- Genuine completed-carrier Haar history mass, summed over ALL literal
occurrence pairs. These are indexed pieces: target nodes are not deduplicated.
The inverse internal scale cancels the inflated physical cell mass exactly. -/
theorem indexed_haar_mass_conservation (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (U : Set (PT p)) (hU : MeasurableSet U) (s : State p) :
    ((PairedOccurrenceEnumeration.overlappingChildren (intervalGeometry p) (intervalState p s)).map
      (fun e => (μ.prod volume) (haarTube p
        (prefixWindowBranch p s.plus e.1.1 '' U)
        (PairedOccurrenceEnumeration.stateMass (intervalGeometry p) e.2)))).sum =
      (μ.prod volume) (haarTube p U (overlapMass p s)) := by
  simp_rw [haarTube_measure, prefixWindowBranch_measure p μ _ _ U hU]
  have hm (e : (ℕ × ℕ) × PairedOccurrenceEnumeration.PairState (Fin p.N) ℝ) :
      0 ≤ PairedOccurrenceEnumeration.stateMass (intervalGeometry p) e.2 := le_max_left _ _
  rw [List.sum_map_mul_left, list_ofReal_sum _ _ hm,
    indexed_mass_conservation, ENNReal.ofReal_mul (by linarith [p.domain.one_lt])]
  have hβ : p.domain.β ≠ 0 := ne_of_gt (lt_trans zero_lt_one p.domain.one_lt)
  have hcancel : ENNReal.ofReal p.domain.β⁻¹ * ENNReal.ofReal p.domain.β = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one p.domain.one_lt))),
      inv_mul_cancel₀ hβ, ENNReal.ofReal_one]
  calc
    _ = (ENNReal.ofReal p.domain.β⁻¹ * ENNReal.ofReal p.domain.β) *
        μ U * ENNReal.ofReal (overlapMass p s) := by ring
    _ = μ U * ENNReal.ofReal (overlapMass p s) := by rw [hcancel, one_mul]

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
