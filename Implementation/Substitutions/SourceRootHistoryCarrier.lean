import Implementation.Substitutions.SourceProbabilityReconstruction
import Implementation.Substitutions.SourceOriginalHistoryCarrier

/-!
# Source histories in one ancestral coordinate system

The local plus origin changes at every child. Pull physical cells back to
the ORIGINAL ancestor before comparing histories at different depths. The
internal coordinate remains in the full ancestral adelic tile, including all
adic coordinates. This is an actual source construction, not a fresh copy of
the current state space at each depth.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.Substitutions
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.FiniteAdelicCarrier.Executable
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SourcePairReturn

def SeedWitness.physicalOrigin {p : SourceData} (s : SeedWitness p) : ℝ :=
  p.expanding.value (wordQ p s.plus.pre)

def SeedWitness.rootPhysicalCell {p : SourceData} (s : SeedWitness p) : Set ℝ :=
  (fun x => p.domain.β^s.depth*x-s.physicalOrigin) ⁻¹'
    sourcePhysicalOverlapCell p s.state

def SeedWitness.rootEvent {p : SourceData} (s : SeedWitness p) : Set (PT p × ℝ) :=
  ptile p s.ancestor ×ˢ s.rootPhysicalCell

def SeedWitness.rootToLocal {p : SourceData} (s : SeedWitness p) (z : PT p × ℝ) : PT p × ℝ :=
  (sourceArithmeticEmbedding p (wordQ p s.plus.pre)+(sourceΦ p)^[s.depth] z.1,
    p.domain.β^s.depth*z.2-s.physicalOrigin)

theorem SeedWitness.rootPhysicalCell_measurable {p : SourceData} (s : SeedWitness p) :
    MeasurableSet s.rootPhysicalCell :=
  (measurableSet_Ioo.inter measurableSet_Ioo).preimage
    ((measurable_const.mul measurable_id).sub measurable_const)

theorem SeedWitness.rootEvent_measurable {p : SourceData} (s : SeedWitness p) :
    MeasurableSet s.rootEvent :=
  (ptile_compact p s.ancestor).isClosed.measurableSet.prod s.rootPhysicalCell_measurable

theorem SeedWitness.rootPhysicalCell_measure {p : SourceData} (s : SeedWitness p) :
    volume s.rootPhysicalCell =
      (ENNReal.ofReal p.domain.β⁻¹)^s.depth * ENNReal.ofReal (overlapMass p s.state) := by
  have hβ : 0 < p.domain.β := lt_trans zero_lt_one p.domain.one_lt
  have hb : p.domain.β^s.depth ≠ 0 := pow_ne_zero _ hβ.ne'
  change volume ((fun x => p.domain.β^s.depth*x) ⁻¹'
    ((fun x => x-s.physicalOrigin) ⁻¹' sourcePhysicalOverlapCell p s.state)) = _
  rw [Real.volume_preimage_mul_left hb]
  have ht : (fun x : ℝ => x-s.physicalOrigin) = fun x => -s.physicalOrigin+x := by
    funext x
    ring
  rw [ht,measure_preimage_add,sourcePhysicalOverlapCell_measure]
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hβ.le _)),← inv_pow,
    ENNReal.ofReal_pow (inv_nonneg.mpr hβ.le)]

/-- Same mass as the local ancestral event, now in a COMMON root space. -/
theorem SeedWitness.rootEvent_measure {p : SourceData} (s : SeedWitness p)
    (μ : Measure (PT p)) :
    (μ.prod (volume : Measure ℝ)) s.rootEvent =
      (ENNReal.ofReal p.domain.β⁻¹)^s.depth * μ (ptile p s.ancestor) *
        ENNReal.ofReal (overlapMass p s.state) := by
  rw [SeedWitness.rootEvent,Measure.prod_prod,s.rootPhysicalCell_measure]
  ring

/-- Exact connection with the positioned local event, not just equality of
scalar masses. The same ancestral adelic coordinate is used throughout. -/
theorem SeedWitness.rootToLocal_image {p : SourceData} (s : SeedWitness p) :
    s.rootToLocal '' s.rootEvent =
      occurrenceWindow p s.depth s.ancestor s.plus ×ˢ sourcePhysicalOverlapCell p s.state := by
  have hb : p.domain.β^s.depth ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one p.domain.one_lt))
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨z,x⟩,⟨hz,hx⟩,rfl⟩
    exact ⟨⟨z,hz,rfl⟩,hx⟩
  · rintro ⟨z,x⟩ ⟨⟨w,hw,hz⟩,hx⟩
    refine ⟨(w,(x+s.physicalOrigin)/p.domain.β^s.depth),⟨hw,?_⟩,?_⟩
    · change p.domain.β^s.depth*((x+s.physicalOrigin)/p.domain.β^s.depth)-
        s.physicalOrigin ∈ sourcePhysicalOverlapCell p s.state
      simpa [mul_div_cancel₀ _ hb] using hx
    · apply Prod.ext
      · exact hz
      · change p.domain.β^s.depth*((x+s.physicalOrigin)/p.domain.β^s.depth)-
          s.physicalOrigin = x
        field_simp
        ring

theorem SeedWitness.physicalOrigin_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).physicalOrigin = p.domain.β*s.physicalOrigin+
      p.expanding.value (digitQ p ((pL p).get ij.1)) := by
  change p.expanding.value (wordQ p
    (Foundations.WordSubstitution.substituteWord p.sigma s.plus.pre ++ ((pL p).get ij.1).pre)) = _
  rw [wordQ_append,wordQ_substitute,map_add,p.expanding.beta,p.lam_eq]
  rfl

/-- Exact branch transport in the FULL internal/physical space. The minus
digit determines the new overlap cell; the coordinate change uses the plus
origin. The ancestral adelic point is retained, not resampled. -/
theorem SeedWitness.rootToLocal_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) (z : PT p × ℝ) :
    (s.extend ij parents).rootToLocal z =
      (sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.1))+
          sourceΦ p (s.rootToLocal z).1,
        p.domain.β*(s.rootToLocal z).2-p.expanding.value (digitQ p ((pL p).get ij.1))) := by
  apply Prod.ext
  · change sourceArithmeticEmbedding p (wordQ p
      (Foundations.WordSubstitution.substituteWord p.sigma s.plus.pre ++ ((pL p).get ij.1).pre))+
      (sourceΦ p)^[s.depth+1] z.1 = _
    rw [wordQ_append,wordQ_substitute,map_add,embedding_beta,Function.iterate_succ_apply']
    change sourceΦ p (sourceArithmeticEmbedding p (wordQ p s.plus.pre)) +
      sourceArithmeticEmbedding p (digitQ p ((pL p).get ij.1)) +
      sourceΦ p ((sourceΦ p)^[s.depth] z.1) = _
    simp only [SeedWitness.rootToLocal,map_add]
    abel
  · change p.domain.β^(s.depth+1)*z.2-(s.extend ij parents).physicalOrigin = _
    rw [s.physicalOrigin_extend,pow_succ]
    change _ = p.domain.β*(p.domain.β^s.depth*z.2-s.physicalOrigin)-_
    ring

/-- The physical GLOBAL return, pulled to the ancestor, is constant. The
local separation is a different quantity and is not substituted for it. -/
theorem SeedWitness.root_globalReturn_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    p.expanding.value (s.extend ij parents).globalReturn / p.domain.β^(s.extend ij parents).depth =
      p.expanding.value s.globalReturn / p.domain.β^s.depth := by
  rw [s.extend_globalReturn,p.expanding.beta,p.lam_eq]
  change (p.domain.β*p.expanding.value s.globalReturn)/p.domain.β^(s.depth+1) = _
  rw [pow_succ]
  have hb := ne_of_gt (lt_trans zero_lt_one p.domain.one_lt)
  field_simp

/-- The SAME normalized return in the full completed internal carrier.
All stable Archimedean and adic coordinates are retained by this inverse. -/
def SeedWitness.rootInternalReturn {p : SourceData} (s : SeedWitness p) : PT p :=
  ((sourceΦ p).symm)^[s.depth] (sourceArithmeticEmbedding p s.globalReturn)

theorem SeedWitness.rootInternalReturn_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).rootInternalReturn = s.rootInternalReturn := by
  unfold SeedWitness.rootInternalReturn
  rw [s.extend_globalReturn,embedding_beta]
  change ((sourceΦ p).symm)^[s.depth+1]
    (sourceΦ p (sourceArithmeticEmbedding p s.globalReturn)) = _
  rw [Function.iterate_succ_apply,(sourceΦ p).symm_apply_apply]

private theorem word_value (p : SourceData) (w : List (Fin p.N)) :
    p.expanding.value (wordQ p w) = (w.map p.perronData.omega_dual).sum := by
  exact value_rationalize_wordPowerBasisVector_sum p.ring p.perronData
    (finAlphabetTable p.N) p.weight p.expanding w

private theorem word_value_nonneg (p : SourceData) (w : List (Fin p.N)) :
    0 ≤ p.expanding.value (wordQ p w) := by
  rw [word_value]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact (p.perronData.omega_dual_pos a).le

/-- Both bounds follow from the ORIGINAL ordered substitution word. -/
theorem prefix_physical_bounds (p : SourceData) (e : pE p) :
    0 ≤ p.expanding.value (digitQ p ((pL p).get e)) ∧
    p.expanding.value (digitQ p ((pL p).get e)) + p.perronData.omega_dual (pletter p e) ≤
      p.domain.β*p.perronData.omega_dual (pparent p e) := by
  have valid := (finAlphabetTable p.N).mem_steps_decomposition p.sigma (List.get_mem (pL p) e)
  have total := sigma_letters_omega_dual_sum p.sigma p.perronData (pparent p e)
  rw [p.lam_eq] at total
  have equation : p.domain.β*p.perronData.omega_dual (pparent p e) =
      p.expanding.value (wordQ p ((pL p).get e).pre) + p.perronData.omega_dual (pletter p e) +
        p.expanding.value (wordQ p ((pL p).get e).suffix) := by
    rw [word_value,word_value,← total]
    change ((p.sigma ((pL p).get e).parent).map p.perronData.omega_dual).sum = _
    rw [valid]
    simp [List.map_append,List.sum_append,pletter,add_assoc]
  exact ⟨word_value_nonneg p _,by
    have hn := word_value_nonneg p ((pL p).get e).suffix
    change _ + _ ≤ _
    change p.expanding.value (wordQ p ((pL p).get e).pre) + _ ≤ _
    linarith⟩

/-- A child lies in the SAME root cell as its parent. No coincidence exit
is removed, and no current-label or global-return sector is silently reset. -/
theorem SeedWitness.rootPhysicalCell_extend_subset {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).rootPhysicalCell ⊆ s.rootPhysicalCell := by
  have hb : 0 < p.domain.β := lt_trans zero_lt_one p.domain.one_lt
  obtain ⟨hpa,hpb⟩ := prefix_physical_bounds p ij.1
  obtain ⟨hma,hmb⟩ := prefix_physical_bounds p ij.2
  rw [parents.1] at hpb
  rw [parents.2] at hmb
  intro x hx
  change (p.domain.β^(s.depth+1)*x-(s.extend ij parents).physicalOrigin) ∈
    sourcePhysicalOverlapCell p (s.extend ij parents).state at hx
  rw [s.physicalOrigin_extend,s.extend_state] at hx
  change (0 < _ ∧ _ < _) ∧ (_ < _ ∧ _ < _) at hx
  change (0 < p.domain.β^s.depth*x-s.physicalOrigin ∧
      p.domain.β^s.depth*x-s.physicalOrigin < p.perronData.omega_dual s.state.plus) ∧
    (p.expanding.value s.state.displacement < p.domain.β^s.depth*x-s.physicalOrigin ∧
      p.domain.β^s.depth*x-s.physicalOrigin <
        p.expanding.value s.state.displacement+p.perronData.omega_dual s.state.minus)
  have hq := child_physical p s.state ij
  change p.expanding.value (child p s.state ij).displacement = _ at hq
  have hp1 : (child p s.state ij).plus = pletter p ij.1 := rfl
  have hm1 : (child p s.state ij).minus = pletter p ij.2 := rfl
  rw [hp1,hm1,hq] at hx
  rw [pow_succ] at hx
  constructor <;> constructor <;> nlinarith [hx.1.1,hx.1.2,hx.2.1,hx.2.2]

theorem SeedWitness.rootEvent_extend_subset {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).rootEvent ⊆ s.rootEvent :=
  Set.prod_mono Set.Subset.rfl (s.rootPhysicalCell_extend_subset ij parents)

/-- The fixed root phase persists along any literal finite source path,
including a loop returning to the SAME coarse overlap at a different depth. -/
theorem SeedWitness.rootInternalReturn_extendAlong {p : SourceData}
    (es : List (pE p × pE p)) (s t : SeedWitness p) (actualPath : s.extendAlong? es = some t) :
    t.rootInternalReturn = s.rootInternalReturn := by
  induction es generalizing s with
  | nil =>
    have same := Option.some.inj actualPath
    cases same
    rfl
  | cons ij es ih =>
    simp only [SeedWitness.extendAlong?] at actualPath
    split_ifs at actualPath with parents
    rw [ih (s.extend ij parents) actualPath,s.rootInternalReturn_extend]

theorem SeedWitness.rootEvent_extendAlong_subset {p : SourceData}
    (es : List (pE p × pE p)) (s t : SeedWitness p) (actualPath : s.extendAlong? es = some t) :
    t.rootEvent ⊆ s.rootEvent := by
  induction es generalizing s with
  | nil =>
    have same := Option.some.inj actualPath
    cases same
    exact Set.Subset.rfl
  | cons ij es ih =>
    simp only [SeedWitness.extendAlong?] at actualPath
    split_ifs at actualPath with parents
    exact (ih (s.extend ij parents) actualPath).trans (s.rootEvent_extend_subset ij parents)

theorem SeedWitness.rootEvent_real_measure {p : SourceData} (s : SeedWitness p)
    (μ : Measure (PT p)) :
    (μ.prod (volume : Measure ℝ)).real s.rootEvent =
      (p.domain.β⁻¹)^s.depth * μ.real (ptile p s.ancestor) * overlapMass p s.state := by
  unfold Measure.real
  rw [s.rootEvent_measure]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (lt_trans zero_lt_one p.domain.one_lt).le),
    ENNReal.toReal_ofReal (overlapMass_nonneg p s.state)]

def SeedWitness.rootPositiveEvent {p : SourceData} (s : SeedWitness p)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (overlap : Overlap s.state) : SourcePositiveEvent p μ := by
  let localEvent := sourceSeedPositiveEvent p μ primitive s overlap
  have eqMass : (μ.prod (volume : Measure ℝ)) s.rootEvent =
      (μ.prod (volume : Measure ℝ)) localEvent.carrier := by
    rw [s.rootEvent_measure,sourceSeedPositiveEvent_measure]
  exact ⟨s.rootEvent,s.rootEvent_measurable,eqMass ▸ localEvent.finiteMass,
    by simpa only [Measure.real,eqMass] using localEvent.positiveMass⟩

/-- The probabilities already exported by the machine are the actual
homogeneous Hilbert overlap probabilities of PARENT/CHILD root events.
This is derived from the source geometry; no probability-symmetry premise
or outside quantum theorem is used. It is a refinement, not a bijection
between a parent and each of its individual children. -/
theorem SeedWitness.root_child_probability {p : SourceData} (s : SeedWitness p)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (overlap : Overlap s.state) (ij : pE p × pE p) (parents : Parents s.state ij)
    (childOverlap : Overlap (s.extend ij parents).state) :
    sourceOverlapProbability (s.rootPositiveEvent μ primitive overlap).vector
      ((s.extend ij parents).rootPositiveEvent μ primitive childOverlap).vector =
      overlapMass p (child p s.state ij)/(p.domain.β*overlapMass p s.state) := by
  let parentEvent := s.rootPositiveEvent μ primitive overlap
  let childEvent := (s.extend ij parents).rootPositiveEvent μ primitive childOverlap
  have contained : childEvent.carrier ⊆ parentEvent.carrier :=
    s.rootEvent_extend_subset ij parents
  have hparent := parentEvent.positiveMass.ne'
  have hchild := childEvent.positiveMass.ne'
  have ratio : sourceOverlapProbability parentEvent.vector childEvent.vector =
      (μ.prod (volume : Measure ℝ)).real childEvent.carrier /
        (μ.prod (volume : Measure ℝ)).real parentEvent.carrier := by
    rw [SourcePositiveEvent.vector,SourcePositiveEvent.vector,sourceEventVector_probability,
      Set.inter_eq_right.mpr contained]
    field_simp
  change sourceOverlapProbability parentEvent.vector childEvent.vector = _
  rw [ratio]
  change (μ.prod (volume : Measure ℝ)).real (s.extend ij parents).rootEvent /
    (μ.prod (volume : Measure ℝ)).real s.rootEvent = _
  rw [SeedWitness.rootEvent_real_measure,SeedWitness.rootEvent_real_measure,s.extend_state]
  change (p.domain.β⁻¹)^(s.depth+1)*μ.real (ptile p s.ancestor)*overlapMass p (child p s.state ij) /
    ((p.domain.β⁻¹)^s.depth*μ.real (ptile p s.ancestor)*overlapMass p s.state) = _
  have hβ := ne_of_gt (lt_trans zero_lt_one p.domain.one_lt)
  have hmass := (overlapMass_positive p s.state overlap).ne'
  have htile : μ.real (ptile p s.ancestor) ≠ 0 :=
    (ENNReal.toReal_pos (source_tile_haar_positive p μ primitive s.ancestor).ne'
      (ptile_compact p s.ancestor).measure_lt_top.ne).ne'
  rw [pow_succ]
  field_simp

end SourcePairReturn
end
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
