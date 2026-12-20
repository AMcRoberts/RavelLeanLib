import Implementation.Substitutions.SourceHaarReturnCarrier
import Foundations.WordSubstitution.OccurrenceDescent

/-! A literal source occurrence supplies its actual ancestral internal window.
This connects source words to Haar windows; arithmetic module membership alone
is never used as a realization witness. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
namespace SourcePairReturn

open MeasureTheory
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable

theorem branch_of_word_occurrence (p : SourceData) (a b : Fin p.N)
    (pre suf : List (Fin p.N)) (hw : p.sigma a = pre ++ [b] ++ suf)
    (z : PT p) (hz : z ∈ ptile p a) :
    sourceArithmeticEmbedding p (wordQ p pre) + sourceΦ p z ∈ ptile p b := by
  let e : PrefixSuffixStep (Fin p.N) := ⟨a, b, pre, suf⟩
  have he : e ∈ pL p :=
    (finAlphabetTable p.N).valid_mem_steps p.sigma e hw
  obtain ⟨i, hi⟩ : ∃ i : pE p, (pL p).get i = e := List.mem_iff_get.mp he
  have hp : pparent p i = a := by change ((pL p).get i).parent = a; rw [hi]
  have hl : pletter p i = b := by change ((pL p).get i).letter = b; rw [hi]
  have h := (sourceTiling p).branch_sub i
    (show (sourceArithmeticEmbedding p (digitQ p ((pL p).get i)) + sourceΦ p z) ∈
      (fun x => (sourceTiling p).γ ((sourceTiling p).dq i) + (sourceTiling p).Φ x) ''
        (sourceTiling p).tile ((sourceTiling p).parent i) from
      ⟨z, by change z ∈ ptile p (pparent p i); rw [hp]; exact hz, rfl⟩)
  change sourceArithmeticEmbedding p (digitQ p ((pL p).get i)) + sourceΦ p z ∈
    ptile p (pletter p i) at h
  rw [hi, hl] at h
  exact h

noncomputable def occurrenceWindow (p : SourceData) (depth : ℕ) (a : Fin p.N)
    (o : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth a)) : Set (PT p) :=
  (fun z => sourceArithmeticEmbedding p (wordQ p o.pre) + (sourceΦ p)^[depth] z) '' ptile p a

/-- Backward source-word tracing proves the whole ancestral window lies in
the correct labelled subtile, for EVERY occurrence and EVERY depth. -/
theorem occurrenceWindow_subset (p : SourceData) : ∀ (depth : ℕ) (a : Fin p.N)
    (o : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth a)),
    occurrenceWindow p depth a o ⊆ ptile p o.label := by
  intro depth
  induction depth with
  | zero =>
    intro a o
    have hlen := congrArg List.length o.split
    simp only [Foundations.WordSubstitution.substituteIterate_zero, List.length_singleton,
      List.length_append] at hlen
    have hp : o.pre = [] := List.length_eq_zero_iff.mp (by omega)
    have hs : o.suffix = [] := List.length_eq_zero_iff.mp (by omega)
    have hl : a = o.label := by
      simpa only [Foundations.WordSubstitution.substituteIterate_zero, hp, hs,
        List.nil_append, List.append_nil, List.singleton_inj] using o.split
    rintro _ ⟨z, hz, rfl⟩
    simpa only [hp, wordQ_nil, map_zero, Function.iterate_zero, id_eq, zero_add, ← hl] using hz
  | succ depth ih =>
    intro a o
    have hd : Foundations.WordSubstitution.substituteWord p.sigma
        (Foundations.WordSubstitution.substituteIterate p.sigma depth a) =
          o.pre ++ [o.label] ++ o.suffix := o.split
    obtain ⟨u, b, v, pre, suf, hw, hb, hp, _⟩ :=
      substituteWord_occurrence_descent p.sigma _ o.pre o.label o.suffix hd
    let parent : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth a) :=
      ⟨u, b, v, hw⟩
    rintro _ ⟨z, hz, rfl⟩
    have hm : sourceArithmeticEmbedding p (wordQ p u) + (sourceΦ p)^[depth] z ∈ ptile p b :=
      ih a parent ⟨z, hz, rfl⟩
    have hf := branch_of_word_occurrence p b o.label pre suf hb _ hm
    have he : sourceArithmeticEmbedding p (wordQ p o.pre) + (sourceΦ p)^[depth+1] z =
        sourceArithmeticEmbedding p (wordQ p pre) +
          sourceΦ p (sourceArithmeticEmbedding p (wordQ p u) + (sourceΦ p)^[depth] z) := by
      rw [hp, wordQ_append, wordQ_substitute, map_add, embedding_beta,
        Function.iterate_succ_apply']
      simp only [map_add]
      abel
    change sourceArithmeticEmbedding p (wordQ p o.pre) + (sourceΦ p)^[depth+1] z ∈ _
    rw [he]
    exact hf

/-- A finite return-admissible seed supplies a concrete common source window
inside its full, return-phase-corrected paired window. -/
theorem seed_ancestral_window_subset (p : SourceData) (s : SeedWitness p) :
    occurrenceWindow p s.depth s.ancestor s.plus ⊆ phaseWindow p s.state s.globalReturn := by
  rintro _ ⟨z, hz, rfl⟩
  constructor
  · exact occurrenceWindow_subset p _ _ s.plus ⟨z, hz, rfl⟩
  · have hm := occurrenceWindow_subset p s.depth s.ancestor s.minus ⟨z, hz, rfl⟩
    change _ + sourceArithmeticEmbedding p (s.state.displacement+s.globalReturn) ∈ _
    rw [seed_phase_identity, map_sub]
    have he : (sourceArithmeticEmbedding p (wordQ p s.plus.pre) + (sourceΦ p)^[s.depth] z) +
        (sourceArithmeticEmbedding p (wordQ p s.minus.pre) -
          sourceArithmeticEmbedding p (wordQ p s.plus.pre)) =
        sourceArithmeticEmbedding p (wordQ p s.minus.pre) + (sourceΦ p)^[s.depth] z := by abel
    rw [he]
    exact hm

theorem occurrenceWindow_isCompact (p : SourceData) (depth : ℕ) (a : Fin p.N)
    (o : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth a)) :
    IsCompact (occurrenceWindow p depth a o) :=
  (ptile_compact p a).image (continuous_const.add ((sourceΦ_continuous p).iterate depth))

/-- Exact mass of an actual ancestral cylinder. No overlap-volume estimate
or source-realization assumption is supplied as an extra premise. -/
theorem occurrenceWindow_measure (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (depth : ℕ) (a : Fin p.N)
    (o : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth a)) :
    μ (occurrenceWindow p depth a o) =
      ENNReal.ofReal p.domain.β⁻¹ ^ depth * μ (ptile p a) := by
  have hi : ∀ n : ℕ, μ ((sourceΦ p)^[n] '' ptile p a) =
      ENNReal.ofReal p.domain.β⁻¹ ^ n * μ (ptile p a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp, source_haar_image_exact p μ _
        (((ptile_compact p a).image ((sourceΦ_continuous p).iterate n)).isClosed.measurableSet), ih,
        pow_succ]
      ring
  have he : occurrenceWindow p depth a o =
      (fun z => sourceArithmeticEmbedding p (wordQ p o.pre) + z) ''
        ((sourceΦ p)^[depth] '' ptile p a) := by rw [Set.image_image]; rfl
  rw [he, Set.image_add_left, measure_preimage_add, hi]

theorem source_tile_haar_positive (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : Fin p.N) : 0 < μ (ptile p b) := by
  obtain ⟨a, ha⟩ := (sourceTiling p).some_tile_haar_positive μ
  obtain ⟨k, hk⟩ := primitive
  obtain ⟨u, v, hw⟩ := List.mem_iff_append.mp (hk a b)
  let o : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma k a) :=
    ⟨u, b, v, by simpa only [List.append_assoc, List.singleton_append] using hw⟩
  have hp : 0 < μ (occurrenceWindow p k a o) := by
    rw [occurrenceWindow_measure]
    apply ENNReal.mul_pos_iff.mpr
    constructor
    · exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (lt_trans zero_lt_one p.domain.one_lt))) k
    · exact ha
  exact hp.trans_le (measure_mono (occurrenceWindow_subset p k a o))

/-- A literal return-admissible seed has positive full internal Haar mass
for every primitive source. Its global return phase has not been erased. -/
theorem seed_phaseWindow_positive (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SeedWitness p) : 0 < μ (phaseWindow p s.state s.globalReturn) := by
  have hp : 0 < μ (occurrenceWindow p s.depth s.ancestor s.plus) := by
    rw [occurrenceWindow_measure]
    apply ENNReal.mul_pos_iff.mpr
    constructor
    · exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (lt_trans zero_lt_one p.domain.one_lt))) _
    · exact source_tile_haar_positive p μ primitive s.ancestor
  exact hp.trans_le (measure_mono (seed_ancestral_window_subset p s))

theorem seed_haarTube_positive (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SeedWitness p) (overlap : Overlap s.state) :
    0 < (μ.prod volume) (haarTube p (phaseWindow p s.state s.globalReturn)
      (overlapMass p s.state)) := by
  rw [haarTube_measure]
  exact ENNReal.mul_pos_iff.mpr ⟨seed_phaseWindow_positive p μ primitive s,
    ENNReal.ofReal_pos.mpr (overlapMass_positive p s.state overlap)⟩

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
