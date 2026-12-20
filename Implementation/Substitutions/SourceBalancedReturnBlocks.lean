import Implementation.Substitutions.SourceOriginalHistoryCarrier

/-!
# Literal return blocks in the zero-original-memory case

This works with ordered cuts in actual source words. Repeating an overlap
state with the SAME original return vector yields two intervening blocks.
Their count difference is exactly original history memory. Thus zero memory
forces balanced blocks, not equality of words. Refining the blocks retains
the two endpoint prefixes; they cannot be dropped from the word equations.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SourcePairReturn

variable {p : SourceData} {w : List (Fin p.N)}

theorem Occurrence.pre_prefix (s : Occurrence p w) : s.pre <+: w :=
  ⟨[s.label]++s.suffix,by simpa only [List.append_assoc] using s.split.symm⟩

/-- The interval between two literal cuts is computed by dropping the
first prefix, not supplied by a choice of an abstract return word. -/
def Occurrence.between (s t : Occurrence p w) : List (Fin p.N) :=
  t.pre.drop s.pre.length

theorem Occurrence.between_prefix (s t : Occurrence p w)
    (ordered : s.pre.length ≤ t.pre.length) : t.pre = s.pre ++ s.between t := by
  obtain ⟨u,hu⟩ := List.prefix_of_prefix_length_le s.pre_prefix t.pre_prefix ordered
  simp [Occurrence.between,← hu]

/-- Refinement keeps the ORIGINAL endpoint prefix. For a return block u
and local occurrence prefix d the new block u' satisfies
sigma(u) ++ d = d ++ u', rather than u' = sigma(u). -/
theorem Occurrence.between_refine (s t : Occurrence p w)
    (ordered : s.pre.length ≤ t.pre.length) (same : s.label = t.label)
    (e : PrefixSuffixStep (Fin p.N)) (parent : e.parent = s.label) (valid : e.Valid p.sigma) :
    Foundations.WordSubstitution.substituteWord p.sigma (s.between t) ++ e.pre =
      e.pre ++ (s.extend e parent valid).between (t.extend e (parent.trans same) valid) := by
  have prefix_eq := s.between_prefix t ordered
  have ordered' : (s.extend e parent valid).pre.length ≤
      (t.extend e (parent.trans same) valid).pre.length := by
    simp only [Occurrence.extend,prefix_eq,Foundations.WordSubstitution.substituteWord_append,
      List.length_append]
    omega
  have result := (s.extend e parent valid).between_prefix
    (t.extend e (parent.trans same) valid) ordered'
  change Foundations.WordSubstitution.substituteWord p.sigma t.pre ++ e.pre =
    (Foundations.WordSubstitution.substituteWord p.sigma s.pre ++ e.pre) ++
      (s.extend e parent valid).between (t.extend e (parent.trans same) valid) at result
  conv_lhs at result =>
    rw [prefix_eq,Foundations.WordSubstitution.substituteWord_append,List.append_assoc]
  rw [List.append_assoc] at result
  exact List.append_cancel_left result

theorem Occurrence.between_refine_counts (s t : Occurrence p w)
    (ordered : s.pre.length ≤ t.pre.length) (same : s.label = t.label)
    (e : PrefixSuffixStep (Fin p.N)) (parent : e.parent = s.label) (valid : e.Valid p.sigma) :
    wordVector ((s.extend e parent valid).between (t.extend e (parent.trans same) valid)) =
      sourceOriginalAction p (wordVector (s.between t)) := by
  have eqn := congrArg (wordVector (A := Fin p.N))
    (s.between_refine t ordered same e parent valid)
  rw [wordVector_append,wordVector_append,wordVector_substituteWord] at eqn
  change sourceOriginalAction p (wordVector (s.between t)) + wordVector e.pre =
    wordVector e.pre + _ at eqn
  exact add_left_cancel (by simpa only [add_comm] using eqn.symm)

/-- The homogeneous action applies to the TWO return blocks after their
different endpoint corrections have been retained. Thus a common future
cannot create an imbalance from a balanced pair. A contradiction must use
branch recombination or another additional source constraint. -/
theorem paired_between_refine_difference
    {w' : List (Fin p.N)} (s t : Occurrence p w) (r u : Occurrence p w')
    (orderedPlus : s.pre.length ≤ t.pre.length) (orderedMinus : r.pre.length ≤ u.pre.length)
    (samePlus : s.label = t.label) (sameMinus : r.label = u.label)
    (e f : PrefixSuffixStep (Fin p.N))
    (pe : e.parent = s.label) (pf : f.parent = r.label)
    (ve : e.Valid p.sigma) (vf : f.Valid p.sigma) :
    wordVector ((r.extend f pf vf).between (u.extend f (pf.trans sameMinus) vf)) -
      wordVector ((s.extend e pe ve).between (t.extend e (pe.trans samePlus) ve)) =
      sourceOriginalAction p (wordVector (r.between u)-wordVector (s.between t)) := by
  rw [r.between_refine_counts u orderedMinus sameMinus f pf vf,
    s.between_refine_counts t orderedPlus samePlus e pe ve,map_sub]

/-- The precise word-level form of the original discrepancy. The return
must match in ORIGINAL coordinates, not merely after its field image. -/
theorem SeedWitness.block_defect (s t : SeedWitness p) (u v : List (Fin p.N))
    (plusBlock : t.plus.pre = s.plus.pre ++ u)
    (minusBlock : t.minus.pre = s.minus.pre ++ v)
    (sameReturn : s.returnVector = t.returnVector) :
    t.originalDefect-s.originalDefect = wordVector v-wordVector u := by
  simp only [SeedWitness.originalDefect,plusBlock,minusBlock,wordVector_append,← sameReturn]
  abel

/-- Zero original memory produces balanced ACTUAL source blocks. It does
not identify their ordered words or declare the associated tiles coincident. -/
theorem SeedWitness.balanced_blocks_of_zero_memory (C : Set (State p))
    (zero : sourceHistoryCarrier p C = ⊥) (s t : SeedWitness p)
    (member : s.state ∈ C) (sameState : s.state = t.state)
    (u v : List (Fin p.N)) (plusBlock : t.plus.pre = s.plus.pre ++ u)
    (minusBlock : t.minus.pre = s.minus.pre ++ v)
    (sameReturn : s.returnVector = t.returnVector) : wordVector u = wordVector v := by
  have sameDefect := (sourceHistoryCarrier_eq_bot_iff p C).mp zero s t member sameState
  have actual := s.block_defect t u v plusBlock minusBlock sameReturn
  rw [sameDefect,sub_self] at actual
  exact (sub_eq_zero.mp actual.symm).symm

/-- An unbalanced actual return block pair is already a finite witness
against ORIGINAL characteristic irreducibility. No graph factors enter. -/
theorem SeedWitness.unbalanced_blocks_force_original_reducibility
    (s t : SeedWitness p) (sameState : s.state = t.state)
    (u v : List (Fin p.N)) (plusBlock : t.plus.pre = s.plus.pre ++ u)
    (minusBlock : t.minus.pre = s.minus.pre ++ v)
    (sameReturn : s.returnVector = t.returnVector) (unbalanced : wordVector u ≠ wordVector v) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  apply sourceHistoryDifference_forces_original_reducibility p Set.univ
    (D := s.originalDefect-t.originalDefect) ⟨s,t,Set.mem_univ _,sameState,rfl⟩
  intro zero
  have hd := s.block_defect t u v plusBlock minusBlock sameReturn
  rw [sub_eq_zero.mp zero,sub_self] at hd
  exact unbalanced (sub_eq_zero.mp hd.symm).symm

/-- Consumer for a native SCALE-loop certificate. The literal constructor
checks every occurrence edge and keeps all four source words. No equality
of the CURRENT returns at the two depths is required or silently asserted.
The nonzero affine payload is an explicit finite computation to check;
extracting such a loop from arbitrary closed NC is still the main gap. -/
theorem SeedWitness.cycle_holonomy_forces_original_reducibility
    (s t : SeedWitness p) (es : List (pE p × pE p))
    (actualPath : s.extendAlong? es = some t) (closed : s.state = t.state)
    (nonzero : OriginalHistoryMemory.run (sourceOriginalRationalAction p)
      (sourceOriginalRationalDigit p) es (fun a => (s.originalDefect a : ℚ)) ≠
        (fun a => (s.originalDefect a : ℚ))) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  apply sourceHistoryDifference_forces_original_reducibility p Set.univ
    (D := s.originalDefect-t.originalDefect) ⟨s,t,Set.mem_univ _,closed,rfl⟩
  intro zero
  apply nonzero
  rw [← SeedWitness.extendAlong_original_counts es s t actualPath,sub_eq_zero.mp zero]

/-- A forbidden branch-recombination configuration, for EVERY original
source. Two different actual occurrence choices may not erase a nonzero
original count difference by identifying their geometric children when the
original characteristic polynomial is irreducible. The indexed prefixes
are retained in the explicit defect below. NC closure still has to be shown
to FORCE some such configuration (or a scale-loop configuration). -/
theorem SeedWitness.unbalanced_recombination_forces_original_reducibility
    (s t : SeedWitness p) (ij kl : pE p × pE p)
    (leftParents : Parents s.state ij) (rightParents : Parents t.state kl)
    (merge : child p s.state ij = child p t.state kl)
    (unbalanced : sourceOriginalAction p (s.originalDefect-t.originalDefect) +
      sourceIncomingParikhIncrement p ij.1 ij.2 - sourceIncomingParikhIncrement p kl.1 kl.2 ≠ 0) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  have same : (s.extend ij leftParents).state = (t.extend kl rightParents).state := by
    rw [s.extend_state,t.extend_state,merge]
  apply sourceHistoryDifference_forces_original_reducibility p Set.univ
    (D := (s.extend ij leftParents).originalDefect-(t.extend kl rightParents).originalDefect)
    ⟨s.extend ij leftParents,t.extend kl rightParents,Set.mem_univ _,same,rfl⟩
  intro zero
  apply unbalanced
  rw [s.originalDefect_extend,t.originalDefect_extend] at zero
  rw [map_sub]
  convert zero using 1 <;> abel

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
