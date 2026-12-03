import Foundations.Substitutions.Model.PacketSwap

namespace Foundations.Substitutions.Model

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open PairedOccurrenceEnumeration

variable {Label Node K : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace CompletePacket

variable (C : CompletePacket Label Node K)

def indexedTargets (i : Node) : List ((ℕ × ℕ) × Node) :=
  (C.children i).map (fun e => (e.1,C.target i e.1))

/-- Occurrence pairs are unique even when their target states coincide. -/
theorem occurrence_pairs_nodup (i : Node) : ((C.children i).map Prod.fst).Nodup := by
  let accepted := fun jk : ℕ × ℕ =>
    match childAt C.system (C.state i) jk.1 jk.2 with
    | none => false
    | some t => overlaps C.system t
  have helper (xs : List (ℕ × ℕ)) :
      (xs.filterMap (fun jk => match childAt C.system (C.state i) jk.1 jk.2 with
        | none => none
        | some t => if overlaps C.system t then some (jk,t) else none)).map Prod.fst=
      xs.filter accepted := by
    induction xs with
    | nil => rfl
    | cons jk rest inductionHypothesis =>
        cases h : childAt C.system (C.state i) jk.1 jk.2 with
        | none => simpa [h,accepted] using inductionHypothesis
        | some t =>
            cases overlap : overlaps C.system t <;> simp [h,overlap,accepted,inductionHypothesis]
  have original : (allIndexPairs C.system (C.state i)).Nodup := by
    simpa only [allIndexPairs,List.product,SProd.sprod] using
      (List.nodup_range (n := (C.system.word (C.state i).plusLabel).length)).product
        (List.nodup_range (n := (C.system.word (C.state i).minusLabel).length))
  change ((overlappingChildren C.system (C.state i)).map Prod.fst).Nodup
  have filtered := original.filter accepted
  rw [← helper (allIndexPairs C.system (C.state i))] at filtered
  exact filtered

theorem indexedTargets_nodup (i : Node) : (C.indexedTargets i).Nodup := by
  apply List.Nodup.of_map Prod.fst
  simpa only [indexedTargets,List.map_map,Function.comp_def] using C.occurrence_pairs_nodup i

end CompletePacket

namespace PacketSwap

variable {C : CompletePacket Label Node K} (S : PacketSwap C)

def swapIndexedTarget (e : (ℕ × ℕ) × Node) : (ℕ × ℕ) × Node :=
  (e.1.swap,S.flip e.2)

theorem swapIndexedTarget_twice (e : (ℕ × ℕ) × Node) :
    S.swapIndexedTarget (S.swapIndexedTarget e)=e := by
  rcases e with ⟨⟨j,k⟩,n⟩
  simp [swapIndexedTarget,S.involutive]

theorem indexedTarget_forward (i : Node) (e : (ℕ × ℕ) × Node)
    (member : e∈C.indexedTargets i) : S.swapIndexedTarget e∈C.indexedTargets (S.flip i) := by
  obtain ⟨⟨⟨j,k⟩,t⟩,child,equality⟩ := List.mem_map.mp member
  subst e
  obtain ⟨swapped,target⟩ := S.indexed_child_compat i j k t child
  apply List.mem_map.mpr
  refine ⟨((k,j),PairedOccurrenceEnumeration.translate
    (-C.system.beta*(C.state i).minusLeft) (exchangeSheets t)),swapped,?_⟩
  change ((k,j),C.target (S.flip i) (k,j))=((k,j),S.flip (C.target i (j,k)))
  rw [target]

/-- A permutation of indexed targets, before any multiplicities are summed. -/
theorem indexedTargets_perm (i : Node) :
    List.Perm (C.indexedTargets (S.flip i)) ((C.indexedTargets i).map S.swapIndexedTarget) := by
  have injective : Function.Injective S.swapIndexedTarget :=
    Function.LeftInverse.injective S.swapIndexedTarget_twice
  apply (List.perm_ext_iff_of_nodup (C.indexedTargets_nodup _) ((C.indexedTargets_nodup i).map injective)).mpr
  intro e
  constructor
  · intro member
    have original := S.indexedTarget_forward (S.flip i) e member
    rw [S.involutive] at original
    exact List.mem_map.mpr ⟨S.swapIndexedTarget e,original,S.swapIndexedTarget_twice e⟩
  · intro member
    obtain ⟨f,original,rfl⟩ := List.mem_map.mp member
    exact S.indexedTarget_forward i f original

theorem targets_perm (i : Node) : List.Perm (C.targets (S.flip i)) ((C.targets i).map S.flip) := by
  have permutation := (S.indexedTargets_perm i).map Prod.snd
  simpa only [CompletePacket.indexedTargets,CompletePacket.targets,List.map_map,
    Function.comp_def,swapIndexedTarget] using permutation

theorem countMatrix_preserved (i j : Node) :
    C.countMatrix (S.flip i) (S.flip j)=C.countMatrix i j := by
  have injective : Function.Injective S.flip := Function.LeftInverse.injective S.involutive
  change (C.targets (S.flip i)).count (S.flip j)=(C.targets i).count j
  rw [(S.targets_perm i).count_eq,List.count_map_of_injective _ _ injective]

theorem survival_preserved (i j : C.NC) :
    C.neutralSurvival (S.ncEquiv i) (S.ncEquiv j)=C.neutralSurvival i j := by
  change (C.countMatrix (S.flip i.val) (S.flip j.val):K)*C.mass (S.flip j.val) /
    (C.system.beta*C.mass (S.flip i.val)) =
    (C.countMatrix i.val j.val:K)*C.mass j.val/(C.system.beta*C.mass i.val)
  rw [S.countMatrix_preserved,S.mass_preserved,S.mass_preserved]

end PacketSwap
end Foundations.Substitutions.Model
