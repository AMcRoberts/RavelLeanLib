import Foundations.Substitutions.Model.PacketGeometry

/-! The original packet must contain its geometric swap partners. From that
input alone, all indexed child compatibility is derived from actual words
and placements. No mirrored packet or extra admissible child is added. -/
namespace Foundations.Substitutions.Model

open PairedOccurrenceEnumeration

variable {Label Node K : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def normalizedExchange (s : PairState Label K) : PairState Label K :=
  normalise (exchangeSheets s)

theorem normalizedExchange_twice (s : PairState Label K) :
    normalizedExchange (normalizedExchange s)=normalise s := by
  cases s
  simp [normalizedExchange,normalise,exchangeSheets,separation]

theorem normalise_translate (s : PairState Label K) (c : K) :
    normalise (PairedOccurrenceEnumeration.translate c s)=normalise s := by
  cases s
  simp [normalise,PairedOccurrenceEnumeration.translate,separation]
  <;> ring

theorem normalizedExchange_normalise (s : PairState Label K) :
    normalizedExchange (normalise s)=normalizedExchange s := by
  cases s
  simp [normalizedExchange,normalise,exchangeSheets,separation]
  <;> ring

/-- Input certificate checked against original packet states, not against
an abstract or newly completed two-sheet carrier. -/
structure PacketSwap (C : CompletePacket Label Node K) where
  flip : Node → Node
  actual_partner : ∀ i, C.state (flip i)=normalizedExchange (C.state i)

namespace PacketSwap

variable {C : CompletePacket Label Node K} (S : PacketSwap C)

theorem involutive (i : Node) : S.flip (S.flip i)=i := by
  apply C.state_injective
  rw [S.actual_partner,S.actual_partner,normalizedExchange_twice,C.normalised]

theorem mass_preserved (i : Node) : C.mass (S.flip i)=C.mass i := by
  rw [CompletePacket.mass,S.actual_partner,normalizedExchange,stateMass_normalise]
  simp only [CompletePacket.mass,stateMass,intervalOverlap,exchangeSheets,min_comm,max_comm]

theorem coincidence_preserved (i : Node) : C.coincidence (S.flip i)=C.coincidence i := by
  simp only [CompletePacket.coincidence,S.actual_partner,normalizedExchange,normalise,
    exchangeSheets,separation]
  congr 1
  apply propext
  constructor
  · rintro ⟨labels,positions⟩
    exact ⟨labels.symm,by linear_combination -positions⟩
  · rintro ⟨labels,positions⟩
    exact ⟨labels.symm,by linear_combination -positions⟩

def ncEquiv : C.NC ≃ C.NC where
  toFun i := ⟨S.flip i.val,by rw [S.coincidence_preserved]; exact i.property⟩
  invFun i := ⟨S.flip i.val,by rw [S.coincidence_preserved]; exact i.property⟩
  left_inv i := Subtype.ext (S.involutive i.val)
  right_inv i := Subtype.ext (S.involutive i.val)

theorem free_on_nc (i : C.NC) : S.flip i.val≠i.val := by
  intro fixed
  have stateEquation := S.actual_partner i.val
  rw [fixed] at stateEquation
  have labels := congrArg PairState.plusLabel stateEquation
  have plus := congrArg PairState.plusLeft stateEquation
  have minus := congrArg PairState.minusLeft stateEquation
  change (C.state i.val).plusLabel=(C.state i.val).minusLabel at labels
  change (C.state i.val).plusLeft=0 at plus
  change (C.state i.val).minusLeft=(C.state i.val).plusLeft-(C.state i.val).minusLeft at minus
  have sep : separation (C.state i.val)=0 := by
    unfold separation
    linarith
  have coincident : C.coincidence i.val=true := by
    simp [CompletePacket.coincidence,labels,sep]
  have notCoincident := i.property
  rw [coincident] at notCoincident
  exact Bool.noConfusion notCoincident

/-- Swap the two actual occurrences and PairedOccurrenceEnumeration.translate by the inflated parent
origin. This preserves every indexed child, including all coincidence exits. -/
theorem indexed_child_compat (i : Node) (j k : ℕ) (t : PairState Label K)
    (member : ((j,k),t)∈C.children i) :
    let swappedChild := PairedOccurrenceEnumeration.translate (-C.system.beta*(C.state i).minusLeft) (exchangeSheets t)
    ((k,j),swappedChild)∈C.children (S.flip i) ∧
      C.target (S.flip i) (k,j)=S.flip (C.target i (j,k)) := by
  dsimp only
  let shifted := PairedOccurrenceEnumeration.translate (-C.system.beta*(C.state i).minusLeft) (exchangeSheets t)
  have original := every_enumerated_child_is_legal C.system (C.state i) t j k member
  have exchanged := (exchange_legal_iff C.system (C.state i) t j k).mpr original.1
  have translated := (translate_legal_iff C.system (exchangeSheets (C.state i))
    (exchangeSheets t) k j (-(C.state i).minusLeft)).mpr exchanged
  have legal : LegalPairStep C.system (C.state (S.flip i)) shifted k j := by
    rw [S.actual_partner,normalizedExchange,normalise_eq_translate]
    simpa only [shifted,exchangeSheets,mul_neg,neg_mul] using translated
  have overlap : InteriorOverlap C.system shifted :=
    (translate_overlap_iff C.system _ _).mpr ((exchange_overlap_iff C.system t).mpr original.2)
  have swappedMember : ((k,j),shifted)∈C.children (S.flip i) :=
    every_legal_child_is_enumerated C.system _ shifted k j legal overlap
  refine ⟨swappedMember,?_⟩
  apply C.state_injective
  rw [← C.child_normalises (S.flip i) ((k,j),shifted) swappedMember,S.actual_partner,
    ← C.child_normalises i ((j,k),t) member]
  exact (normalise_translate (exchangeSheets t) _).trans
    (normalizedExchange_normalise t).symm

end PacketSwap
end Foundations.Substitutions.Model
