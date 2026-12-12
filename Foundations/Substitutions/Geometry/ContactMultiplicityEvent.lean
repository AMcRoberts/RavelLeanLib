import Foundations.Substitutions.Geometry.ContactEventInformation

/-! Compile the number of distinct INITIAL competitors into an exact contact
event. Different paths for one competitor remain alternatives in its frontier;
they are never counted as distinct tiles. -/
namespace Foundations.Substitutions.Geometry

open MeasureTheory

namespace SelfReplicatingTiling

variable {T B E Q Tag : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  [Fintype Tag] [DecidableEq Tag] (S : SelfReplicatingTiling T B E Q)

noncomputable def presentCompetitors (b : B) (F : Tag → Finset (Q × B)) (x : T) : Finset Tag := by
  classical
  exact Finset.univ.filter (fun t => x ∈ S.frontierEvent b (F t))

def competitorPattern (F : Tag → Finset (Q × B)) (wanted : Finset Tag) :
    List Tag → ContactEventFormula Q B
  | [] => .whole
  | t :: ts => .conj
      (if t ∈ wanted then .contact (F t) else .neg (.contact (F t)))
      (competitorPattern F wanted ts)

theorem competitorPattern_mem (b : B) (F : Tag → Finset (Q × B)) (wanted : Finset Tag)
    (ts : List Tag) (x : T) :
    x ∈ S.formulaEvent b (competitorPattern F wanted ts) ↔
      x ∈ S.tile b ∧ ∀ t ∈ ts, (x ∈ S.frontierEvent b (F t) ↔ t ∈ wanted) := by
  induction ts with
  | nil => simp [competitorPattern, formulaEvent]
  | cons t ts ih =>
    by_cases ht : t ∈ wanted
    · simp only [competitorPattern, if_pos ht, formulaEvent, Set.mem_inter_iff, ih]
      constructor
      · rintro ⟨hx, htile, hall⟩
        refine ⟨htile, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨fun _ => ht, fun _ => hx⟩
        · exact hall u hu
      · rintro ⟨htile, hall⟩
        exact ⟨(hall t List.mem_cons_self).mpr ht, htile,
          fun u hu => hall u (List.mem_cons_of_mem t hu)⟩
    · simp only [competitorPattern, if_neg ht, formulaEvent, Set.mem_inter_iff, Set.mem_sdiff, ih]
      constructor
      · rintro ⟨⟨htile, hx⟩, _, hall⟩
        refine ⟨htile, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨fun h => False.elim (hx h), fun h => False.elim (ht h)⟩
        · exact hall u hu
      · rintro ⟨htile, hall⟩
        exact ⟨⟨htile, fun h => ht ((hall t List.mem_cons_self).mp h)⟩, htile,
          fun u hu => hall u (List.mem_cons_of_mem t hu)⟩

def alternativesFormula : List (ContactEventFormula Q B) → ContactEventFormula Q B
  | [] => .empty
  | P :: Ps => .disj P (alternativesFormula Ps)

theorem alternativesFormula_mem (b : B) (Ps : List (ContactEventFormula Q B)) (x : T) :
    x ∈ S.formulaEvent b (alternativesFormula Ps) ↔ ∃ P ∈ Ps, x ∈ S.formulaEvent b P := by
  induction Ps with
  | nil => simp [alternativesFormula, formulaEvent]
  | cons P Ps ih => simp [alternativesFormula, formulaEvent, ih]

/-- Compile from the actual ordered, duplicate-free candidate enumeration.
No choice-based conversion of a finite set to an arbitrary list is used. -/
def exactlyCompetitors (F : Tag → Finset (Q × B)) (tags : List Tag) (k : ℕ) : ContactEventFormula Q B :=
  alternativesFormula ((tags.sublistsLen k).map (fun A => competitorPattern F A.toFinset tags))

/-- Exact covering-count event for the tagged initial competitors. This
counts tags whose union-of-addresses contains the point, not paths. -/
theorem exactlyCompetitors_mem (b : B) (F : Tag → Finset (Q × B))
    (tags : List Tag) (nodup : tags.Nodup) (complete : ∀ t, t ∈ tags) (k : ℕ) (x : T) :
    x ∈ S.formulaEvent b (exactlyCompetitors F tags k) ↔
      x ∈ S.tile b ∧ (S.presentCompetitors b F x).card = k := by
  classical
  have hpattern (A : Finset Tag) :
      x ∈ S.formulaEvent b (competitorPattern F A tags) ↔
        x ∈ S.tile b ∧ S.presentCompetitors b F x = A := by
    rw [S.competitorPattern_mem]
    constructor
    · rintro ⟨hx, hall⟩
      refine ⟨hx, ?_⟩
      ext t
      simpa [presentCompetitors] using hall t (complete t)
    · rintro ⟨hx, heq⟩
      refine ⟨hx, ?_⟩
      intro t _
      have he := Finset.ext_iff.mp heq t
      simpa [presentCompetitors] using he
  unfold exactlyCompetitors
  rw [S.alternativesFormula_mem]
  constructor
  · rintro ⟨P, hp, hx⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hp
    have hsub := List.mem_sublistsLen.mp hA
    have hk : A.toFinset.card = k :=
      (List.toFinset_card_of_nodup (nodup.sublist hsub.1)).trans hsub.2
    obtain ⟨htile, heq⟩ := (hpattern A.toFinset).mp hx
    exact ⟨htile, by rw [heq]; exact hk⟩
  · rintro ⟨htile, hk⟩
    let A := tags.filter (fun t => decide (x ∈ S.frontierEvent b (F t)))
    have hAnd : A.Nodup := nodup.filter _
    have heA : A.toFinset = S.presentCompetitors b F x := by
      ext t
      simp [A, presentCompetitors, complete t]
    have hAlength : A.length = k := by
      rw [← List.toFinset_card_of_nodup hAnd, heA]
      exact hk
    refine ⟨competitorPattern F A.toFinset tags, ?_, (hpattern A.toFinset).mpr ⟨htile, heA.symm⟩⟩
    apply List.mem_map.mpr
    refine ⟨A, ?_, rfl⟩
    exact List.mem_sublistsLen.mpr ⟨List.filter_sublist, hAlength⟩

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
