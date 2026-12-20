import Foundations.Substitutions.Evolution.RefinementWindow

/-! A single observable resolution for first source changes throughout
a finite nonunit chart, including changes on a pending face. -/
namespace Foundations.Substitutions.Evolution.CarrierEntry
open CausalSectors BoundaryClock AncestryMemory Foundations.FirstEntryCarrier
open PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ}

def phaseHit (σ : PisotSpec.Subst n) (k : ℕ) (S : Finset (Addr n)) (u : Fin n → ℝ)
    (N i : ℕ) : Set (ℕ → Addr n) :=
  {v | i < N ∧ phase σ k (origin S u (v i)) ≠ phase σ k (origin S u (v (i+1)))}

theorem uniform_entry (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |σ.mat.det|) (S : Finset (Addr n)) :
    ∃ k, ∀ (u : Fin n → ℝ) (N : ℕ) (v : ℕ → Addr n),
      (∀ i, i ≤ N → v i ∈ S) → ∀ j,
      (v ∈ firstEntry (phaseHit σ k S u N) j ↔ v ∈ firstEntry (changed S u N) j) := by
  obtain ⟨k,sep⟩ := finite_envelope_alignment σ.mat irr nonunit (envelope S)
  refine ⟨k,?_⟩
  intro u N v live j
  have eq (i : ℕ) : v ∈ phaseHit σ k S u N i ↔ v ∈ changed S u N i := by
    by_cases lt : i < N
    · have a := (origin_spec u (live i lt.le)).1
      have b := (origin_spec u (live (i+1) lt)).1
      have diff : origin S u (v i) - origin S u (v (i+1)) ∈ envelope S :=
        Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨a,b⟩,rfl⟩
      have inj : phase σ k (origin S u (v i)) = phase σ k (origin S u (v (i+1))) ↔
          origin S u (v i) = origin S u (v (i+1)) := by
        rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem]
        exact (sep _ diff).trans sub_eq_zero
      simp [phaseHit,changed,inj]
    · simp [phaseHit,changed,lt]
  simp only [firstEntry, Set.mem_sdiff, Set.mem_iUnion, eq]

/-- Relative to crossing edge p→q, the pending carrier is replaced
strictly before its deadline exactly when the prefix outlasts its wait. -/
theorem pending_iff {S : Finset (Addr n)} {p q : Addr n} (hp : p ∈ S)
    (u : Fin n → ℝ) (i : Fin n) (step : q = p + Pi.single i 1) (y : Addr n) :
    date S u q < deadline S u p y ↔
    date S u q - (date S u p + u i) < observedLength u y - observedLength u q := by
  rw [via_parent hp,step,weight_step]
  constructor <;> intro h <;> linarith

end
end Foundations.Substitutions.Evolution.CarrierEntry
