import Foundations.Substitutions.Dynamics.SurvivalGeneratingFunction
import Foundations.Substitutions.Dynamics.NativeReturnConsistency

/-! Native child mass for the global first-exit expression. The two
occurrence indices remain separate even when children coincide. -/

namespace PisotSpec.Subst

open Finset Foundations.Substitutions.Dynamics.SurvivalMass
open Foundations.FiniteAdelicCarrier.Fourier Matrix

variable {n : ℕ} (σ : Subst n)

noncomputable def candidateIndices (T : Finset (Overlap n)) : Finset (ℕ × ℕ) := by
  classical
  exact T.biUnion σ.pairsOf

theorem pairsOf_le_candidateIndices {T : Finset (Overlap n)} {s : Overlap n} (hs : s ∈ T) :
    σ.pairsOf s ⊆ σ.candidateIndices T := by
  classical
  intro e he
  exact mem_biUnion.mpr ⟨s, hs, he⟩

noncomputable def candidateWeight (β : ℝ) (ℓ : Fin n → ℝ) (s : Overlap n)
    (e : ℕ × ℕ) : ℝ :=
  if e ∈ σ.pairsOf s then
    olen ℓ (σ.childAt β ℓ s e.1 e.2) / (β * olen ℓ s)
  else 0

theorem candidateWeight_nonneg {β : ℝ} {ℓ : Fin n → ℝ} (hβ : 0 < β)
    (hℓ : σ.LengthVec β ℓ) {s : Overlap n} (overlap : IsOverlap ℓ s) (e : ℕ × ℕ) :
    0 ≤ σ.candidateWeight β ℓ s e := by
  unfold candidateWeight
  split_ifs
  · exact div_nonneg (ovl_nonneg _ _ _ _) (mul_nonneg hβ.le (olen_pos_of_isOverlap hℓ.1 overlap).le)
  · exact le_rfl

theorem candidateWeight_sum {β : ℝ} {ℓ : Fin n → ℝ} (hβ : 0 < β)
    (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    {s : Overlap n} (hs : s ∈ T) (overlap : IsOverlap ℓ s) :
    (∑ e : σ.candidateIndices T, σ.candidateWeight β ℓ s e.val) = 1 := by
  classical
  rw [Finset.univ_eq_attach, sum_attach]
  have total :
      (∑ e ∈ σ.candidateIndices T, σ.candidateWeight β ℓ s e) =
        ∑ e ∈ σ.pairsOf s, σ.candidateWeight β ℓ s e :=
    (sum_subset (σ.pairsOf_le_candidateIndices hs)
      (fun e _ notMember => by simp [candidateWeight, notMember])).symm
  rw [total]
  calc
    _ = (∑ e ∈ σ.pairsOf s, olen ℓ (σ.childAt β ℓ s e.1 e.2)) /
        (β * olen ℓ s) := by
      rw [sum_div]
      exact sum_congr rfl (fun e he => if_pos he)
    _ = 1 := by
      rw [pairsOf, sum_product, σ.sum_olen_childAt hℓ hβ]
      exact div_self (mul_pos hβ (olen_pos_of_isOverlap hℓ.1 overlap)).ne'

noncomputable def nativeCandidateKernel {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 0 < β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (overlap : ∀ s ∈ T, IsOverlap ℓ s) :
    Kernel T Unit (σ.candidateIndices T) := by
  classical
  exact
    { target := fun s _ e =>
        if h : σ.childAt β ℓ s.val e.val.1 e.val.2 ∈ T then ⟨_,h⟩ else s
      weight := fun s _ e => σ.candidateWeight β ℓ s.val e.val
      nonneg := fun s _ e => σ.candidateWeight_nonneg hβ hℓ (overlap s.val s.property) e.val
      row_le := fun s _ => (σ.candidateWeight_sum hβ hℓ s.property (overlap s.val s.property)).le }

theorem candidateWeight_positive_iff {β : ℝ} {ℓ : Fin n → ℝ} (hβ : 0 < β)
    (hℓ : σ.LengthVec β ℓ) {s : Overlap n} (overlap : IsOverlap ℓ s) (e : ℕ × ℕ) :
    0 < σ.candidateWeight β ℓ s e ↔
      e ∈ σ.pairsOf s ∧ IsOverlap ℓ (σ.childAt β ℓ s e.1 e.2) := by
  unfold candidateWeight
  by_cases valid : e ∈ σ.pairsOf s
  · simp only [valid, if_true, true_and]
    constructor
    · intro positive
      by_contra wrong
      rw [olen_eq_zero_of_not wrong, zero_div] at positive
      exact (lt_irrefl _) positive
    · intro live
      exact div_pos (olen_pos_of_isOverlap hℓ.1 live) (mul_pos hβ (olen_pos_of_isOverlap hℓ.1 overlap))
  · simp [valid]

/-- A positive child survives exactly when its destination is kept,
both vertices are coincidence-free, and the raw phase update agrees. -/
def nativeCandidatePasses {β : ℝ} {ℓ : Fin n → ℝ} (T : Finset (Overlap n))
    (D : Overlap n → Fin n → ℤ) (s : T) (_ : Unit) (e : σ.candidateIndices T) : Prop :=
  let t := σ.childAt β ℓ s.val e.val.1 e.val.2
  t ∈ T ∧ ¬coincident s.val ∧ ¬coincident t ∧
  D t = σ.mat *ᵥ D s.val + σ.stepDefect s.val e.val.1 e.val.2

/-- Full surviving rows are precisely complete closure, noncoincidence
and the exact original phase equations, in one child-mass test. -/
theorem all_native_rows_full_iff {β : ℝ} {ℓ : Fin n → ℝ} (hβ : 1 < β)
    (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n)) (overlap : ∀ s ∈ T, IsOverlap ℓ s)
    (D : Overlap n → Fin n → ℤ) :
    let B := σ.nativeCandidateKernel (zero_lt_one.trans hβ) hℓ T overlap
    let K := killIndexed B (σ.nativeCandidatePasses (β := β) (ℓ := ℓ) T D)
    (∀ s : T, ∑ e, K.weight s () e = 1) ↔
      (∀ s ∈ T, ¬ coincident s) ∧
      ∀ s ∈ T, ∀ j k : ℕ, j < (σ.img s.1).length → k < (σ.img s.2.1).length →
        IsOverlap ℓ (σ.childAt β ℓ s j k) →
        σ.childAt β ℓ s j k ∈ T ∧
        D (σ.childAt β ℓ s j k) = σ.mat *ᵥ D s + σ.stepDefect s j k := by
  classical
  let B := σ.nativeCandidateKernel (zero_lt_one.trans hβ) hℓ T overlap
  let passes := σ.nativeCandidatePasses (β := β) (ℓ := ℓ) T D
  change (∀ s : T, ∑ e, (killIndexed B passes).weight s () e = 1) ↔ _
  have full (s : T) : (∑ e, B.weight s () e) = 1 :=
    σ.candidateWeight_sum (zero_lt_one.trans hβ) hℓ s.property (overlap s.val s.property)
  have criterion (s : T) := killed_row_is_full_iff B passes s () (full s)
  have legal (s : T) (e : σ.candidateIndices T) :
      0 < B.weight s () e ↔
        e.val ∈ σ.pairsOf s.val ∧ IsOverlap ℓ (σ.childAt β ℓ s.val e.val.1 e.val.2) :=
    σ.candidateWeight_positive_iff (zero_lt_one.trans hβ) hℓ (overlap s.val s.property) e.val
  constructor
  · intro survives
    have good (s : T) (e : σ.candidateIndices T) (he : 0 < B.weight s () e) :
        passes s () e := (criterion s).mp (survives s) e he
    constructor
    · intro s hs
      have witness : ∃ e : σ.candidateIndices T, 0 < B.weight ⟨s,hs⟩ () e := by
        by_contra! h
        have zero : ∑ e, B.weight ⟨s,hs⟩ () e = 0 :=
          sum_eq_zero (fun e _ => le_antisymm (h e) (B.nonneg _ _ _))
        exact one_ne_zero ((full ⟨s,hs⟩).symm.trans zero)
      obtain ⟨e,he⟩ := witness
      exact (good ⟨s,hs⟩ e he).2.1
    · intro s hs j k hj hk hov
      have valid : (j,k) ∈ σ.pairsOf s := by simp [pairsOf, hj, hk]
      let e : σ.candidateIndices T := ⟨(j,k), σ.pairsOf_le_candidateIndices hs valid⟩
      have check := good ⟨s,hs⟩ e ((legal _ e).mpr ⟨valid,hov⟩)
      exact ⟨check.1,check.2.2.2⟩
  · rintro ⟨nc,edges⟩ s
    apply (criterion s).mpr
    intro e he
    obtain ⟨pair,hov⟩ := (legal s e).mp he
    have valid : e.val.1 < (σ.img s.val.1).length ∧ e.val.2 < (σ.img s.val.2.1).length := by
      simpa [pairsOf] using pair
    obtain ⟨inside,eq⟩ := edges s.val s.property e.val.1 e.val.2 valid.1 valid.2 hov
    exact ⟨inside,nc _ s.property,nc _ inside,eq⟩

end PisotSpec.Subst
