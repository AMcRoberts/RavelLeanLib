import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# A sound constructed family of reducible-owned obstructions: aligned pair systems

Construction side of the count identity (`source_preserving_exhaustion` needs a constructed set that
is sound: contained in the bad sources and in the eligible ones).

An *aligned pair system* for `σ` is a finite set `S` of letter pairs such that every pair has
distinct letters of equal length whose images have the same number of letters, with the position-wise
pairs of letters again in `S`.

* `alignedPairs_trap`: then `{(a, b, 0) : (a, b) ∈ S}` is a non-coincident, child-closed overlap set.
* `not_invertiblePisot_of_alignedPairs`: an invertible Pisot substitution has no nonempty aligned pair
  system (distinct letters have distinct lengths).

So every source carrying a nonempty aligned pair system is bad and reducible-owned. This is only the
aligned part of the construction; moving obstructions are not covered.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n) {β : ℝ} {ℓ : Fin n → ℝ}

/-- An aligned pair system. -/
structure AlignedPairs (ℓ : Fin n → ℝ) (S : Finset (Fin n × Fin n)) : Prop where
  ne : ∀ p ∈ S, p.1 ≠ p.2
  len : ∀ p ∈ S, ℓ p.1 = ℓ p.2
  size : ∀ p ∈ S, (σ.img p.1).length = (σ.img p.2).length
  step : ∀ p ∈ S, ∀ j (h₁ : j < (σ.img p.1).length) (h₂ : j < (σ.img p.2).length),
    ((σ.img p.1)[j], (σ.img p.2)[j]) ∈ S

theorem pos_mono_of_pos (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length) : pos ℓ w i ≤ pos ℓ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ k hik ih =>
    have hk : k < w.length := hj
    rw [pos_succ ℓ w k hk]
    linarith [ih (le_of_lt hk), hpos w[k]]

variable {σ}

/-- In an aligned pair system the two images have the same cut positions. -/
theorem AlignedPairs.pos_eq {S : Finset (Fin n × Fin n)} (hS : σ.AlignedPairs ℓ S)
    {p : Fin n × Fin n} (hp : p ∈ S) :
    ∀ j, j ≤ (σ.img p.1).length → pos ℓ (σ.img p.1) j = pos ℓ (σ.img p.2) j := by
  intro j
  induction j with
  | zero => intro _; rw [pos_zero, pos_zero]
  | succ j ih =>
    intro hj
    have h₁ : j < (σ.img p.1).length := hj
    have h₂ : j < (σ.img p.2).length := by rw [← hS.size p hp]; exact h₁
    rw [pos_succ ℓ _ j h₁, pos_succ ℓ _ j h₂, ih (le_of_lt h₁)]
    have := hS.len _ (hS.step p hp j h₁ h₂)
    simp only at this
    rw [this]

/-- **Soundness of the aligned construction.** The aligned states of an aligned pair system form a
non-coincident, child-closed set of overlaps. -/
theorem alignedPairs_trap (hℓ : σ.LengthVec β ℓ) (S : Finset (Fin n × Fin n))
    (hS : σ.AlignedPairs ℓ S) :
    (∀ o ∈ S.image (fun p => ((p.1, p.2, (0 : ℝ)) : Overlap n)),
        IsOverlap ℓ o ∧ ¬ coincident o) ∧
      (∀ o ∈ S.image (fun p => ((p.1, p.2, (0 : ℝ)) : Overlap n)), ∀ c,
        σ.IsChild β ℓ o c → c ∈ S.image (fun p => ((p.1, p.2, (0 : ℝ)) : Overlap n))) := by
  have hpos := hℓ.1
  constructor
  · intro o ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    refine ⟨⟨hpos _, ?_⟩, fun hc => hS.ne p hp hc.1⟩
    simp only
    linarith [hpos p.2]
  · intro o ho c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j, k, hj, hk, rfl, h1, h2⟩ := hc
    have hj' : j < (σ.img p.1).length := hj
    have hk' : k < (σ.img p.2).length := hk
    have hsize := hS.size p hp
    have heq := hS.pos_eq hp
    dsimp only at h1 h2
    rw [mul_zero, zero_add] at h1 h2
    have hjk : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- j < k
        have hm := pos_mono_of_pos hpos (σ.img p.1) (Nat.succ_le_of_lt hlt)
          (by rw [hsize]; exact le_of_lt hk')
        rw [pos_succ ℓ _ j hj', heq k (by rw [hsize]; exact le_of_lt hk')] at hm
        linarith
      · -- k < j
        have hm := pos_mono_of_pos hpos (σ.img p.2) (Nat.succ_le_of_lt hgt)
          (by rw [← hsize]; exact le_of_lt hj')
        rw [pos_succ ℓ _ k hk', ← heq j (le_of_lt hj')] at hm
        linarith
    subst hjk
    have h0 : β * (0 : ℝ) + pos ℓ (σ.img p.2) j - pos ℓ (σ.img p.1) j = 0 := by
      rw [heq j (le_of_lt hj')]; ring
    refine Finset.mem_image.mpr ⟨((σ.img p.1)[j], (σ.img p.2)[j]), hS.step p hp j hj' hk', ?_⟩
    dsimp only
    rw [h0]

variable (σ)

/-- **The aligned construction is reducible-owned.** No invertible Pisot substitution has a nonempty
aligned pair system. -/
theorem not_invertiblePisot_of_alignedPairs (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    (S : Finset (Fin n × Fin n)) (hS : σ.AlignedPairs ℓ S) (hne : S.Nonempty) : ¬ σ.InvertiblePisot := by
  intro hσ
  obtain ⟨p, hp⟩ := hne
  exact hS.ne p hp (σ.length_injective_of_invertiblePisot hσ hP hℓ (hS.len p hp))

end Subst

end PisotSpec
