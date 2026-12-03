import Foundations.Substitutions.Dynamics.SeamCoincidence

/-!
# The seam reduction of the trap form of the Pisot conjecture

Targets (stated as `Prop`s, not assumed):

* `SeamHolding σ β ℓ` — every nonempty finite child-closed set of non-coincident overlaps holds a left
  seam `(x, y, 0)` or a right seam `(x, y, ℓ x − ℓ y)` (census: 876/876 traps).
* `PrefixSC σ` / `SuffixSC σ` — prefix / suffix strong coincidence for every letter pair.

Proved:

* `suffixCoincidence_excludes_rightSeam`: a right seam whose letters satisfy suffix strong coincidence
  lies in no trap (mirror of `strongCoincidence_excludes_seam`).
* `no_trap_of_seam_reduction`: `SeamHolding ∧ PrefixSC ∧ SuffixSC ⇒` no nonempty finite child-closed
  non-coincident set — in particular no real trap.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Prefix strong coincidence for every pair of distinct letters. -/
def PrefixSC : Prop :=
  ∀ c d : Fin n, c ≠ d → ∃ m i k, ∃ (hi : i < (σ.iter m c).length) (hk : k < (σ.iter m d).length),
    (σ.iter m c)[i] = (σ.iter m d)[k] ∧
      ∀ a, ((σ.iter m c).take i).count a = ((σ.iter m d).take k).count a

/-- Suffix strong coincidence for every pair of distinct letters. -/
def SuffixSC : Prop :=
  ∀ c d : Fin n, c ≠ d → ∃ m i k, ∃ (hi : i < (σ.iter m c).length) (hk : k < (σ.iter m d).length),
    (σ.iter m c)[i] = (σ.iter m d)[k] ∧
      ∀ a, ((σ.iter m c).drop (i + 1)).count a = ((σ.iter m d).drop (k + 1)).count a

/-- Every nonempty finite child-closed non-coincident set holds a left or a right seam.
WARNING: FALSE for irreducible Pisot substitutions (virtual traps, `not_seamHolding_doubling`); use the owned
form `SeamHoldingOwned` (`SeamReductionOwned.lean`). -/
def SeamHolding (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  ∀ T : Finset (Overlap n), T.Nonempty → (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) →
    (∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) →
    ∃ x y : Fin n, (x, y, (0 : ℝ)) ∈ T ∨ (x, y, ℓ x - ℓ y) ∈ T

theorem count_take_add_drop (w : List (Fin n)) (i : ℕ) (hi : i < w.length) (a : Fin n) :
    (w.take i).count a + (if a = w[i] then 1 else 0) + (w.drop (i + 1)).count a = w.count a := by
  conv_rhs => rw [← List.take_append_drop (i + 1) w]
  rw [List.count_append, count_take_succ w a i hi]

/-- **Right seams and suffix strong coincidence.** -/
theorem suffixCoincidence_excludes_rightSeam {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hβ : 0 < β) (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnc : ∀ o ∈ T, ¬ coincident o) {c d : Fin n} (hcd : (c, d, ℓ c - ℓ d) ∈ T)
    (m i k : ℕ) (hi : i < (σ.iter m c).length) (hk : k < (σ.iter m d).length)
    (hlet : (σ.iter m c)[i] = (σ.iter m d)[k])
    (hcnt : ∀ a, ((σ.iter m c).drop (i + 1)).count a = ((σ.iter m d).drop (k + 1)).count a) :
    False := by
  set X := σ.iter m c
  set Y := σ.iter m d
  set e := X[i]
  -- lengths: len X = pos X i + ℓ e + len(suffix), and likewise for Y with the same e and suffix counts
  have hlenX : ∑ a, ℓ a * (X.count a : ℝ) = β ^ m * ℓ c := by
    rw [← len_eq_count, σ.len_iter hℓ]
  have hlenY : ∑ a, ℓ a * (Y.count a : ℝ) = β ^ m * ℓ d := by
    rw [← len_eq_count, σ.len_iter hℓ]
  have hsplitX : ∀ a, (X.count a : ℝ) = ((X.take i).count a : ℝ) + (if a = e then 1 else 0) +
      ((X.drop (i + 1)).count a : ℝ) := by
    intro a; have := count_take_add_drop X i hi a; exact_mod_cast this.symm
  have hsplitY : ∀ a, (Y.count a : ℝ) = ((Y.take k).count a : ℝ) + (if a = e then 1 else 0) +
      ((Y.drop (k + 1)).count a : ℝ) := by
    intro a
    have := count_take_add_drop Y k hk a
    have he : Y[k] = e := hlet.symm
    rw [he] at this; exact_mod_cast this.symm
  have hoff : β ^ m * (ℓ c - ℓ d) + pos ℓ Y k - pos ℓ X i = 0 := by
    rw [pos_eq_count, pos_eq_count]
    have hX := hlenX; have hY := hlenY
    simp only [hsplitX, hsplitY, mul_add, Finset.sum_add_distrib] at hX hY
    have hs : ∀ a, (((X.drop (i + 1)).count a : ℕ) : ℝ) = (((Y.drop (k + 1)).count a : ℕ) : ℝ) :=
      fun a => by exact_mod_cast hcnt a
    simp only [hs] at hX
    linarith
  have hov : IsOverlap ℓ (X[i], Y[k], β ^ m * (ℓ c - ℓ d) + pos ℓ Y k - pos ℓ X i) := by
    rw [hoff]
    exact ⟨hℓ.1 _, by simpa using hℓ.1 (Y[k])⟩
  obtain ⟨hmem, _⟩ := σ.descendant hℓ hβ T hT (fun _ => 0) 0 (by intros; simp)
    (c, d, ℓ c - ℓ d) hcd m i k hi hk hov
  exact hnc _ hmem ⟨hlet, hoff⟩

/-- **The seam reduction.** Seam holding plus prefix and suffix strong coincidence leave no trap. -/
theorem no_trap_of_seam_reduction {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (hS : σ.SeamHolding β ℓ) (hP : σ.PrefixSC) (hQ : σ.SuffixSC)
    (T : Finset (Overlap n)) (hne : T.Nonempty) (hT : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hcl : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) : False := by
  obtain ⟨x, y, hxy⟩ := hS T hne hT hcl
  have hnc : ∀ o ∈ (T : Set (Overlap n)), ¬ coincident o := fun o ho => (hT o ho).2
  have hcl' : ∀ o ∈ (T : Set (Overlap n)), ∀ c, σ.IsChild β ℓ o c → c ∈ (T : Set (Overlap n)) :=
    fun o ho c hc => hcl o ho c hc
  rcases hxy with h0 | h1
  · by_cases he : x = y
    · subst he; exact (hT _ h0).2 ⟨rfl, rfl⟩
    obtain ⟨m, i, k, hi, hk, hlet, hcnt⟩ := hP x y he
    exact σ.strongCoincidence_excludes_seam hℓ hβ (T : Set (Overlap n)) hcl' hnc h0 m i k hi hk hlet hcnt
  · by_cases he : x = y
    · subst he; exact (hT _ h1).2 ⟨rfl, by ring⟩
    obtain ⟨m, i, k, hi, hk, hlet, hcnt⟩ := hQ x y he
    exact σ.suffixCoincidence_excludes_rightSeam hℓ hβ (T : Set (Overlap n)) hcl' hnc h1 m i k hi hk hlet hcnt

/-- In the conjecture's own terms: under the seam reduction, no real trap. -/
theorem not_hasRealTrap_of_seam_reduction
    (hS : ∀ β ℓ, IsPisotPoly σ.mat.charpoly β → σ.LengthVec β ℓ → σ.SeamHolding β ℓ)
    (hP : σ.PrefixSC) (hQ : σ.SuffixSC) : ¬ σ.HasRealTrap := by
  rintro ⟨β, ℓ, hβP, hℓ, T, ⟨o, ho, _⟩, hT, hcl⟩
  have hβ : 0 < β := by linarith [hβP.2.1]
  exact σ.no_trap_of_seam_reduction hℓ hβ (hS β ℓ hβP hℓ) hP hQ T ⟨o, ho⟩ hT hcl

end Subst

end PisotSpec
