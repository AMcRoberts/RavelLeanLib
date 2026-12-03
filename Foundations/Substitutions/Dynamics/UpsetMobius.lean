import Mathlib

/-! # Möbius inversion over an upward-closed family of subsets

REDUCTION_THEOREM.md, Lemma 7: the non-generic bracket `B` is defined on invariant configurations of size ≥ cr + 1 (an
upward-closed family); its Möbius transform `w` over that family recovers `B` on every member. Here orbits are the
elements of `ι`, and `P` is "total size ≥ cr + 1", which is upward closed because sizes are additive and positive. -/

namespace Foundations.Substitutions.Dynamics.UpsetMobius

open Finset

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Möbius transform restricted to the family `P`. -/
def mob (P : Finset ι → Prop) [DecidablePred P] (B : Finset ι → R) (S : Finset ι) : R :=
  ∑ T ∈ S.powerset.filter P, (-1 : R) ^ (S \ T).card * B T

/-- `∑_{R ⊆ X} (−1)^{|R|} = [X = ∅]` in any commutative ring. -/
lemma sum_powerset_neg_one_pow_card' (X : Finset ι) :
    (∑ Z ∈ X.powerset, (-1 : R) ^ Z.card) = if X = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := X))
  push_cast at h
  rw [h]

/-- For `T ⊆ U` inside an upward-closed family, the alternating sum over the interval `[T, U]` is `[T = U]`. -/
lemma interval_sum (P : Finset ι → Prop) [DecidablePred P] (hP : ∀ T S, T ⊆ S → P T → P S)
    (U T : Finset ι) (hTU : T ⊆ U) (hT : P T) :
    ∑ S ∈ (U.powerset.filter P).filter (fun S => T ⊆ S), (-1 : R) ^ (S \ T).card =
      if T = U then 1 else 0 := by
  have hset : (U.powerset.filter P).filter (fun S => T ⊆ S) = (U \ T).powerset.image (fun Z => T ∪ Z) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨⟨hSU, -⟩, hTS⟩
      exact ⟨S \ T, sdiff_subset_sdiff hSU (subset_refl _), union_sdiff_of_subset hTS⟩
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨⟨union_subset hTU (hZ.trans sdiff_subset), hP T _ subset_union_left hT⟩, subset_union_left⟩
  have hdisj : ∀ Z : Finset ι, Z ⊆ U \ T → Disjoint Z T := fun Z hZ => disjoint_of_subset_left hZ sdiff_disjoint
  rw [hset, sum_image]
  · have hc : ∀ Z ∈ (U \ T).powerset, ((T ∪ Z) \ T).card = Z.card := by
      intro Z hZ
      rw [mem_powerset] at hZ
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint (hdisj Z hZ)]
    rw [sum_congr rfl (fun Z hZ => by rw [hc Z hZ]), sum_powerset_neg_one_pow_card']
    by_cases h : T = U
    · subst h; simp
    · have : U \ T ≠ ∅ := by
        intro h0
        exact h (subset_antisymm hTU (sdiff_eq_empty_iff_subset.1 h0))
      rw [if_neg this, if_neg h]
  · intro Z hZ Z' hZ' h
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hZ hZ'
    have := congrArg (· \ T) h
    simp only at this
    rwa [union_sdiff_left, union_sdiff_left, sdiff_eq_self_of_disjoint (hdisj Z hZ),
      sdiff_eq_self_of_disjoint (hdisj Z' hZ')] at this

/-- **Möbius inversion over an up-set.** If `P` is upward closed and `P U`, the `P`-restricted Möbius transform sums
back to `B U` over the members of `P` below `U`. -/
theorem sum_mob (P : Finset ι → Prop) [DecidablePred P] (hP : ∀ T S, T ⊆ S → P T → P S)
    (B : Finset ι → R) (U : Finset ι) (hU : P U) :
    ∑ S ∈ U.powerset.filter P, mob P B S = B U := by
  unfold mob
  rw [Finset.sum_comm' (t' := U.powerset.filter P)
      (s' := fun T => (U.powerset.filter P).filter (fun S => T ⊆ S))]
  · rw [sum_congr rfl (fun T hT => by
        rw [← sum_mul, interval_sum P hP U T (mem_powerset.1 (mem_filter.1 hT).1) (mem_filter.1 hT).2])]
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq']
    rw [if_pos (mem_filter.2 ⟨mem_powerset.2 (subset_refl U), hU⟩)]
  · intro S T
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSU, hPS⟩, hTS, hPT⟩
      exact ⟨⟨⟨hSU, hPS⟩, hTS⟩, hTS.trans hSU, hPT⟩
    · rintro ⟨⟨⟨hSU, hPS⟩, hTS⟩, -, hPT⟩
      exact ⟨⟨hSU, hPS⟩, hTS, hPT⟩

end Foundations.Substitutions.Dynamics.UpsetMobius
