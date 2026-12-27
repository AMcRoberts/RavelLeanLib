import Foundations.Substitutions.Dynamics.LapGap

/-! The shared retained centre: placement of the first advancing discrepancy.

With one common retained centre the two retained words agree, index by index, on
the whole collar at every lap. So the first unmatched advancing cuts of both
occurrences have their straddlers in one common retained word. The two integer
deficits there differ by an exact word and are never equal. -/

namespace PisotSpec.SharedPatch

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary LapCentres
open CentreExclusion RightCorridor CentreChart LapGap

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
  {P Q X Y X' Y' : Tile n} {B lo hi : ℝ} {m k : ℕ} {g : ℕ → Rec n} {U U' : List (Fin n)} {D : Fin n → ℤ}

/-- The part of the image to the right of the centre tile is never empty. -/
theorem right_part (lengths : sigma.LengthVec beta ell) {w p u v : List (Fin n)} {q : Fin n}
    (C : Centre sigma beta ell k U w p q u v) :
    len ell v = (beta^k-1) * (len ell p + ell q) - len ell U ∧ 0 < len ell v := by
  have a := congrArg (len ell) C.word
  have b := congrArg (len ell) C.fix
  have c := len_image lengths k [q]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at c
  rw [len_append, len_append, len_image lengths] at a
  rw [c, len_append, len_cons, len_cons, len_nil, add_zero] at b
  have e : len ell v = (beta^k-1) * (len ell p + ell q) - len ell U := by linarith
  exact ⟨e,by rw [e]; linarith [C.hi]⟩

/-- A letter placed before physical length `B` lies in the collar. -/
theorem in_collar {ell : Fin n → ℝ} {B : ℝ} {w Z : List (Fin n)} {q : Fin n}
    (cov : B ≤ len ell w) (h : Z ++ [q] <+: w) (short : len ell Z < B) (pos : ∀ a, 0 < ell a) : Z ++ [q] <+: capw ell B w := by
  rcases List.prefix_or_prefix_of_prefix h (capw_prefix ell B w) with p | p
  · exact p
  · rcases List.prefix_concat_iff.mp p with p | p
    · rw [p]
    · exfalso
      obtain ⟨t,ht⟩ := p
      have a := capw_len cov
      rw [← ht, len_append] at short
      linarith [len_nonneg pos t]

/-- With one shared centre, the two retained collars are the same word, at every
lap. -/
theorem shared_collar (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {p u v u' v' : List (Fin n)} {q : Fin n}
    (C : Centre sigma beta ell k U' (g 0).υ p q u v) (C' : Centre sigma beta ell k U' (g 0).υ' p q u' v') (N : ℕ) :
    capw ell B (g N).υ = capw ell B (g N).υ' := by
  have big := I.big expands
  have bk : 0 < beta^k-1 := by linarith
  have uu : u = u' := List.append_cancel_left (C.word.symm.trans C'.word)
  subst uu
  have vv : v = v' := by
    have := List.append_cancel_left (C.fix.symm.trans C'.fix)
    exact (List.cons.inj this).2
  subst vv
  obtain ⟨_,v0⟩ := right_part lengths C
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt ((beta^k-1) * B / len ell v + 1) big
  have long : B ≤ len ell (p ++ q::right sigma k v M) := by
    rw [len_append, len_cons]
    have r : B < len ell (right sigma k v M) := by
      refine lt_of_mul_lt_mul_left ?_ bk.le
      rw [right_len lengths, mul_comm M k, pow_mul]
      have : (beta^k-1) * B / len ell v < (beta^k)^M - 1 := by linarith
      exact (div_lt_iff₀ v0).mp this
    linarith [len_nonneg lengths.1 p, lengths.1 q]
  have a := centre_grow (w := fun N => (g N).υ) C (fun N => (I.link N).2.2.2.2.2.1) M
  have a' := centre_grow (w := fun N => (g N).υ') C' (fun N => (I.link N).2.2.2.2.2.2) M
  have e : capw ell B (g M).υ = capw ell B (g M).υ' := (capw_eq a long).trans (capw_eq a' long).symm
  obtain ⟨_,_,c₃,c₄,_⟩ := I.collar M
  obtain ⟨_,_,d₃,d₄,_⟩ := I.collar N
  rw [← d₃, ← d₄, c₃, c₄, e]

/-- Explicit index match: an indexed retained letter read before length `B` at one
occurrence is read at the same index at the other. -/
theorem index_match (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {p u v u' v' : List (Fin n)} {q : Fin n}
    (C : Centre sigma beta ell k U' (g 0).υ p q u v) (C' : Centre sigma beta ell k U' (g 0).υ' p q u' v') (N : ℕ)
    {Z : List (Fin n)} {r : Fin n} (short : len ell Z < B) : Z ++ [r] <+: (g N).υ ↔ Z ++ [r] <+: (g N).υ' := by
  have e := shared_collar lengths expands I C C' N
  have c := I.covers N
  constructor
  · intro h
    have := in_collar c.2.2.1 h short lengths.1
    rw [e] at this
    exact this.trans (capw_prefix _ _ _)
  · intro h
    have := in_collar c.2.2.2 h short lengths.1
    rw [← e] at this
    exact this.trans (capw_prefix _ _ _)

/-- The strict retained straddler at the second occurrence. -/
theorem straddler_two (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {E : Fin n → ℤ}
    (W : Win sigma beta ell k U B 0 E) (c : Cuts (g 0).τ' 0 E) :
    ∃ Z q, Z ++ [q] <+: (g 0).υ' ∧ observedLength ell (D + ab Z) < observedLength ell E ∧
      observedLength ell E < observedLength ell (D + ab (Z ++ [q])) ∧ D + ab Z - E ≠ 0 ∧ D + ab (Z ++ [q]) - E ≠ 0 := by
  have free := (I.orig lengths hb 0 E W).2
  have freeP := (I.origP pisot lengths 0 E W).2
  obtain ⟨E0,top⟩ := W
  simp only [laps, zero_mul, pow_zero, one_mul] at top
  rw [← len_ab, len_nil, zero_add] at top
  obtain ⟨Z,q,h,x,y⟩ := crossing lengths.1 (g 0).υ' (observedLength ell E - observedLength ell D)
    (by linarith [I.negD]) (by
      obtain ⟨_,_,_,s₄,_⟩ := I.adv 0
      have r := I.room 0
      rw [zero_mul, add_zero] at r s₄
      have e₂ := s₄.end_pos lengths
      rw [length_add] at e₂
      have inS : Y' ∈ (open Classical in ({P,Q} : Finset (Tile n))) := by
        classical
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases I.arms' with h | h <;> simp [h.2]
      have i := mul_le_mul_of_nonneg_left (I.family.inside Y' inS).2 (pow_pos hb m).le
      have ld := congrArg (observedLength ell) (I.disp 0)
      rw [length_sub] at ld
      linarith [r.2.2.2])
  have l₁ : observedLength ell (D + ab Z) ≤ observedLength ell E := by rw [length_add, ← len_ab]; linarith
  have l₂ : observedLength ell E < observedLength ell (D + ab (Z ++ [q])) := by
    rw [length_add, ← len_ab, len_append, len_cons, len_nil]; linarith
  have ne : D + ab Z - E ≠ 0 := fun z => free ⟨c,Z,(List.prefix_append Z [q]).trans h,(sub_eq_zero.mp z).symm⟩
  have apart : observedLength ell (D + ab Z) ≠ observedLength ell E := by
    intro e
    obtain ⟨Zc,zc,hE⟩ := c
    exact freeP Zc Z zc ((List.prefix_append Z [q]).trans h)
      (by rw [hE, zero_add, ← len_ab]) e.symm
  refine ⟨Z,q,h,lt_of_le_of_ne l₁ apart,l₂,ne,fun z => ?_⟩
  have := sub_eq_zero.mp z
  rw [this] at l₂
  exact lt_irrefl _ l₂

/-- Both straddlers in the one common retained word. `a` is the shorter and `a'`
the longer first advancing letter. The retained tile `q₁` strictly contains the
cut after `a`, the retained tile `q₂` strictly contains the cut after `a'`. Both
are read at the same indices by both retained arms, `q₁` is not later than `q₂`,
and `κ` is the literal word from the start of `q₁` to the start of `q₂`. The two
integer deficits differ by `ab κ - (e_a' - e_a)`, so the coordinate `a` strictly
increases and the two deficits are never equal. -/
theorem two_straddlers (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (large : 2 * ∑ a : Fin n, ell a ≤ B)
    {p u v u' v' : List (Fin n)} {q : Fin n}
    (C : Centre sigma beta ell k U' (g 0).υ p q u v) (C' : Centre sigma beta ell k U' (g 0).υ' p q u' v')
    {a a' : Fin n} {s s' : List (Fin n)} (hA : (g 0).τ = a::s) (hC : (g 0).τ' = a'::s') (short : ell a < ell a') :
    ∃ (Z₁ κ : List (Fin n)) (q₁ q₂ : Fin n),
      (Z₁ ++ [q₁] <+: (g 0).υ ∧ Z₁ ++ [q₁] <+: (g 0).υ') ∧
      ((Z₁ ++ κ) ++ [q₂] <+: (g 0).υ ∧ (Z₁ ++ κ) ++ [q₂] <+: (g 0).υ') ∧
      (observedLength ell (D + ab Z₁) < ell a ∧ ell a < observedLength ell (D + ab (Z₁ ++ [q₁]))) ∧
      (observedLength ell (D + ab (Z₁ ++ κ)) < ell a' ∧ ell a' < observedLength ell (D + ab (Z₁ ++ κ ++ [q₂]))) ∧
      (κ = [] ∧ q₁ = q₂ ∨ ∃ κ₁, κ = q₁::κ₁) ∧
      (D + ab (Z₁ ++ κ) - ab [a']) - (D + ab Z₁ - ab [a]) = ab κ - (ab [a'] - ab [a]) ∧
      (D + ab Z₁ - ab [a]) a + 1 ≤ (D + ab (Z₁ ++ κ) - ab [a']) a ∧
      D + ab (Z₁ ++ κ) - ab [a'] ≠ D + ab Z₁ - ab [a] ∧
      D + ab Z₁ - ab [a] ≠ 0 ∧ D + ab (Z₁ ++ [q₁]) - ab [a] ≠ 0 ∧
      D + ab (Z₁ ++ κ) - ab [a'] ≠ 0 ∧ D + ab (Z₁ ++ κ ++ [q₂]) - ab [a'] ≠ 0 := by
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  have ne : a ≠ a' := fun h => by rw [h] at short; exact lt_irrefl _ short
  have cap (x : Fin n) : ell x ≤ ∑ a : Fin n, ell a :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ x)
  have roof0 : 0 < ∑ a : Fin n, ell a := (pos a).trans_le (cap a)
  have one (x : Fin n) : observedLength ell (ab [x]) = ell x := by rw [← len_ab, len_cons, len_nil, add_zero]
  have dD : -observedLength ell D < ∑ a : Fin n, ell a := by
    obtain ⟨_,_,_,_,_,_,_,_,b,_,_,_,_,_,_,_,_,h⟩ := I.adv 0
    rw [← I.disp 0, length_sub]
    linarith [cap b]
  have win (x : Fin n) : Win sigma beta ell k U B 0 (ab [x]) := by
    refine ⟨by rw [one]; exact (pos x).le,?_⟩
    simp only [laps, zero_mul, pow_zero, one_mul]
    rw [← len_ab, len_nil, zero_add, one]
    linarith [cap x]
  obtain ⟨Z₁,q₁,h₁,x₁,y₁,n₁,n₁'⟩ := straddler lengths hb pisot I (win a) ⟨[a],by rw [hA]; simp,by simp⟩
  obtain ⟨Z₂,q₂,h₂,x₂,y₂,n₂,n₂'⟩ := straddler_two lengths hb pisot I (win a') ⟨[a'],by rw [hC]; simp,by simp⟩
  rw [one] at x₁ y₁ x₂ y₂
  have b₁ : len ell Z₁ < B := by
    rw [length_add, ← len_ab] at x₁; linarith [cap a]
  have b₂ : len ell Z₂ < B := by
    rw [length_add, ← len_ab] at x₂; linarith [cap a']
  have h₁' := (index_match lengths expands I C C' 0 b₁).mp h₁
  have h₂' := (index_match lengths expands I C C' 0 b₂).mpr h₂
  have order : Z₁.length ≤ Z₂.length := by
    by_contra! lt
    obtain ⟨t,ht⟩ := longer h₂' h₁ lt
    rw [← ht, length_add, ← len_ab, len_append] at x₁
    rw [length_add, ← len_ab] at y₂
    linarith [len_nonneg pos t]
  obtain ⟨κ,rfl⟩ := List.prefix_of_prefix_length_le ((List.prefix_append Z₁ [q₁]).trans h₁)
    ((List.prefix_append Z₂ [q₂]).trans h₂') order
  have diff : (D + ab (Z₁ ++ κ) - ab [a']) - (D + ab Z₁ - ab [a]) = ab κ - (ab [a'] - ab [a]) := by
    rw [ab_append]; abel
  have coord : (D + ab Z₁ - ab [a]) a + 1 ≤ (D + ab (Z₁ ++ κ) - ab [a']) a := by
    have h := congrFun diff a
    have κ0 : 0 ≤ ab κ a := by simp [ab]
    have e₁ : ab [a] a = 1 := by simp [ab]
    have e₂ : ab [a'] a = 0 := by simp [ab, ne.symm]
    simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
    simp only [e₁, e₂] at h ⊢
    omega
  refine ⟨Z₁,κ,q₁,q₂,⟨h₁,h₁'⟩,⟨h₂',h₂⟩,⟨x₁,y₁⟩,⟨x₂,y₂⟩,?_,diff,coord,?_,n₁,n₁',n₂,n₂'⟩
  · cases κ with
    | nil =>
      left
      rw [List.append_nil] at h₂'
      exact ⟨rfl,last_eq h₁ h₂'⟩
    | cons x κ₁ =>
      right
      refine ⟨κ₁,?_⟩
      have : Z₁ ++ [x] <+: (g 0).υ := by
        refine List.IsPrefix.trans ?_ h₂'
        exact ⟨κ₁ ++ [q₂],by simp⟩
      rw [last_eq h₁ this]
  · intro e
    have := congrFun e a
    omega

/-- Complete comparison inside the matched collar. On one common retained cut the
two original tests read the same retained prefix. Both fail, so the retained word
avoids every cut of both advancing words: the retained prefix differences are
outside both explicit lists. -/
theorem common_prefix_avoids (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {p u v u' v' : List (Fin n)} {q : Fin n}
    (C : Centre sigma beta ell k U' (g 0).υ p q u v) (C' : Centre sigma beta ell k U' (g 0).υ' p q u' v')
    {Z Y₁ Y₂ : List (Fin n)} {r : Fin n} (hZ : Z ++ [r] <+: (g 0).υ) (short : len ell Z < B)
    (h₁ : Y₁ <+: (g 0).τ) (h₂ : Y₂ <+: (g 0).τ') (b₁ : len ell Y₁ < B) (b₂ : len ell Y₂ < B) :
    D ≠ ab Y₁ - ab Z ∧ D ≠ ab Y₂ - ab Z := by
  have hb := zero_lt_one.trans expands
  have hZ' := (index_match lengths expands I C C' 0 short).mp hZ
  have win (Y₁ : List (Fin n)) (b : len ell Y₁ < B) : Win sigma beta ell k U B 0 (ab Y₁) := by
    refine ⟨by rw [← len_ab]; exact len_nonneg lengths.1 _,?_⟩
    simp only [laps, zero_mul, pow_zero, one_mul]
    rw [← len_ab, len_nil, zero_add, ← len_ab]
    exact b
  constructor
  · intro e
    exact (I.orig lengths hb 0 _ (win Y₁ b₁)).1 ⟨⟨Y₁,h₁,by simp⟩,Z,(List.prefix_append Z [r]).trans hZ,by rw [e]; abel⟩
  · intro e
    exact (I.orig lengths hb 0 _ (win Y₂ b₂)).2 ⟨⟨Y₂,h₂,by simp⟩,Z,(List.prefix_append Z [r]).trans hZ',by rw [e]; abel⟩

end PisotSpec.SharedPatch
