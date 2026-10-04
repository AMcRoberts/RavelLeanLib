import Foundations.Substitutions.GreedyOrbitConstruction
import Foundations.Substitutions.ParryReturnLattice

/-!
# From the greedy method domain to the canonical Parry presentation

The real states `x_k` of the greedy orbit of `1` (for a `GreedyMethodDomain`)
take only finitely many values, because the integer coordinate vectors lie in
the explicit box.  Hence the orbit has a first zero or first repeat.  Cutting
there gives the `CanonicalGreedyOrbit`; no admissibility hypothesis enters.
-/

namespace Foundations.Substitutions.ParryReturn

open Foundations.Substitutions

/-- Real state of the greedy orbit. -/
noncomputable def greedyState {rel : List ℤ} (D : GreedyMethodDomain rel) (k : ℕ) : ℝ :=
  greedyRealEval (greedyOrbit rel D.pos D.β k) D.β

theorem greedyState_zero {rel : List ℤ} (D : GreedyMethodDomain rel) :
    greedyState D 0 = 1 := greedyRealEval_unit rel D.pos D.β

theorem greedyState_succ {rel : List ℤ} (D : GreedyMethodDomain rel) (k : ℕ) :
    greedyState D (k + 1) = Int.fract (D.β * greedyState D k) := by
  show greedyRealEval (greedyStep rel D.pos _ _) D.β = _
  rw [greedyRealEval_step rel D.pos D.β _ _ D.root, Int.fract]
  rfl

theorem greedyState_mem {rel : List ℤ} (D : GreedyMethodDomain rel) (k : ℕ) :
    0 ≤ greedyState D k ∧ greedyState D k ≤ 1 :=
  greedyRealEval_orbit_mem rel D.pos D.β D.root k

theorem greedyState_lt_one {rel : List ℤ} (D : GreedyMethodDomain rel) (k : ℕ) :
    greedyState D (k + 1) < 1 := by
  rw [greedyState_succ]; exact Int.fract_lt_one _

/-- The real states take finitely many values: coordinates lie in the box. -/
theorem greedyState_range_finite {rel : List ℤ} (D : GreedyMethodDomain rel) :
    (Set.range (greedyState D)).Finite := by
  have hfin : (Set.pi Set.univ (fun i : Fin rel.length =>
      Set.Icc (-D.box i) (D.box i))).Finite :=
    Set.Finite.pi (fun i => Set.finite_Icc _ _)
  refine (hfin.image (fun v => greedyRealEval v D.β)).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨greedyOrbit rel D.pos D.β k, ?_, rfl⟩
  intro i _
  have := D.coordinate_bound k i
  exact abs_le.mp this

/-- Some index is a zero or repeats an earlier state. -/
theorem greedyState_cut_exists {rel : List ℤ} (D : GreedyMethodDomain rel) :
    ∃ k, greedyState D k = 0 ∨ ∃ i, i < k ∧ greedyState D i = greedyState D k := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (greedyState D) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (h j).2 i hlt hij
    · exact (h i).2 j hlt hij.symm
  exact Set.infinite_range_of_injective hinj (greedyState_range_finite D)

open Classical in
/-- The first zero or first repeat. -/
noncomputable def greedyCut {rel : List ℤ} (D : GreedyMethodDomain rel) : ℕ :=
  Nat.find (greedyState_cut_exists D)

open Classical in
/-- The wrap index: `none` at a first zero, `some m` at a first repeat. -/
noncomputable def greedyWrap {rel : List ℤ} (D : GreedyMethodDomain rel) : Option ℕ :=
  if h0 : greedyState D (greedyCut D) = 0 then none
  else some (Nat.find (show ∃ i, i < greedyCut D ∧
      greedyState D i = greedyState D (greedyCut D) by
    have h := Nat.find_spec (greedyState_cut_exists D)
    rcases h with h | h
    · exact absurd h h0
    · exact h))


/-- Digits of the canonical presentation: the greedy digits before the cut. -/
noncomputable def greedyDigits {rel : List ℤ} (D : GreedyMethodDomain rel) : List ℕ :=
  (List.range (greedyCut D)).map (fun k => ⌊D.β * greedyState D k⌋₊)

theorem greedyCut_before {rel : List ℤ} (D : GreedyMethodDomain rel) {k : ℕ}
    (hk : k < greedyCut D) :
    greedyState D k ≠ 0 ∧ ∀ i, i < k → greedyState D i ≠ greedyState D k := by
  have h := Nat.find_min (greedyState_cut_exists D) hk
  push Not at h
  exact h

theorem greedyCut_pos {rel : List ℤ} (D : GreedyMethodDomain rel) : 0 < greedyCut D := by
  by_contra h
  have h0 : greedyCut D = 0 := by omega
  have hs : greedyState D (greedyCut D) = 0 ∨
      ∃ i, i < greedyCut D ∧ greedyState D i = greedyState D (greedyCut D) :=
    Nat.find_spec (greedyState_cut_exists D)
  rw [h0] at hs
  rcases hs with hs | ⟨i, hi, _⟩
  · rw [greedyState_zero] at hs; exact one_ne_zero hs
  · omega

/-- The canonical greedy orbit, produced from the domain alone. -/
noncomputable def greedyCanonicalOrbit {rel : List ℤ} (D : GreedyMethodDomain rel) :
    CanonicalGreedyOrbit (greedyDigits D) (greedyCut D) (greedyWrap D) where
  beta := D.β
  beta_gt_one := D.one_lt
  state := greedyState D
  initial := greedyState_zero D
  positive := fun k hk =>
    lt_of_le_of_ne (greedyState_mem D k).1 (Ne.symm (greedyCut_before D hk).1)
  proper := fun k hk0 _ => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact greedyState_lt_one D j
  step := fun k hk => by
    have hd : (greedyDigits D).getD k 0 = ⌊D.β * greedyState D k⌋₊ := by
      simp [greedyDigits, hk]
    have hx : 0 ≤ D.β * greedyState D k :=
      mul_nonneg (by linarith [D.one_lt]) (greedyState_mem D k).1
    rw [hd, greedyState_succ, Int.fract]
    have : ((⌊D.β * greedyState D k⌋₊ : ℕ) : ℝ) = (⌊D.β * greedyState D k⌋ : ℝ) := by
      have := Int.natCast_floor_eq_floor hx
      exact_mod_cast this
    rw [this]
  greedyDigit := fun k hk => by simp [greedyDigits, hk]
  distinct := fun i j hi hj hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (greedyCut_before D hj).2 i hlt hij
    · exact (greedyCut_before D hi).2 j hlt hij.symm
  finite := fun hw => by
    unfold greedyWrap at hw
    by_cases h0 : greedyState D (greedyCut D) = 0
    · exact h0
    · rw [dif_neg h0] at hw; cases hw
  periodic := fun m hw => by
    unfold greedyWrap at hw
    by_cases h0 : greedyState D (greedyCut D) = 0
    · rw [dif_pos h0] at hw; cases hw
    · rw [dif_neg h0] at hw
      have hm := Option.some.inj hw
      subst hm
      have hspec := Nat.find_spec (show ∃ i, i < greedyCut D ∧
          greedyState D i = greedyState D (greedyCut D) by
        rcases Nat.find_spec (greedyState_cut_exists D) with h | h
        · exact absurd h h0
        · exact h)
      exact ⟨hspec.1, hspec.2.symm⟩


open Foundations.WordSubstitution Foundations.Substitutions.ParryEndpoint
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence

/-- One-letter case: the cut at index one means `β` is an integer `≥ 2`, the
word is `0^d` with `d ≥ 2`, and the coboundary theorem applies directly. -/
theorem parry_returnLattice_eq_top_of_one (digits : List ℕ) (N : ℕ) (wrap : Option ℕ)
    (hn : 0 < N) (hN : N = 1) (hd : 2 ≤ digits.getD 0 0) (hw : wrap = none) :
    returnLattice (parrySubstitution digits N wrap hn) = ⊤ := by
  subst hN
  have hword : substituteIterate (parrySubstitution digits 1 wrap hn) 1 (⟨0, hn⟩ : Fin 1) =
      List.replicate (digits.getD 0 0) (⟨0, hn⟩ : Fin 1) := by
    simp [substituteIterate_succ, substituteIterate_zero, substituteWord_singleton,
      parrySubstitution, zeroRunSubstitution, parrySuccessor, hw]
  apply returnLattice_eq_top_of_connected _ ⟨0, hn⟩ 1
  · intro a
    refine ⟨a, ?_⟩
    rw [hword]
    have ha : a = ⟨0, hn⟩ := Subsingleton.elim _ _
    subst ha
    have hd' : 2 ≤ digits[0]?.getD 0 := by
      simpa [List.getD_eq_getElem?_getD] using hd
    refine ⟨0, by simp; omega, ?_, ?_⟩ <;> simp
  · intro a b
    rw [Subsingleton.elim a b]
    exact Relation.EqvGen.refl _

/-- **The return lattice of the greedy Parry substitution is full.**  The only
input is the `GreedyMethodDomain` (a real root above one with all conjugates
inside the unit disk); the digits, length and wrap are derived from the greedy
orbit by cutting at its first zero or repeat. -/
theorem greedy_returnLattice_eq_top {rel : List ℤ} (D : GreedyMethodDomain rel) :
    returnLattice (parrySubstitution (greedyDigits D) (greedyCut D) (greedyWrap D)
      (greedyCut_pos D)) = ⊤ := by
  by_cases hN : 2 ≤ greedyCut D
  · exact parry_returnLattice_eq_top _ _ _ (greedyCut_pos D) hN (greedyCanonicalOrbit D)
  · have h1 : greedyCut D = 1 := by have := greedyCut_pos D; omega
    have hs : greedyState D (greedyCut D) = 0 ∨
        ∃ i, i < greedyCut D ∧ greedyState D i = greedyState D (greedyCut D) :=
      Nat.find_spec (greedyState_cut_exists D)
    rw [h1] at hs
    have hx1 : greedyState D 1 = 0 := by
      rcases hs with hs | ⟨i, hi, hi2⟩
      · exact hs
      · have : i = 0 := by omega
        subst this
        have := greedyState_lt_one D 0
        rw [← hi2, greedyState_zero] at this
        exact absurd this (lt_irrefl _)
    have hw : greedyWrap D = none := by
      unfold greedyWrap
      rw [dif_pos (by rw [h1]; exact hx1)]
    have hfr := greedyState_succ D 0
    rw [hx1, greedyState_zero, mul_one] at hfr
    have hd : 2 ≤ (greedyDigits D).getD 0 0 := by
      have hg : (greedyDigits D).getD 0 0 = ⌊D.β⌋₊ := by
        simp [greedyDigits, greedyState_zero, h1]
      rw [hg]
      by_contra hlt
      have hb : ⌊D.β⌋₊ ≤ 1 := by omega
      have hfl : D.β < 2 := by
        have := Nat.lt_floor_add_one D.β
        have hc : ((⌊D.β⌋₊ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hb
        linarith
      have hf0 : Int.fract D.β = 0 := hfr.symm
      have hint : D.β = (⌊D.β⌋ : ℝ) := by
        have := Int.floor_add_fract D.β
        rw [hf0] at this; linarith
      have h1' : (1 : ℤ) < ⌊D.β⌋ := by
        have : (1 : ℝ) < (⌊D.β⌋ : ℝ) := by rw [← hint]; exact D.one_lt
        exact_mod_cast this
      have h2' : ⌊D.β⌋ < 2 := by rw [Int.floor_lt]; push_cast; exact hfl
      omega
    exact parry_returnLattice_eq_top_of_one _ _ _ (greedyCut_pos D) h1 hd hw

end Foundations.Substitutions.ParryReturn
