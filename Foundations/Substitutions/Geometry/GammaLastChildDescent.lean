import Foundations.Substitutions.Geometry.GammaCarrierClosure

/-!
# Γ-descent by last-child gap doubling, for any substitution

The box-descent step on the translation carrier `Γ` sends a state `(x, b)` with
`0 ≤ v < ω_b` (`v = E.value x`, `ω` the left Perron window) to a child
`(βx − digit(b, j), σ(b)_j)` lying in the box of its label (`exists_child_of_box`).
For the child at position `j` the gap `e = ω − v` satisfies

  `e' = λ e − (ω-weight of the letters of σ(b) after j)`,

so along a **last** child the gap is multiplied by `λ` exactly, while it stays below the
largest window. Hence any run of last children is finite, and the rank
`K(e) = least k with M < λ^k e` drops by one per last-child step.

Every non-final letter of an image is called an *anchor letter*. Any predicate containing
all of them gives a Γ-descent certificate whose lower faces are the anchored Γ-states.
`anchorLetters σ` is the smallest such predicate, so the statement holds for every
substitution with a Perron datum and weight transport; the Parry substitution
`σ(b) = 0^{d_b} · succ(b)` is the special case where the only anchor letter is `0`.

The one carrier hypothesis is that prefix vectors of images are legal returns
(`PrefixReturns`); a full return lattice implies it.
-/

namespace Foundations.Substitutions.Geometry.GammaLastChild

open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Spectral Foundations.Substitutions.Dynamics.ExactQCarrier

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Letters occurring at a non-final position of some image. -/
def anchorLetters (σ : Substitution B) (a : B) : Prop :=
  ∃ b : B, ∃ j : ℕ, ∃ hj : j + 1 < (σ b).length, (σ b).get ⟨j, by omega⟩ = a

/-- `anch` contains every non-final letter of every image. -/
def CoversNonFinal (σ : Substitution B) (anch : B → Prop) : Prop :=
  ∀ b : B, ∀ j : ℕ, ∀ hj : j + 1 < (σ b).length, anch ((σ b).get ⟨j, by omega⟩)

theorem anchorLetters_covers (σ : Substitution B) : CoversNonFinal σ (anchorLetters σ) :=
  fun b j hj => ⟨b, j, hj, rfl⟩

/-- Prefix vectors of images are legal returns. -/
def PrefixReturns (σ : Substitution B) (AT : AlphabetTable B) : Prop :=
  ∀ b : B, ∀ j : ℕ, wordVector ((σ b).take j) ∈ SubstitutionRecurrence.returnLattice σ

theorem prefixReturns_of_top (σ : Substitution B) (AT : AlphabetTable B)
    (htop : SubstitutionRecurrence.returnLattice σ = ⊤) : PrefixReturns σ AT :=
  fun _ _ => by rw [htop]; trivial


/-- Every edge of a valid prefix–suffix path is valid. -/
theorem pathValid_forall {σ : Substitution B} :
    ∀ path : List (PrefixSuffixStep B), PrefixSuffixPathValid σ path → ∀ e ∈ path, e.Valid σ
  | [], _, e, he => absurd he (List.not_mem_nil)
  | [e₀], h, e, he => by
      rw [List.mem_singleton] at he; subst he; exact h.1
  | e₀ :: e₁ :: tail, h, e, he => by
      rcases List.mem_cons.1 he with rfl | he'
      · exact h.1
      · exact pathValid_forall (e₁ :: tail) h.2.2 e he'

/-- Under `PrefixReturns`, the digit of a valid edge is a legal return. -/
theorem digit_mem_returnLattice {σ : Substitution B} {AT : AlphabetTable B}
    (hpre : PrefixReturns σ AT) {e : PrefixSuffixStep B} (he : e.Valid σ) :
    e.digit ∈ SubstitutionRecurrence.returnLattice σ := by
  have htake : (σ e.parent).take e.pre.length = e.pre := by
    rw [he]; simp
  have := hpre e.parent e.pre.length
  rw [htake] at this
  exact this

/-- Under `PrefixReturns`, every address of a path of valid edges is a legal return. -/
theorem pathLatticeAddress_mem_returnLattice {σ : Substitution B} {AT : AlphabetTable B}
    (hne : NonErasing σ) (hpre : PrefixReturns σ AT) :
    ∀ path : List (PrefixSuffixStep B), (∀ e ∈ path, e.Valid σ) →
      pathLatticeAddress σ path ∈ SubstitutionRecurrence.returnLattice σ
  | [], _ => by simp
  | e :: tail, h => by
      rw [pathLatticeAddress_cons]
      exact (SubstitutionRecurrence.returnLattice σ).add_mem
        (digit_mem_returnLattice hpre (h e List.mem_cons_self))
        (SubstitutionRecurrence.incidence_mem_returnLattice hne
          (pathLatticeAddress_mem_returnLattice hne hpre tail
            (fun e' he' => h e' (List.mem_cons_of_mem e he'))))

/-- **Exact ℚ-points are legal returns** once prefix vectors are. -/
theorem exactQ_mem_returnLattice {σ : Substitution B} {AT : AlphabetTable B}
    (hne : NonErasing σ) (hpre : PrefixReturns σ AT) {b : B} {x : StrandLattice B}
    (hx : x ∈ exactQ σ b) : x ∈ SubstitutionRecurrence.returnLattice σ := by
  obtain ⟨path, hpath, rfl⟩ := hx
  unfold mtPathLatticeAddress
  apply pathLatticeAddress_mem_returnLattice hne hpre
  intro e he
  exact pathValid_forall path hpath.1 e (List.mem_reverse.1 he)

section Defs

variable (σ : Substitution B) (R : ExactPowerBasisRing) (AT : AlphabetTable B)
variable (weight : B → ZVector) (P : PerronData σ) (E : QNativeExpandingRealization R P AT weight)

/-- `p` is a box-descent child of `q` at some prefix position. -/
def childRel (q p : QCoordinateState R.rank × B) : Prop :=
  ∃ (j : ℕ) (hj : j < (σ q.2).length),
    p.2 = (σ q.2).get ⟨j, hj⟩ ∧
    p.1 = rationalBetaMul R q.1 -
      rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ q.2).take j))

/-- `q` is in `dual S` when some box-descent child of `q` lies in `S`. -/
def gammaDual (S : Set (QCoordinateState R.rank × B)) : Set (QCoordinateState R.rank × B) :=
  {q | q ∈ exactGammaStates R σ AT weight P E ∧ ∃ p ∈ S, childRel σ R weight q p}

/-- Anchored Γ-states. -/
def anchorFaces (anch : B → Prop) : Set (QCoordinateState R.rank × B) :=
  {q | q ∈ exactGammaStates R σ AT weight P E ∧ anch q.2}

/-- A uniform bound on the window. -/
noncomputable def windowBound : ℝ := ∑ a, P.omega_dual a

theorem omega_le_windowBound (a : B) : P.omega_dual a ≤ windowBound σ P :=
  Finset.single_le_sum (f := P.omega_dual) (fun i _ => (P.omega_dual_pos i).le)
    (Finset.mem_univ a)

open Classical in
/-- Gap doubling count: `0` on anchored labels, otherwise the least `k` with
`M < λ^k (ω_b − v)`. -/
noncomputable def gapRank (anch : B → Prop) (q : QCoordinateState R.rank × B) : ℕ :=
  if anch q.2 then 0 else
    if h : ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1) then
      Nat.find h else 0

end Defs

section Law

variable (σ : Substitution B) (R : ExactPowerBasisRing) (AT : AlphabetTable B)
variable (weight : B → ZVector) (P : PerronData σ) (E : QNativeExpandingRealization R P AT weight)
variable (anch : B → Prop)

theorem gapRank_anchor (q : QCoordinateState R.rank × B) (h : anch q.2) :
    gapRank σ R AT weight P E anch q = 0 := by
  classical
  unfold gapRank; rw [if_pos h]

theorem gapRank_not_anchor (q : QCoordinateState R.rank × B) (h : ¬ anch q.2)
    (hex : ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1)) :
    gapRank σ R AT weight P E anch q = Nat.find hex := by
  classical
  unfold gapRank; rw [if_neg h, dif_pos hex]

theorem exists_doubling (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight P E) :
    ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1) := by
  have he : 0 < P.omega_dual q.2 - E.value q.1 := by linarith [hq.2.2]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (windowBound σ P / (P.omega_dual q.2 - E.value q.1))
    P.lam_gt_one
  exact ⟨k, by rwa [div_lt_iff₀ he] at hk⟩

theorem gapRank_pos (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight P E) (h : ¬ anch q.2) :
    0 < gapRank σ R AT weight P E anch q := by
  have hex := exists_doubling σ R AT weight P E q hq
  rw [gapRank_not_anchor σ R AT weight P E anch q h hex]
  by_contra hz
  have h0 : Nat.find hex = 0 := by omega
  have hspec := Nat.find_spec hex
  rw [h0] at hspec
  have := omega_le_windowBound σ P q.2
  simp only [pow_zero, one_mul] at hspec
  linarith [hq.2.1]

end Law

section Predecessor

variable (σ : Substitution B) (R : ExactPowerBasisRing) (AT : AlphabetTable B)
variable (weight : B → ZVector) (P : PerronData σ) (E : QNativeExpandingRealization R P AT weight)
variable (anch : B → Prop)

/-- The child of a carrier state at any prefix stays in the carrier. -/
theorem child_mem_carrier (hweight : ExactWeightTransportValid R σ weight)
    (hne : NonErasing σ) (hpre : PrefixReturns σ AT)
    {x : QCoordinateState R.rank} (hx : x ∈ betaLocalizedReturnCarrier R σ AT weight)
    (b : B) (j : ℕ) :
    rationalBetaMul R x -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j)) ∈
      betaLocalizedReturnCarrier R σ AT weight := by
  apply betaLocalizedReturnCarrier_sub_mem R σ AT weight hweight hne
  · exact rationalBetaMul_mem_betaLocalizedReturnCarrier R σ AT weight hne hweight hx
  · rw [← latticePowerBasisVector_wordVector]
    exact rationalizedReturn_mem_betaLocalizedReturnCarrier R σ AT weight (hpre b j)

/-- **Γ-descent predecessor law, any substitution.** A positive-rank Γ-state has a Γ child
of strictly smaller rank: either an anchored child, or the last child, along which the gap
is multiplied by `λ`. -/
theorem predecessor (hanch : CoversNonFinal σ anch)
    (hne : NonErasing σ) (hweight : ExactWeightTransportValid R σ weight)
    (hpre : PrefixReturns σ AT)
    (q : QCoordinateState R.rank × B) (hq : q ∈ exactGammaStates R σ AT weight P E)
    (hpos : 0 < gapRank σ R AT weight P E anch q) :
    ∃ p, p ∈ exactGammaStates R σ AT weight P E ∧
      gapRank σ R AT weight P E anch p < gapRank σ R AT weight P E anch q ∧
      q ∈ gammaDual σ R AT weight P E ({p} : Set (QCoordinateState R.rank × B)) := by
  classical
  have hb : ¬ anch q.2 := by
    intro h
    rw [gapRank_anchor σ R AT weight P E anch q h] at hpos
    exact lt_irrefl _ hpos
  have hlen : 0 < (σ q.2).length := List.length_pos_of_ne_nil (hne.image_ne_nil q.2)
  obtain ⟨j, hj, hval0, hval1⟩ :=
    exists_child_of_box R P AT weight E q.2 hlen q.1 hq.2.1 hq.2.2
  have hp : (rationalBetaMul R q.1 - rationalizeZVector R.rank (wordPowerBasisVector R.rank weight
      ((σ q.2).take j)), (σ q.2).get ⟨j, hj⟩) ∈ exactGammaStates R σ AT weight P E :=
    ⟨child_mem_carrier σ R AT weight hweight hne hpre hq.1 q.2 j, hval0, hval1⟩
  refine ⟨_, hp, ?_, ⟨hq, _, Set.mem_singleton _, j, hj, rfl, rfl⟩⟩
  by_cases hp2 : anch ((σ q.2).get ⟨j, hj⟩)
  · rw [gapRank_anchor σ R AT weight P E anch _ hp2]
    exact hpos
  · -- a non-anchored child is the last letter
    have hlast : j + 1 = (σ q.2).length := by
      by_contra hne'
      exact hp2 (hanch q.2 j (by omega))
    set s := (σ q.2).get ⟨j, hj⟩ with hs
    have hsplit : σ q.2 = (σ q.2).take j ++ [s] := by
      conv_lhs => rw [← List.take_append_drop j (σ q.2)]
      congr 1
      rw [List.drop_eq_getElem_cons hj]
      simp [hs, List.drop_eq_nil_of_le (by omega : (σ q.2).length ≤ j + 1)]
    have hy : E.value (rationalBetaMul R q.1 -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ q.2).take j))) =
        P.lam * E.value q.1 - (((σ q.2).take j).map P.omega_dual).sum := by
      rw [map_sub, E.beta, value_rationalize_wordPowerBasisVector_sum R P AT weight E]
    have hlam : (((σ q.2).take j).map P.omega_dual).sum + P.omega_dual s =
        P.lam * P.omega_dual q.2 := by
      have := sigma_letters_omega_dual_sum σ P q.2
      rw [hsplit] at this
      simpa [List.map_append] using this
    have hex_q := exists_doubling σ R AT weight P E q hq
    have hex_p := exists_doubling σ R AT weight P E _ hp
    have hpne : ¬ anch (rationalBetaMul R q.1 - rationalizeZVector R.rank
        (wordPowerBasisVector R.rank weight ((σ q.2).take j)), (σ q.2).get ⟨j, hj⟩).2 := hp2
    rw [gapRank_not_anchor σ R AT weight P E anch _ hpne hex_p,
      gapRank_not_anchor σ R AT weight P E anch q hb hex_q]
    have hk0 : 0 < Nat.find hex_q := by
      have := gapRank_pos σ R AT weight P E anch q hq hb
      rwa [gapRank_not_anchor σ R AT weight P E anch q hb hex_q] at this
    have hspec := Nat.find_spec hex_q
    have hnew : windowBound σ P < P.lam ^ (Nat.find hex_q - 1) *
        (P.omega_dual s - E.value (rationalBetaMul R q.1 - rationalizeZVector R.rank
          (wordPowerBasisVector R.rank weight ((σ q.2).take j)))) := by
      rw [hy]
      have hpow : P.lam ^ Nat.find hex_q = P.lam ^ (Nat.find hex_q - 1) * P.lam := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow] at hspec
      have : P.omega_dual s - (P.lam * E.value q.1 - (((σ q.2).take j).map P.omega_dual).sum) =
          P.lam * (P.omega_dual q.2 - E.value q.1) := by linarith
      rw [this]
      linarith
    have hle := Nat.find_min' hex_p hnew
    omega

/-- **Γ-descent certificate for any substitution**, anchored at any letter predicate
covering the non-final image letters. -/
noncomputable def gammaDescent (hanch : CoversNonFinal σ anch)
    (hne : NonErasing σ) (hweight : ExactWeightTransportValid R σ weight)
    (hpre : PrefixReturns σ AT) :
    ExactGammaDescent R σ AT weight P E (gammaDual σ R AT weight P E)
      (anchorFaces σ R AT weight P E anch) where
  rank := gapRank σ R AT weight P E anch
  dual_mono := by
    intro S S' hSS' q hq
    obtain ⟨hqG, p, hpS, hchild⟩ := hq
    exact ⟨hqG, p, hSS' hpS, hchild⟩
  lower_subset_target := fun q hq => hq.1
  dual_target_subset := fun q hq => hq.1
  rank_zero_address := by
    intro q hq hrank
    refine ⟨0, ?_⟩
    show q ∈ anchorFaces σ R AT weight P E anch
    refine ⟨hq, ?_⟩
    by_contra hne0
    have := gapRank_pos σ R AT weight P E anch q hq hne0
    omega
  predecessor := fun q hq hpos =>
    predecessor σ R AT weight P E anch hanch hne hweight hpre q hq hpos

/-- The canonical instance: anchored at the non-final image letters. -/
noncomputable def canonicalGammaDescent
    (hne : NonErasing σ) (hweight : ExactWeightTransportValid R σ weight)
    (hpre : PrefixReturns σ AT) :
    ExactGammaDescent R σ AT weight P E (gammaDual σ R AT weight P E)
      (anchorFaces σ R AT weight P E (anchorLetters σ)) :=
  gammaDescent σ R AT weight P E (anchorLetters σ) (anchorLetters_covers σ) hne hweight hpre

end Predecessor

end Foundations.Substitutions.Geometry.GammaLastChild
