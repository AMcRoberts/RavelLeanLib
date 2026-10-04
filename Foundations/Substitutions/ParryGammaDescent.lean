import Foundations.Substitutions.Geometry.GammaCarrierClosure
import Foundations.Substitutions.ParryReturnLattice

/-!
# The Γ-descent law of the Parry substitution

The box-descent step on the translation carrier Γ, for the Parry substitution
`σ(b) = 0^{d_b} · succ(b)`, is the β-transformation tracked against the
expansion of `1`. A state `(x, b)` with `0 ≤ v < ω_b` (`v` its Perron value,
`ω` the left Perron window) has a child that is either a label-`0` state, or
`(βx − d_b·w₀, succ b)` when `βv ≥ d_b ω₀`. Along the successor chain
`e = ω_b − v` is multiplied by `λ` at every step, because
`λ ω_b = d_b ω₀ + ω_{succ b}`, while `e` stays below the largest window. So
the chain leaves in finitely many steps, and the rank
`K(e) = least k with M < λ^k e` drops by one per step. No hypothesis on the
relation is used beyond a Perron datum for the substitution.
-/

namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.ParryEndpoint Foundations.Spectral

section Descent

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ} (hn : 0 < N) (σ : Substitution (Fin N))
variable (R : ExactPowerBasisRing) (AT : AlphabetTable (Fin N)) (weight : Fin N → ZVector)
variable (P : PerronData (σ))
variable (E : QNativeExpandingRealization R P AT weight)

/-- Legacy slab-descent anchor, not the arithmetic-zero seed of MT Property (F). -/
def parryGammaLowerFaces : Set (QCoordinateState R.rank × Fin N) :=
  {q | q ∈ exactGammaStates R (σ) AT weight P E ∧
    q.2 = (⟨0, hn⟩ : Fin N)}

/-- `p` is `q`'s box-descent child at some prefix position `j`. -/
def parryChildRel (q p : QCoordinateState R.rank × Fin N) : Prop :=
  ∃ (j : ℕ) (hj : j < (σ q.2).length),
    p.2 = (σ q.2).get ⟨j, hj⟩ ∧
    p.1 = rationalBetaMul R q.1 -
      rationalizeZVector R.rank
        (wordPowerBasisVector R.rank weight
          ((σ q.2).take j))

/-- `q` is in `dual S` when some box-descent child of `q` lies in `S`. -/
def parryGammaDual (S : Set (QCoordinateState R.rank × Fin N)) :
    Set (QCoordinateState R.rank × Fin N) :=
  {q | q ∈ exactGammaStates R (σ) AT weight P E ∧
    ∃ p ∈ S, parryChildRel σ R weight q p}

/-- MT Definition 9.3: every Gamma state has a finite admissible dual address
from arithmetic zero, at any label. This is a non-universal tiling criterion:
rel=[-1,3] has the nonterminating cycle beta-2 -> beta-2 and greedy digits
2 followed by infinitely many 1s. MT's multiplicity-one upgrade additionally
uses strong coincidence and the multiple-tiling geometry. -/
def parryMTPropertyF : Prop :=
  Foundations.RauzySubstitutionCombinatorics.geometricPropertyF
    (parryGammaDual σ R AT weight P E)
    (Foundations.RauzySubstitutionCombinatorics.lowerFaces
      (0 : QCoordinateState R.rank))
    (exactGammaStates R σ AT weight P E)

/-- A uniform bound on the window. -/
noncomputable def windowBound : ℝ := ∑ a, P.omega_dual a

theorem omega_le_windowBound (a : Fin N) : P.omega_dual a ≤ windowBound σ P := by
  unfold windowBound
  exact Finset.single_le_sum (f := P.omega_dual) (fun i _ => (P.omega_dual_pos i).le)
    (Finset.mem_univ a)

open Classical in
/-- The gap `e = ω_b − v` and its doubling count: the least `k` with `M < λ^k e`.
Defined for every state; meaningful (positive, and exactly the number of
chain steps left) on Γ. -/
noncomputable def parryRank (q : QCoordinateState R.rank × Fin N) : ℕ :=
  if q.2 = (⟨0, hn⟩ : Fin N) then 0 else
    if h : ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1) then
      Nat.find h else 0

end Descent

section Law

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ} (hn : 0 < N) (σ : Substitution (Fin N))
variable (R : ExactPowerBasisRing) (AT : AlphabetTable (Fin N)) (weight : Fin N → ZVector)
variable (P : PerronData (σ))
variable (E : QNativeExpandingRealization R P AT weight)

theorem parryRank_zero_label (q : QCoordinateState R.rank × Fin N)
    (h : q.2 = (⟨0, hn⟩ : Fin N)) : parryRank hn σ R AT weight P E q = 0 := by
  unfold parryRank; rw [if_pos h]

theorem parryRank_ne_zero_label (q : QCoordinateState R.rank × Fin N)
    (h : q.2 ≠ (⟨0, hn⟩ : Fin N))
    (hex : ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1)) :
    parryRank hn σ R AT weight P E q = Nat.find hex := by
  unfold parryRank; rw [if_neg h, dif_pos hex]

/-- The doubling count exists on Γ. -/
theorem exists_doubling (q : QCoordinateState R.rank × Fin N)
    (hq : q ∈ exactGammaStates R (σ) AT weight P E) :
    ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1) := by
  have he : 0 < P.omega_dual q.2 - E.value q.1 := by linarith [hq.2.2]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (windowBound σ P / (P.omega_dual q.2 - E.value q.1))
    P.lam_gt_one
  exact ⟨k, by rwa [div_lt_iff₀ he] at hk⟩

/-- Off label `0`, every Γ-state has positive rank: the gap `ω_b − v` is at most
`ω_b ≤ M`, so zero doublings never suffice. -/
theorem parryRank_pos (q : QCoordinateState R.rank × Fin N)
    (hq : q ∈ exactGammaStates R (σ) AT weight P E)
    (h : q.2 ≠ (⟨0, hn⟩ : Fin N)) : 0 < parryRank hn σ R AT weight P E q := by
  have hex := exists_doubling σ R AT weight P E q hq
  rw [parryRank_ne_zero_label hn σ R AT weight P E q h hex]
  by_contra hz
  have h0 : Nat.find hex = 0 := by omega
  have hspec := Nat.find_spec hex
  rw [h0] at hspec
  have := omega_le_windowBound σ P q.2
  simp only [pow_zero, one_mul] at hspec
  linarith [hq.2.1]

end Law

section Predecessor

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ} (hn : 0 < N) (σ : Substitution (Fin N))
variable (R : ExactPowerBasisRing) (AT : AlphabetTable (Fin N)) (weight : Fin N → ZVector)
variable (P : PerronData (σ))
variable (E : QNativeExpandingRealization R P AT weight)

/-- The Parry image equation, as a predicate on a substitution. -/
def ParryImages (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N)
    (σ : Substitution (Fin N)) : Prop :=
  ∀ b : Fin N, σ b = List.replicate (digits.getD b.val 0) (⟨0, hn⟩ : Fin N) ++
    (parrySuccessor N wrap b).toList

theorem parrySubstitution_images (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N) :
    ParryImages digits N wrap hn (parrySubstitution digits N wrap hn) := fun _ => rfl

/-- A letter of `0^d · o` is the zero letter, or the optional last letter at
position `d`. -/
theorem letter_in_cases (l : List (Fin N)) (d : ℕ) (z : Fin N) (o : Option (Fin N))
    (hl : l = List.replicate d z ++ o.toList) (j : ℕ) (hj : j < l.length) :
    l.get ⟨j, hj⟩ = z ∨ ∃ s, o = some s ∧ j = d ∧ l.get ⟨j, hj⟩ = s := by
  subst hl
  cases o with
  | none =>
      left
      have hjd : j < d := by simpa using hj
      simp [List.get_eq_getElem, List.getElem_append, hjd]
  | some s =>
      by_cases hjd : j < d
      · left
        simp [List.get_eq_getElem, List.getElem_append, hjd]
      · right
        have hj' : j < d + 1 := by simpa using hj
        have hjeq : j = d := by omega
        subst hjeq
        refine ⟨s, rfl, rfl, ?_⟩
        simp [List.get_eq_getElem, List.getElem_append]

/-- **The Γ-descent predecessor law of the Parry substitution.** -/
theorem parry_predecessor
    (hσ : ParryImages digits N wrap hn σ)
    (hne : NonErasing (σ))
    (hweight : ExactWeightTransportValid R (σ) weight)
    (htop : SubstitutionRecurrence.returnLattice (σ) = ⊤)
    (q : QCoordinateState R.rank × Fin N)
    (hq : q ∈ exactGammaStates R (σ) AT weight P E)
    (hpos : 0 < parryRank hn σ R AT weight P E q) :
    ∃ p, p ∈ exactGammaStates R (σ) AT weight P E ∧
      parryRank hn σ R AT weight P E p < parryRank hn σ R AT weight P E q ∧
      q ∈ parryGammaDual σ R AT weight P E ({p} : Set (QCoordinateState R.rank × Fin N)) := by
  have hb : q.2 ≠ (⟨0, hn⟩ : Fin N) := by
    intro h
    rw [parryRank_zero_label hn σ R AT weight P E q h] at hpos
    exact lt_irrefl _ hpos
  have hlen : 0 < (σ q.2).length :=
    List.length_pos_of_ne_nil (hne.image_ne_nil q.2)
  obtain ⟨j, hj, hval0, hval1⟩ :=
    exists_child_of_box R P AT weight E q.2 hlen q.1 hq.2.1 hq.2.2
  have hcarrier := child_mem_betaLocalizedReturnCarrier_of_top R
    (σ) AT weight hweight hne htop hq.1 q.2 j
  have hp : (rationalBetaMul R q.1 - rationalizeZVector R.rank (wordPowerBasisVector R.rank weight
      ((σ q.2).take j)),
      (σ q.2).get ⟨j, hj⟩) ∈
      exactGammaStates R (σ) AT weight P E :=
    ⟨hcarrier, hval0, hval1⟩
  refine ⟨_, hp, ?_, ⟨hq, _, Set.mem_singleton _, j, hj, rfl, rfl⟩⟩
  by_cases hp2 : (σ q.2).get ⟨j, hj⟩ = (⟨0, hn⟩ : Fin N)
  · rw [parryRank_zero_label hn σ R AT weight P E _ hp2]
    exact hpos
  · -- the chain continues: the child is the last letter `succ b`
    obtain hz | ⟨s, hs, hjd, hlet⟩ := letter_in_cases
      (σ q.2) (digits.getD q.2.val 0) (⟨0, hn⟩ : Fin N)
      (parrySuccessor N wrap q.2) (hσ q.2) j hj
    · exact absurd hz hp2
    · have htake : (σ q.2).take j =
          List.replicate (digits.getD q.2.val 0) (⟨0, hn⟩ : Fin N) := by
        rw [hσ q.2, hs]
        subst hjd
        exact List.take_left' (by simp)
      have hy : E.value (rationalBetaMul R q.1 -
          rationalizeZVector R.rank (wordPowerBasisVector R.rank weight
            ((σ q.2).take j))) =
          P.lam * E.value q.1 -
            (digits.getD q.2.val 0 : ℝ) * P.omega_dual (⟨0, hn⟩ : Fin N) := by
        rw [map_sub, E.beta, value_rationalize_wordPowerBasisVector_sum R P AT weight E, htake]
        simp [List.map_replicate, List.sum_replicate]
      have hlam : (digits.getD q.2.val 0 : ℝ) * P.omega_dual (⟨0, hn⟩ : Fin N) +
          P.omega_dual s = P.lam * P.omega_dual q.2 := by
        have := sigma_letters_omega_dual_sum (σ) P q.2
        rw [hσ q.2, hs] at this
        simpa [List.map_append, List.map_replicate, List.sum_replicate] using this
      -- ranks
      have hsne : s ≠ (⟨0, hn⟩ : Fin N) := by
        intro hs0
        apply hp2
        rw [hlet]; exact hs0
      have hex_q := exists_doubling σ R AT weight P E q hq
      have hex_p := exists_doubling σ R AT weight P E _ hp
      have hpne : (rationalBetaMul R q.1 - rationalizeZVector R.rank (wordPowerBasisVector R.rank
          weight ((σ q.2).take j)),
          (σ q.2).get ⟨j, hj⟩).2 ≠ (⟨0, hn⟩ : Fin N) := hp2
      rw [parryRank_ne_zero_label hn σ R AT weight P E _ hpne hex_p,
        parryRank_ne_zero_label hn σ R AT weight P E q hb hex_q]
      have hk0 : 0 < Nat.find hex_q := by
        have := parryRank_pos hn σ R AT weight P E q hq hb
        rwa [parryRank_ne_zero_label hn σ R AT weight P E q hb hex_q] at this
      have hspec := Nat.find_spec hex_q
      have hnew : windowBound σ P < P.lam ^ (Nat.find hex_q - 1) *
          (P.omega_dual ((rationalBetaMul R q.1 - rationalizeZVector R.rank
            (wordPowerBasisVector R.rank weight
              ((σ q.2).take j)),
            (σ q.2).get ⟨j, hj⟩).2) -
            E.value (rationalBetaMul R q.1 - rationalizeZVector R.rank
              (wordPowerBasisVector R.rank weight
                ((σ q.2).take j)))) := by
        show windowBound σ P < P.lam ^ (Nat.find hex_q - 1) *
          (P.omega_dual ((σ q.2).get ⟨j, hj⟩) -
            E.value (rationalBetaMul R q.1 - rationalizeZVector R.rank
              (wordPowerBasisVector R.rank weight
                ((σ q.2).take j))))
        rw [hlet, hy]
        have hpow : P.lam ^ Nat.find hex_q = P.lam ^ (Nat.find hex_q - 1) * P.lam := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow] at hspec
        have : P.omega_dual s - (P.lam * E.value q.1 -
            (digits.getD q.2.val 0 : ℝ) * P.omega_dual (⟨0, hn⟩ : Fin N)) =
            P.lam * (P.omega_dual q.2 - E.value q.1) := by linarith
        rw [this]
        linarith
      have hle := Nat.find_min' hex_p hnew
      omega

/-- **The Γ-descent law of the Parry substitution**: the anchored descent
certificate on the translation carrier, from a Perron datum, weight transport,
non-erasure and the full return lattice. -/
noncomputable def parryGammaDescent
    (hσ : ParryImages digits N wrap hn σ)
    (hne : NonErasing (σ))
    (hweight : ExactWeightTransportValid R (σ) weight)
    (htop : SubstitutionRecurrence.returnLattice (σ) = ⊤) :
    ExactGammaDescent R (σ) AT weight P E
      (parryGammaDual σ R AT weight P E) (parryGammaLowerFaces hn σ R AT weight P E) where
  rank := parryRank hn σ R AT weight P E
  dual_mono := by
    intro S S' hSS' q hq
    obtain ⟨hqG, p, hpS, hchild⟩ := hq
    exact ⟨hqG, p, hSS' hpS, hchild⟩
  lower_subset_target := fun q hq => hq.1
  dual_target_subset := fun q hq => hq.1
  rank_zero_address := by
    intro q hq hrank
    refine ⟨0, ?_⟩
    show q ∈ parryGammaLowerFaces hn σ R AT weight P E
    refine ⟨hq, ?_⟩
    by_contra hne0
    have := parryRank_pos hn σ R AT weight P E q hq hne0
    omega
  predecessor := fun q hq hpos =>
    parry_predecessor hn σ R AT weight P E hσ hne hweight htop q hq hpos

end Predecessor

end Foundations.Substitutions.ParryReturn
