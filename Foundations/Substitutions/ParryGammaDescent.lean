import Foundations.Substitutions.Geometry.GammaCarrierClosure
import Foundations.Substitutions.Geometry.GammaLastChildDescent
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

This is now an instance of the substitution-independent last-child descent
(`Geometry/GammaLastChildDescent.lean`) with anchor letter `0`: the only
Parry-specific fact is that every non-final letter of a Parry image is `0`
(`parry_covers`).
-/

namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.ParryEndpoint Foundations.Spectral Foundations.Substitutions.Geometry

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
noncomputable abbrev windowBound : ℝ := GammaLastChild.windowBound σ P

theorem omega_le_windowBound (a : Fin N) : P.omega_dual a ≤ windowBound σ P :=
  GammaLastChild.omega_le_windowBound σ P a

/-- The gap doubling count, anchored at label `0`. -/
noncomputable abbrev parryRank (q : QCoordinateState R.rank × Fin N) : ℕ :=
  GammaLastChild.gapRank σ R AT weight P E (· = (⟨0, hn⟩ : Fin N)) q

end Descent

section Law

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ} (hn : 0 < N) (σ : Substitution (Fin N))
variable (R : ExactPowerBasisRing) (AT : AlphabetTable (Fin N)) (weight : Fin N → ZVector)
variable (P : PerronData (σ))
variable (E : QNativeExpandingRealization R P AT weight)

theorem parryRank_zero_label (q : QCoordinateState R.rank × Fin N)
    (h : q.2 = (⟨0, hn⟩ : Fin N)) : parryRank hn σ R AT weight P E q = 0 :=
  GammaLastChild.gapRank_anchor σ R AT weight P E _ q h

theorem exists_doubling (q : QCoordinateState R.rank × Fin N)
    (hq : q ∈ exactGammaStates R (σ) AT weight P E) :
    ∃ k : ℕ, windowBound σ P < P.lam ^ k * (P.omega_dual q.2 - E.value q.1) :=
  GammaLastChild.exists_doubling σ R AT weight P E q hq

theorem parryRank_pos (q : QCoordinateState R.rank × Fin N)
    (hq : q ∈ exactGammaStates R (σ) AT weight P E)
    (h : q.2 ≠ (⟨0, hn⟩ : Fin N)) : 0 < parryRank hn σ R AT weight P E q :=
  GammaLastChild.gapRank_pos σ R AT weight P E _ q hq h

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

/-- The only Parry-specific fact: every non-final letter of a Parry image is `0`. -/
theorem parry_covers (hσ : ParryImages digits N wrap hn σ) :
    GammaLastChild.CoversNonFinal σ (· = (⟨0, hn⟩ : Fin N)) := by
  intro b j hj
  obtain hz | ⟨s, hs, hjd, hlet⟩ := letter_in_cases
    (σ b) (digits.getD b.val 0) (⟨0, hn⟩ : Fin N) (parrySuccessor N wrap b) (hσ b) j (by omega)
  · exact hz
  · exfalso
    have hl : (σ b).length = digits.getD b.val 0 + 1 := by rw [hσ b, hs]; simp
    omega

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
      q ∈ parryGammaDual σ R AT weight P E ({p} : Set (QCoordinateState R.rank × Fin N)) :=
  GammaLastChild.predecessor σ R AT weight P E _ (parry_covers hn σ hσ) hne hweight
    (GammaLastChild.prefixReturns_of_top σ AT htop) q hq hpos

/-- **The Γ-descent law of the Parry substitution**: the anchored descent
certificate on the translation carrier, from a Perron datum, weight transport,
non-erasure and the full return lattice. -/
noncomputable def parryGammaDescent
    (hσ : ParryImages digits N wrap hn σ)
    (hne : NonErasing (σ))
    (hweight : ExactWeightTransportValid R (σ) weight)
    (htop : SubstitutionRecurrence.returnLattice (σ) = ⊤) :
    ExactGammaDescent R (σ) AT weight P E
      (parryGammaDual σ R AT weight P E) (parryGammaLowerFaces hn σ R AT weight P E) :=
  GammaLastChild.gammaDescent σ R AT weight P E _ (parry_covers hn σ hσ) hne hweight
    (GammaLastChild.prefixReturns_of_top σ AT htop)

end Predecessor

end Foundations.Substitutions.ParryReturn


namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Spectral Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable

/-- For a singleton alphabet the lower-face anchor is the ENTIRE Gamma set.
It places no arithmetic zero or finite-expansion condition on the coordinate. -/
theorem sourceGammaLowerFaces_one (σ : Substitution (Fin 1))
    (R : ExactPowerBasisRing) (AT : AlphabetTable (Fin 1)) (weight : Fin 1 → ZVector)
    (P : PerronData σ) (E : QNativeExpandingRealization R P AT weight) :
    parryGammaLowerFaces (by decide : 0 < 1) σ R AT weight P E =
      exactGammaStates R σ AT weight P E := by
  ext q
  simp only [parryGammaLowerFaces,Set.mem_setOf_eq]
  exact and_iff_left (Subsingleton.elim _ _)

end Foundations.Substitutions.ParryReturn
