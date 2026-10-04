import Mathlib
import Foundations.Spectral.PerronData
import Foundations.Substitutions.Dynamics.FiniteStrand

namespace Foundations
namespace Spectral

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! -------------------------------------------------------------------------
The Perron coordinate: the actual scaling statement behind (2.2)
------------------------------------------------------------------------- -/

/-- Cast an integer lattice point into `ℝ^A`. -/
def latticeToReal (x : StrandLattice A) : A → ℝ :=
  fun a => (x a : ℝ)

/-- Real incidence action. -/
def incidenceApplyReal (σ : Substitution A) (x : A → ℝ) : A → ℝ :=
  fun i => ∑ j, (incidenceMatrix σ i j : ℝ) * x j

/-- Unstable scalar coordinate `⟪x, ω*⟫`. -/
def _root_.Foundations.Spectral.PerronData.unstableCoordinate {σ : Substitution A}
    (P : PerronData σ) (x : A → ℝ) : ℝ :=
  ∑ a, x a * P.omega_dual a

/-- The left Perron eigenequation is exactly the statement that the unstable
coordinate scales by `λ` under the incidence action. -/
theorem _root_.Foundations.Spectral.PerronData.unstableCoordinate_incidence
    {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.unstableCoordinate (incidenceApplyReal σ x) =
      P.lam * P.unstableCoordinate x := by
  simp only [PerronData.unstableCoordinate, incidenceApplyReal]
  calc
    ∑ i, (∑ j, (incidenceMatrix σ i j : ℝ) * x j) * P.omega_dual i
        = ∑ i, ∑ j, (incidenceMatrix σ i j : ℝ) * x j * P.omega_dual i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, (incidenceMatrix σ i j : ℝ) * x j * P.omega_dual i :=
          Finset.sum_comm
    _ = ∑ j, x j * (∑ i, (incidenceMatrix σ i j : ℝ) * P.omega_dual i) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∑ j, x j * (P.lam * P.omega_dual j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [P.eigen_omega_dual j]
    _ = P.lam * ∑ j, x j * P.omega_dual j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- `pru` in terms of the named unstable coordinate: a bridge lemma so later
proofs can invoke `unstableCoordinate_incidence` by `rw` rather than
re-deriving the same sum manipulation. -/
theorem _root_.Foundations.Spectral.PerronData.pru_eq_unstableCoordinate_mul
    {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) (a : A) :
    P.pru x a = P.unstableCoordinate x * P.omega a := by
  simp [PerronData.pru, PerronData.unstableCoordinate]

/-- `pru` itself scales by `λ` under the incidence action. -/
theorem _root_.Foundations.Spectral.PerronData.pru_incidence
    {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.pru (incidenceApplyReal σ x) =
      fun a => P.lam * P.pru x a := by
  funext a
  rw [P.pru_eq_unstableCoordinate_mul, P.unstableCoordinate_incidence,
    P.pru_eq_unstableCoordinate_mul]
  ring

/-- The stable projection intertwines the incidence action. -/
theorem _root_.Foundations.Spectral.PerronData.prs_incidence
    {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.prs (incidenceApplyReal σ x) =
      incidenceApplyReal σ (P.prs x) := by
  funext a
  have hL : P.prs (incidenceApplyReal σ x) a
      = incidenceApplyReal σ x a - P.lam * P.unstableCoordinate x * P.omega a := by
    show incidenceApplyReal σ x a - P.pru (incidenceApplyReal σ x) a
      = incidenceApplyReal σ x a - P.lam * P.unstableCoordinate x * P.omega a
    rw [P.pru_eq_unstableCoordinate_mul, P.unstableCoordinate_incidence]
  have hR : incidenceApplyReal σ (P.prs x) a
      = incidenceApplyReal σ x a - P.unstableCoordinate x * (P.lam * P.omega a) := by
    have expand : ∀ j, (incidenceMatrix σ a j : ℝ) * (P.prs x j)
        = (incidenceMatrix σ a j : ℝ) * x j
          - P.unstableCoordinate x * ((incidenceMatrix σ a j : ℝ) * P.omega j) := by
      intro j
      show (incidenceMatrix σ a j : ℝ) * (x j - P.pru x j) = _
      rw [P.pru_eq_unstableCoordinate_mul]
      ring
    have step :
        ∑ j, (incidenceMatrix σ a j : ℝ) * (P.prs x j)
          = (∑ j, (incidenceMatrix σ a j : ℝ) * x j)
            - P.unstableCoordinate x * ∑ j, (incidenceMatrix σ a j : ℝ) * P.omega j := by
      calc ∑ j, (incidenceMatrix σ a j : ℝ) * (P.prs x j)
          = ∑ j, ((incidenceMatrix σ a j : ℝ) * x j
              - P.unstableCoordinate x * ((incidenceMatrix σ a j : ℝ) * P.omega j)) :=
            Finset.sum_congr rfl (fun j _ => expand j)
        _ = (∑ j, (incidenceMatrix σ a j : ℝ) * x j)
              - P.unstableCoordinate x * ∑ j, (incidenceMatrix σ a j : ℝ) * P.omega j := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
    show (∑ j, (incidenceMatrix σ a j : ℝ) * (P.prs x j))
        = incidenceApplyReal σ x a - P.unstableCoordinate x * (P.lam * P.omega a)
    rw [step, P.eigen_omega a]
    simp only [incidenceApplyReal]
  rw [hL, hR]
  ring

/-- Integer incidence action commutes with casting to real coordinates. -/
theorem latticeToReal_incidence (σ : Substitution A) (x : StrandLattice A) :
    latticeToReal ((incidenceMatrixInt σ).mulVec x) =
      incidenceApplyReal σ (latticeToReal x) := by
  funext a
  simp [latticeToReal, incidenceMatrixInt, incidenceApplyReal,
    Matrix.mulVec, dotProduct]

/-- Barge–Kwapisz (2.2) at every vertex of a finite strand: Φ multiplies
the unstable coordinate by λ. -/
theorem unstableCoordinate_substituteStrand_vertex
    {σ : Substitution A} (P : PerronData σ)
    (γ : FiniteStrand A) (k : ℕ) (hk : k ≤ γ.word.length) :
    P.unstableCoordinate
        (latticeToReal
          ((substituteStrand σ γ).vertex (substitutedCut σ γ.word k))) =
      P.lam * P.unstableCoordinate (latticeToReal (γ.vertex k)) := by
  rw [substituteStrand_vertex_at_cut σ γ k hk, latticeToReal_incidence,
    P.unstableCoordinate_incidence]

theorem perronData_pru_add {σ : Substitution A}
    (P : PerronData σ) (x y : A → ℝ) :
    P.pru (x + y) = P.pru x + P.pru y := by
  funext a
  simp only [PerronData.pru, Pi.add_apply]
  calc
    (∑ b, (x b + y b) * P.omega_dual b) * P.omega a =
        (∑ b, (x b * P.omega_dual b + y b * P.omega_dual b)) * P.omega a := by
      congr 1
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ((∑ b, x b * P.omega_dual b) +
        ∑ b, y b * P.omega_dual b) * P.omega a := by
      rw [Finset.sum_add_distrib]
    _ = (∑ b, x b * P.omega_dual b) * P.omega a +
        (∑ b, y b * P.omega_dual b) * P.omega a := by ring

theorem perronData_prs_add {σ : Substitution A}
    (P : PerronData σ) (x y : A → ℝ) :
    P.prs (x + y) = P.prs x + P.prs y := by
  funext a
  simp only [PerronData.prs, Pi.add_apply]
  rw [perronData_pru_add, Pi.add_apply]
  ring

def stablePrefixVector {σ : Substitution A}
    (P : PerronData σ) (w : List A) : A → ℝ :=
  P.prs (latticeToReal (wordVector w))

theorem stablePrefixVector_append {σ : Substitution A}
    (P : PerronData σ) (u v : List A) :
    stablePrefixVector P (u ++ v) =
      stablePrefixVector P u + stablePrefixVector P v := by
  unfold stablePrefixVector
  rw [wordVector_append]
  have hcast :
      latticeToReal (wordVector u + wordVector v) =
        latticeToReal (wordVector u) + latticeToReal (wordVector v) := by
    funext a
    simp [latticeToReal]
  rw [hcast, perronData_prs_add P]

theorem stablePrefixVector_substituteWord {σ : Substitution A}
    (P : PerronData σ) (w : List A) :
    stablePrefixVector P (substituteWord σ w) =
      incidenceApplyReal σ (stablePrefixVector P w) := by
  unfold stablePrefixVector
  rw [wordVector_substituteWord, latticeToReal_incidence, P.prs_incidence]


end Spectral
end Foundations
