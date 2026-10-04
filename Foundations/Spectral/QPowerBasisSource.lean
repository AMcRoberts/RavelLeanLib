import Mathlib
import Foundations.AdelicPowerBasis

/-! Exact rational power-basis source presentations and their beta iterates. -/

namespace Foundations.Spectral

open Foundations.FiniteAdelicCarrier.Executable

structure QPowerBasisSourcePresentation
    {K : Type*} [Field K] [TopologicalSpace K]
    (R : ExactPowerBasisRing) where
  coordinate : QCoordinateState R.rank →+ K
  coordinate_dense : DenseRange coordinate
  beta : K
  beta_intertwines : ∀ q,
    coordinate (rationalBetaMul R q) = coordinate q * beta

theorem QPowerBasisSourcePresentation.coordinate_betaPow
    {K : Type*} [Field K] [TopologicalSpace K]
    (R : ExactPowerBasisRing)
    (P : QPowerBasisSourcePresentation (K := K) R)
    (n : ℕ) (q : QCoordinateState R.rank) :
    P.coordinate (rationalBetaPowMul R n q) =
      P.coordinate q * P.beta ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [rationalBetaPowMul_succ, P.beta_intertwines, ih, pow_succ]
      ring

end Foundations.Spectral
