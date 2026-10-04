import Mathlib
import Foundations.AdelicPowerBasis
import Foundations.PrimeIdealLattices

namespace Foundations
namespace Spectral

open Foundations.FiniteAdelicCarrier.Executable

structure QNativeLocalFieldRealization
    (F : DisplayedFiniteAdelicCompletionFamily)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] where
  point : ZVector → L
  affineHomeomorph : ZVector → L ≃ₜ L
  affine_pointOfVector : ∀ digit x,
    affineHomeomorph digit (point x) =
      point (zadd F.ring.rank digit (F.ring.betaMul x))

/-- A finite product of local-field realizations over the same family is a local-field
realization of the product space: the point and the digit-affine homeomorphisms act
coordinatewise. -/
def QNativeLocalFieldRealization.pi
    {F : DisplayedFiniteAdelicCompletionFamily} {ι : Type*} [Fintype ι]
    {L : ι → Type*} [∀ i, PseudoMetricSpace (L i)] [∀ i, T2Space (L i)]
    [∀ i, ProperSpace (L i)]
    (K : ∀ i, QNativeLocalFieldRealization F (L i)) :
    QNativeLocalFieldRealization F (∀ i, L i) where
  point x := fun i => (K i).point x
  affineHomeomorph digit := Homeomorph.piCongrRight (fun i => (K i).affineHomeomorph digit)
  affine_pointOfVector digit x := by
    funext i
    exact (K i).affine_pointOfVector digit x

end Spectral
end Foundations
