import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicShearValue

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


namespace Individual
local notation "P" => LocalHecke.Prime
open Rat.HeightOneSpectrum Scalar.Betti.Central
local notation "Params" => Fin n → Fin n → 𝔸[ℚ]
local notation "Y" => Fin n → Fin n → AdeleClass ℚ

omit [NeZero n] in
theorem shear_continuous (k : ℕ) : Continuous (fun x : Params => unipotent k x) := by
  rw [Units.continuous_iff]
  have entry (i j : Fin n) : Continuous (fun x : Params =>
      if i.val < k ∧ k ≤ j.val then x i j else 0) := by
    by_cases h : i.val < k ∧ k ≤ j.val
    · simp only [if_pos h]
      exact (continuous_apply j).comp (continuous_apply i)
    simp only [if_neg h]
    exact continuous_const
  constructor
  · apply continuous_matrix
    intro i j
    exact continuous_const.add (entry i j)
  apply continuous_matrix
  intro i j
  exact continuous_const.sub (entry i j)

end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
