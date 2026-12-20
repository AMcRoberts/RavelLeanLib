import Implementation.Substitutions.SourceCoverFibreCarrier
import Foundations.Substitutions.ComponentActions.CoverFibreProbability

/-! Canonical conserved finite information in the actual full arithmetic
source covering. No Poisson-boundary contraction or original-module descent
is presumed from stationarity. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions.ComponentActions.CoverFibreTransport

theorem multiple_source_has_noncontracting_uniform_fibres (p : SourceData)
    (multiple : 1<pmult p) :
    ∃ z : PT p, z∈sourceRegularCoverOrbit p ∧
      uniformFibreMass (sourceTiling p) z=1 ∧
      uniformFibreCollision (sourceTiling p) z<1 ∧
      (∀ n, ∀ t : Fibre (sourceTiling p) ((sourceTiling p).Φ^[n] z),
        uniformFibrePushforward (sourceTiling p) z n t=
          uniformFibreWeight (sourceTiling p) ((sourceTiling p).Φ^[n] z) t) ∧
      ¬Filter.Tendsto
        (fun n : ℕ => uniformFibreCollision (sourceTiling p) ((sourceTiling p).Φ^[n] z))
        Filter.atTop (nhds 1) := by
  obtain ⟨z,regular⟩ := (sourceRegularCoverOrbit_dense p).nonempty
  have degree : 1<(sourceTiling p).degree z := by
    rw [← pmult_eq p z (by simpa using regular.2 0)]
    exact multiple
  refine ⟨z,regular,uniformFibreMass_eq_one _ z (by omega),
    uniformFibreCollision_lt_one _ z degree,?_,
    regular_uniform_collision_not_tendsto_one _ z regular degree⟩
  intro n t
  exact uniformFibrePushforward_eq _ z n regular.1
    (by simpa using regular.2 0) (regular.2 n) t

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
