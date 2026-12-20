import Implementation.Substitutions.SourceCoverFibreCarrier
import Implementation.Substitutions.SourcePairReturnCarrier
import Foundations.Substitutions.ComponentActions.CoverFibreLocalComparison

/-! Direct full-carrier specialization of geometric local comparison.
No Parry/norm/alphabet adapter or identity between different labels is used. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions.ComponentActions.CoverFibreTransport Filter Topology
open SourcePairReturn

theorem source_eventually_all_future_comparison (p : SourceData) (z : PT p)
    (regular : z∈sourceRegularCoverOrbit p) :
    ∀ᶠ w in 𝓝 z, w∈sourceRegularCoverOrbit p →
      ∀ n : ℕ, (sourceTiling p).cov ((sourceTiling p).Φ^[n] z)=
        (sourceTiling p).cov ((sourceTiling p).Φ^[n] w) :=
  eventually_all_future_comparison (sourceTiling p) z regular

theorem source_comparison_inflation_square (p : SourceData) {z w : PT p}
    (same : (sourceTiling p).cov z=(sourceTiling p).cov w)
    (rz : z∈sourceRegularCoverOrbit p) (rw : w∈sourceRegularCoverOrbit p)
    (n : ℕ) (r : Fibre (sourceTiling p) z) :
    contactComparison (sourceTiling p)
        (cov_eq_all_future (sourceTiling p) same rz rw n)
        (fibreMap (sourceTiling p) z n r)=
      fibreMap (sourceTiling p) w n (contactComparison (sourceTiling p) same r) :=
  comparison_inflation_square (sourceTiling p) same rz rw n r

/-- Full Archimedean--adic contraction yields an actual common regular
anchor, with exact independently defined comparisons at every later depth.
This does not assert that physical return transport equals comparison. -/
theorem source_contracting_shift_comparisons (p : SourceData) (t : PT p) :
    ∃ z : PT p, z∈sourceRegularCoverOrbit p ∧
      (∀ m, z+(sourceΦ p)^[m] t∈sourceRegularCoverOrbit p) ∧
      ∀ᶠ m in atTop, ∀ n : ℕ,
        (sourceTiling p).cov ((sourceTiling p).Φ^[n] z)=
          (sourceTiling p).cov ((sourceTiling p).Φ^[n] (z+(sourceΦ p)^[m] t)) := by
  apply contracting_shift_comparisons (sourceTiling p) (fun m => (sourceΦ p)^[m] t)
  apply tendsto_subtype_rng.mpr
  simpa only [sourceΦ_iterate_val,ZeroMemClass.coe_zero] using
    sourceMTInflate_iterates_tendsto_zero p t.val t.property

theorem sourcePhi_arithmetic_beta_pow (p : SourceData)
    (q : Foundations.FiniteAdelicCarrier.Executable.QCoordinateState p.rel.length) (m : ℕ) :
    (sourceΦ p)^[m] (sourceArithmeticEmbedding p q)=
      sourceArithmeticEmbedding p (Foundations.FiniteAdelicCarrier.Executable.rationalBetaPowMul p.ring m q) := by
  apply Subtype.ext
  rw [sourceΦ_iterate_val]
  exact (gamma_beta_pow p q m).symm

/-- The contracting shift is the stored GLOBAL return of an actual
same-source seed, not its local overlap displacement. -/
theorem source_actual_return_comparisons (p : SourceData) (seed : SeedWitness p) :
    ∃ z : PT p, z∈sourceRegularCoverOrbit p ∧
      (∀ m, z+sourceArithmeticEmbedding p
        (Foundations.FiniteAdelicCarrier.Executable.rationalBetaPowMul p.ring m seed.globalReturn)
          ∈sourceRegularCoverOrbit p) ∧
      ∀ᶠ m in atTop, ∀ n : ℕ,
        (sourceTiling p).cov ((sourceTiling p).Φ^[n] z)=
          (sourceTiling p).cov ((sourceTiling p).Φ^[n]
            (z+sourceArithmeticEmbedding p
              (Foundations.FiniteAdelicCarrier.Executable.rationalBetaPowMul p.ring m seed.globalReturn))) := by
  simpa only [sourcePhi_arithmetic_beta_pow] using
    source_contracting_shift_comparisons p (sourceArithmeticEmbedding p seed.globalReturn)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
