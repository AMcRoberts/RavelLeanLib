import Implementation.Substitutions.ParryCoverage
import Implementation.Substitutions.ParryFiniteness
import Implementation.Substitutions.ParryPositiveRepresentation

/-!
# Local finiteness of the Γ-translated pieces (unconditional)

`ParryGammaLocalFiniteness`: every point of the arithmetic carrier has a neighbourhood
meeting only finitely many Γ-translated subtiles.  Subtiles are compact, so a piece meeting
the unit ball around `z` has its translation `γ(q)` in a bounded set of the relative
target.  Boundedness of `γ(q)` gives bounded β-primary images at the selected primes and a
bounded stable projection; the Perron value of a Γ state lies in `[0, ω*_b)`; the stable
projection and the Perron value together bound the real coordinates.  The bounded slab of the
localized return carrier is finite (`betaLocalizedReturnCarrier_slab_finite`).
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov Foundations.RauzyTiling
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization

/-- Real coordinates are controlled by the stable projection and the real evaluation. -/
theorem coordinate_bound_of_stable_and_eval {rel : List ℤ} (D : GreedyMethodDomain rel)
    (x : Fin rel.length → ℝ) (K E : ℝ) (hK : ‖powerBasisStableProjection D x‖ ≤ K)
    (hE : |realEvaluation D.β x| ≤ E) (i : Fin rel.length) :
    |x i| ≤ K + E * |realEvaluation D.β (principalRight D)|⁻¹ * ‖principalRight D‖ := by
  have hx : x i = powerBasisStableProjection D x i +
      (realEvaluation D.β x / realEvaluation D.β (principalRight D)) * principalRight D i := by
    change x i = (x - (realEvaluation D.β x / realEvaluation D.β (principalRight D)) •
      principalRight D) i + _
    simp
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := (norm_le_pi_norm (powerBasisStableProjection D x) i).trans hK
    simpa using this
  · rw [abs_mul, div_eq_mul_inv, abs_mul, abs_inv]
    have h1 : |principalRight D i| ≤ ‖principalRight D‖ := by
      simpa using norm_le_pi_norm (principalRight D) i
    have h2 : |realEvaluation D.β x| * |realEvaluation D.β (principalRight D)|⁻¹ ≤
        E * |realEvaluation D.β (principalRight D)|⁻¹ :=
      mul_le_mul_of_nonneg_right hE (by positivity)
    exact mul_le_mul h2 h1 (abs_nonneg _) (by
      exact le_trans (mul_nonneg (abs_nonneg _) (by positivity)) h2)

/-- The expanding value is a scalar multiple of the real evaluation at `β`. -/
theorem parry_value_eq (p : ParrySourceParam) :
    ∃ c : ℝ, ∀ q : QCoordinateState p.1.length,
      (p.expanding () ()).value q = c * realEvaluation p.domain.β (fun i => (q i : ℝ)) :=
  ⟨_, fun q => rfl⟩

theorem parryGamma_slab_finite (p : ParrySourceParam) (K : ℝ) :
    Set.Finite {q : QCoordinateState p.1.length | (∃ b, (q, b) ∈ parryGamma p) ∧
      ‖(parryGammaTranslation p q).1‖ ≤ K ∧
      ∀ i, ‖(parryGammaTranslation p q).2 i‖ ≤ K} := by
  obtain ⟨c, hc⟩ := parry_value_eq p
  obtain ⟨M, hM⟩ := Finite.bddAbove_range ((p.perronData () ()).omega_dual)
  have hM' : ∀ b, (p.perronData () ()).omega_dual b ≤ M := fun b => hM ⟨b, rfl⟩
  by_cases hne : ∃ q b, (q, b) ∈ parryGamma p
  swap
  · refine Set.Finite.subset (Set.finite_empty) ?_
    rintro q ⟨⟨b, hb⟩, -⟩
    exact absurd ⟨q, b, hb⟩ hne
  obtain ⟨q0, b0, h0⟩ := hne
  have hc0 : c ≠ 0 := by
    intro h
    have hv : ∀ q : QCoordinateState p.1.length, (p.expanding () ()).value q = 0 := by
      intro q; rw [hc q, h, zero_mul]
    have hl0 : (p.perronData () ()).omega_dual b0 = 0 := by
      rw [← (p.expanding () ()).letter b0]
      exact hv _
    have h3 := h0.2.2
    rw [hv q0, hl0] at h3
    exact lt_irrefl _ h3
  have hfin := betaLocalizedReturnCarrier_slab_finite
    (parrySchema.basis () () p) p.pos (parry_ring_rel0_ne p)
    (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight K
    (K + (M / |c|) * |realEvaluation p.domain.β (principalRight p.domain)|⁻¹ *
      ‖principalRight p.domain‖)
  refine hfin.subset ?_
  rintro q ⟨⟨b, hqb⟩, h1, h2⟩
  refine ⟨hqb.1, fun i => ?_, h2⟩
  have hv := hc q
  have hlt := hqb.2.2
  have hge := hqb.2.1
  have hvM : |(p.expanding () ()).value q| ≤ M := by
    rw [abs_of_nonneg hge]
    exact (hlt.trans_le (hM' b)).le
  rw [hv, abs_mul] at hvM
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have hE : |realEvaluation p.domain.β (fun i => (q i : ℝ))| ≤ M / |c| := by
    rw [le_div_iff₀ hcpos, mul_comm]
    exact hvM
  exact coordinate_bound_of_stable_and_eval p.domain (fun i => (q i : ℝ)) K (M / |c|) h1 hE i

theorem parryMTPieces_bounded (p : ParrySourceParam) :
    ∃ Rt : ℝ, ∀ b, ∀ x ∈ parryMTPieces p b, ‖x‖ ≤ Rt := by
  have hb : Bornology.IsBounded (⋃ b, parryMTPieces p b) :=
    Bornology.isBounded_iUnion.2 fun b =>
      ((parryConclusionWitness p).certificate.mtSubtile_compact b).isBounded
  obtain ⟨Rt, hRt⟩ := hb.exists_norm_le
  exact ⟨Rt, fun b x hx => hRt x (Set.mem_iUnion.2 ⟨b, hx⟩)⟩

/-- **Local finiteness of the Γ-translated pieces on the arithmetic carrier.** -/
theorem parryGammaLocalFiniteness : ParryGammaLocalFiniteness := by
  intro p z
  obtain ⟨Rt, hRt⟩ := parryMTPieces_bounded p
  have hfin := parryGamma_slab_finite p (‖z.val.val‖ + 1 + Rt)
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
  refine ((hfin.prod (Set.finite_univ (α := Fin p.scan.N))).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro qb ⟨w, hw, hwz⟩
  obtain ⟨x, hx, hxe⟩ := hw
  have hd : ‖w.val.val - z.val.val‖ < 1 := by
    rw [← dist_eq_norm]
    simpa [Subtype.dist_eq] using hwz
  have hwn : ‖w.val.val‖ ≤ ‖z.val.val‖ + 1 := by
    have := norm_le_insert' w.val.val z.val.val
    linarith
  have hγ : ‖parryGammaTranslation p qb.val.1‖ ≤ ‖z.val.val‖ + 1 + Rt := by
    have h1 : parryGammaTranslation p qb.val.1 = w.val.val - x := by
      rw [hxe]; abel
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add hwn (hRt _ _ hx))
  refine ⟨⟨⟨qb.val.2, qb.property⟩, (norm_fst_le _).trans hγ, fun i => ?_⟩, Set.mem_univ _⟩
  exact (norm_le_pi_norm _ i).trans ((norm_snd_le _).trans hγ)

/-- **Unconditional Γ-coverage of the arithmetic carrier** (no Property (F)): every point of
the closure `H` of the arithmetic images lies in a Γ-translated subtile. -/
theorem parryArithmeticGammaCoverage : ParryArithmeticGammaCoverage :=
  parryArithmeticGammaCoverage_of_localFiniteness parryGammaLocalFiniteness

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
