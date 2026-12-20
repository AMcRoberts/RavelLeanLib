import Foundations.Substitutions.WilsonTick.RavelWilsonLocalReserve

/-! # The Pisot blocked estimate uses only the retained positions -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M n k : ℕ} {s β : ℝ}


namespace FramedPlacements
open Foundations.Spectral.UnifiedCarrierGap
variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
variable {P : FramedPlacements g L m M} (G : Groups P n k) (v : g.image)
  {F : Configuration g (dyadicLen L M) → ℝ}
  (cf : Continuous F)
  (clean : ∀ j i, P.avoids (G.slot j i) F)

include clean in
theorem Groups.free_earlier (β : ℝ) (j : ℕ) (l : Fin k) (hl : j ≤ l.val) (r : Fin n) :
    P.avoids (G.slot l r) (G.probe v F β j) := by
  induction j with
  | zero => exact clean l r
  | succ j ih =>
    have hj : j < k := by omega
    have prev := ih (by omega)
    have lt : (⟨j,hj⟩ : Fin k) < l := hl
    rw [Groups.probe,dif_pos hj]
    intro u U
    have e (i) : P.score β v (G.slot ⟨j,hj⟩ i) (editLink (axisLink (P.x (G.slot l r))) u U) =
        P.score β v (G.slot ⟨j,hj⟩ i) U := by
      have z := G.ordered _ _ lt i r
      exact P.score_later v (fun eq => z.ne (congrArg (fun a => (P.x a 0).val) eq)) z.le u U
    simp only [e,prev u U]

include cf clean in
theorem Groups.free_system (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (hn : 0 < n)
    (hq : scoreFactor β v n ≤ 1) :
    BlockedScaleSystem (fun j => ∫ U, (G.probe v F β j U)^2
      ∂wilsonLaw g (dyadicLen L M) β haar) 1 1 (scoreFactor β v n) := by
  let μ := wilsonLaw g (dyadicLen L M) β haar
  have q0 : 0 ≤ scoreFactor β v n := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) ((gaugeCore g).price_range _).1))) (by positivity)
  refine BlockedScaleSystem.of_one_step (fun j => integral_nonneg fun _ => sq_nonneg _) q0 hq ?_
  intro j
  rw [Groups.probe]
  split
  · rename_i hj
    let idx := G.slot ⟨j,hj⟩
    have h := P.weighted_collective haar idx (G.inj _) hl hb v (G.cont v cf β j)
      (G.free_earlier v clean β j ⟨j,hj⟩ le_rfl)
    simp_rw [div_pow,integral_div]
    refine (div_le_div_of_nonneg_right h (sq_nonneg (n:ℝ))).trans_eq ?_
    unfold scoreFactor
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
  · simp only [zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
    exact mul_nonneg q0 (integral_nonneg fun _ => sq_nonneg _)

include cf clean in
theorem Groups.free_read (β : ℝ) (hn : 0 < n)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) (j : ℕ) (fit : j ≤ k) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (∫ U, G.probe v F β j U * H (D U) ∂μ) =
      ∫ U, F U * linkDifference v H j (D U) ∂μ := by
  intro μ D
  induction j generalizing H with
  | zero => rfl
  | succ j ih =>
    have hj : j < k := fit
    have c : Continuous (linkDiff v H) :=
      (ch.comp (editLink_continuous _ _)).sub ch
    have e : ∀ r : ℕ, linkDifference v (linkDiff v H) r = linkDifference v H (r+1) := by
      intro r
      induction r with
      | zero => rfl
      | succ j eq =>
        rw [linkDifference,eq]
        rfl
    rw [← e j,← ih c hj.le,Groups.probe,dif_pos hj]
    simp only [div_mul_eq_mul_div,integral_div]
    have h := P.group_response haar (G.slot ⟨j,hj⟩) β v (G.cont v cf β j)
      (G.free_earlier v clean β j ⟨j,hj⟩ le_rfl) ch
    exact (congrArg (· / (n:ℝ)) h).trans (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'))


variable (P) (S : Finset ℕ)
  (outside : ∀ i, (P.x i 0).val ∉ S → P.avoids i F)
include cf outside in
theorem free_block_bound (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (hn : 0 < n)
    (hq : scoreFactor β v n ≤ 1) (fit : k*n+1+S.card ≤ 2^(M-m))
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (∫ U, F U * linkDifference v H k (D U) ∂μ)^2 ≤
      (scoreFactor β v n)^k * (∫ U, F U^2 ∂μ) * ∫ U, H (D U)^2 ∂μ := by
  obtain ⟨B,free⟩ := P.free_groups S fit
  have ok (j i) := outside (B.slot j i) (free j i)
  intro μ D
  have sys := B.free_system haar v cf ok hl hb hn hq
  have block := sys.block_bound k
  simp only [mul_one,one_pow,Groups.probe] at block
  rw [← B.free_read haar v cf ok β hn ch k le_rfl]
  exact (real_pair_cs μ (B.cont v cf _ k) (ch.comp (dyadicDown_continuous _ _ _))).trans
    (mul_le_mul_of_nonneg_right block (integral_nonneg fun _ => sq_nonneg _))

end FramedPlacements

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.free_block_bound
