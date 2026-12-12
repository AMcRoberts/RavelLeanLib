import ChallengeSpec
import Foundations.Substitutions.WilsonTick.FieldContinuumForestReceipts
import Foundations.Substitutions.Model.NativeMass
import Foundations.Substitutions.YangMills.GaugeTagged
import Foundations.Substitutions.Dynamics.SadicDegreeOne

/-! Packet transfer gap and capped-receipt Wilson covariance bound for a 4-letter Pisot
substitution, combining `PisotMassGap`, `GaugeTagged`, and
`pisot_refined_wilson_covariance_le_terminal_capped_receipt_cost`.

This is **not** a Yang–Mills mass gap. The gap here is the spectral gap of the substitution
transfer packet. The covariance bound is in terms of `cappedTerminalReceiptBudget / cap`, which
`capped_terminal_receipt_budget_lower` shows is at least of order `M ^ 3`, so it does not
give decay. The OAI mass-gap target and its exact remaining obligation are in
`OAIMassGapEquivalence`. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Model.NativeMass
open Foundations.Substitutions.YangMills

noncomputable section

theorem pisot_4d_packet_gap_and_capped_covariance_bound
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec lambda ell)
    {a : Axis} {n : Side} {N : ℕ}
    (b : Row a n) (hn : 2 ≤ n.val) (direction : Flat a)
    (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2 - b e.2).val + 1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2 - b e.2).val + 1 < n.val)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X - f Y| ≤ Df) (gosc : ∀ X Y, |g X - g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    :
    letI := nodeFintype pisot det lengths
    letI := Classical.decEq (Node σ lambda ell)
    (∃ _ : Nonempty (packet pisot det lengths).NC,
      0 < massGap (packet pisot det lengths) ∧
      0 < (packet pisot det lengths).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < lambda - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot det lengths).NC → (packet pisot det lengths).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot det lengths).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot det lengths).ncKernel link () f s‖ ^ 2) ∧
    (∃ speed offset : ℝ, 0 < speed ∧ 0 ≤ offset ∧ ∀ u : Fin (N + 1), ∃ K, ∀ m ≥ K,
      ∀ M : ℕ, 0 < M → (M : ℝ) < ((u.val : ℝ) * speed - offset) * lambda ^ m →
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        let E := refinedWilsonSliceCoreSupport σ m t b nf Nf u D
        ∃ (K : HeldShellForest (pinnedContourLayers E M)) (N0 : 0 < Nf),
          (32 ≤ M → (E \ K.frameSupport).Nonempty →
            ∀ s : ℕ → Fin Nf, (M : ℝ) ^ 3 / 1024 ≤ ∑ p, K.terminalReceiptLoad E M s p) ∧
          ∀ {β : ℝ}, 1 ≤ β → ∀ cap : ℝ, 0 < cap →
            let floor := (M : ℝ) * Real.exp (-(cap / (M : ℝ)))
            |refinedWilsonCovariance β σ m t b nf Nf 0 u f g| ≤
              (Df * Dg) / 2 * (Real.exp (-floor) + (1 - Real.exp (-floor)) *
                (K.cappedTerminalReceiptBudget E M N0 β / cap))) := by
  let _ := nodeFintype pisot det lengths
  let _ := Classical.decEq (Node σ lambda ell)
  have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) :=
    PisotSpec.Resolution.rational_irreducible det pisot
  have size4 : (2 : ℕ) ≤ 4 := by decide
  obtain ⟨ne, hgap⟩ := massGap_pos pisot det lengths size4
  obtain ⟨ρ, hρ0, hρgap, _⟩ := transfer_gap pisot det lengths
  have hE := ground_energy_pos pisot det lengths
  refine ⟨⟨ne, hgap, hE, ρ, hρ0, hρgap⟩,
    ⟨_, hE, fun link contract f => native_tagged_gap _ (access pisot det lengths) link contract f⟩,
    ?_⟩
  exact pisot_refined_wilson_covariance_le_terminal_capped_receipt_cost
    σ pisot irr lengths b hn direction S D srcChart endChart
    f g fb gb Df0 Dg0 fosc gosc fLocal gLocal fInv gInv

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.pisot_4d_packet_gap_and_capped_covariance_bound
