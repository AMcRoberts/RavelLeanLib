import Implementation.Substitutions.ParryTileRadius
import Foundations.Substitutions.Geometry.NeighborGraph

/-!
# Empty contacts and the coordinate box of the Parry neighbor graph

* a contact `R_b ∩ (γ d + R_b')` is empty when the stable energy of `γ d` exceeds `(2ρ)²`, where
  `ρ` bounds the energy radius of the subtiles;
* a difference `d` whose contact is nonempty and whose evaluation is bounded lies in an explicit
  coordinate box.
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonempty contact forces every stable coordinate of `γ d` to be at most `2ρ`. -/
theorem parry_contact_coord_le (p : ParrySourceParam) {ρ : ℝ}
    (hρ : ∀ b (x : PT p), x ∈ ptile p b → ‖x.val.1‖ ≤ ρ)
    (d : PQ p) (b b' : Fin p.scan.N) (hne : (parryTiling p).contact d b b' ≠ ∅) (k : Fin p.1.length) :
    |(pγ p d).val.1 k| ≤ 2 * ρ := by
  obtain ⟨x, h1, h2⟩ := Set.nonempty_iff_ne_empty.2 hne
  have h1' : x ∈ ptile p b := h1
  have h2' : x - pγ p d ∈ ptile p b' := h2
  have hsub : (pγ p d).val.1 k = x.val.1 k - (x - pγ p d).val.1 k := by
    show _ = x.val.1 k - (x.val.1 k - (pγ p d).val.1 k)
    ring
  have e1 : |x.val.1 k| ≤ ρ := by simpa using (norm_le_pi_norm x.val.1 k).trans (hρ b x h1')
  have e2 : |(x - pγ p d).val.1 k| ≤ ρ := by
    simpa using (norm_le_pi_norm (x - pγ p d).val.1 k).trans (hρ b' _ h2')
  rw [hsub]
  calc |x.val.1 k - (x - pγ p d).val.1 k| ≤ |x.val.1 k| + |(x - pγ p d).val.1 k| := abs_sub _ _
    _ ≤ 2 * ρ := by linarith

theorem parry_coord_box (p : ParrySourceParam)
    {Kq Eb Rb Plow : ℝ}
    (hRb : ∀ i, |principalRight p.domain i| ≤ Rb)
    (hPlow : 0 < Plow) (hP : Plow ≤ realEvaluation p.domain.β (principalRight p.domain))
    (d : PQ p) (hproj : ∀ k, |(pγ p d).val.1 k| ≤ Kq)
    (hL : |realEvaluation p.domain.β (fun i => (d.val i : ℝ))| ≤ Eb) (i : Fin p.1.length) :
    |(d.val i : ℝ)| ≤ Kq + Eb * Rb / Plow := by
  have hx : (d.val i : ℝ) = (pγ p d).val.1 i +
      (realEvaluation p.domain.β (fun k => (d.val k : ℝ)) /
        realEvaluation p.domain.β (principalRight p.domain)) * principalRight p.domain i := by
    rw [pγ_fst]
    simp [powerBasisStableProjection]
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add (hproj i) ?_)
  rw [abs_mul, abs_div]
  have hPpos : 0 < realEvaluation p.domain.β (principalRight p.domain) := hPlow.trans_le hP
  rw [abs_of_pos hPpos]
  have hr := hRb i
  calc |realEvaluation p.domain.β (fun k => (d.val k : ℝ))| /
        realEvaluation p.domain.β (principalRight p.domain) * |principalRight p.domain i|
      ≤ Eb / Plow * Rb := by
        have hEb0 : 0 ≤ Eb := (abs_nonneg _).trans hL
        have h1 : |realEvaluation p.domain.β (fun k => (d.val k : ℝ))| /
            realEvaluation p.domain.β (principalRight p.domain) ≤ Eb / Plow :=
          div_le_div₀ hEb0 hL hPlow hP
        exact mul_le_mul h1 hr (abs_nonneg _) (div_nonneg hEb0 hPlow.le)
      _ = Eb * Rb / Plow := by ring

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
