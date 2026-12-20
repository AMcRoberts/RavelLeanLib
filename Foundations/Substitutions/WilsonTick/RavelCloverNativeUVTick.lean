import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMaximum

/-! # The unnormalized Wilson signal at every resolved microscopic tick -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {N p : ℕ}

def relative (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  scale g slope N p ^ 2 / ((N:ℝ)+2)^8

theorem relative_nn (g : GaugeGroup) (slope : ℝ) (N p : ℕ) : 0 ≤ relative g slope N p := by
  unfold relative
  positivity

theorem tick_profile (hg : g.IsSimple) (hs : 0 < slope) (J : ℕ) :
    ∃ l > (0:ℝ), ∃ u > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p, ∀ j ≤ J,
      l ≤ (Real.log ((N:ℝ)+2))^2 * raw g slope N p (2*j+3) ∧
      (Real.log ((N:ℝ)+2))^2 * raw g slope N p (2*j+3) ≤ u := by
  obtain ⟨K,kp,b,bp,bounds⟩ := CloverSplit.lattice_bounds hg hs
  let q := min 1 (b/K)
  have qp : 0 < q := lt_min one_pos (by positivity)
  let l := b*q^J
  have lp : 0 < l := by unfold l; positivity
  refine ⟨l/slope^2,by positivity,K/slope^2,by positivity,?_⟩
  filter_upwards [bounds,eventually_ge_atTop (J+4)] with N h large p
  have step (j : ℕ) (le : j ≤ J) :
      l ≤ CloverSplit.lattice g slope N p (j+1) := by
    refine le_trans ?_ ((h p).2 j (by omega)).1
    apply mul_le_mul_of_nonneg_left _ bp.le
    exact (pow_le_pow_of_le_one qp.le (min_le_left _ _) le).trans
      (pow_le_pow_left₀ qp.le (min_le_right _ _) _)
  have first : l ≤ CloverSplit.lattice g slope N p 0 := by
    have h₀ := step 0 (Nat.zero_le _)
    let W := ravelWilsonFamily g slope
    have : IsProbabilityMeasure W.haar := W.probability
    have : W.haar.IsHaarMeasure := W.invariantHaar
    have fit : N+2 ≤ (p+1)*(N+2) := Nat.le_mul_of_pos_left _ (by omega)
    have mono : raw g slope N p 5 ≤ raw g slope N p 3 :=
      CloverSplit.corr_antitone true W.haar (ravel_lattice_even (g := g) slope N p)
        (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p)
        (k := 1) (m := 2) le_rfl (by decide) (by omega)
    exact h₀.trans (mul_le_mul_of_nonneg_left mono (sq_nonneg (slope * Real.log ((N:ℝ)+2))))
  intro j le
  have lo : l ≤ CloverSplit.lattice g slope N p j := by
    cases j with
    | zero => exact first
    | succ j => exact step j (by omega)
  have hi := ((h p).1 j (by omega)).2
  have eq : CloverSplit.lattice g slope N p j =
      slope^2 * (Real.log ((N:ℝ)+2)^2 * raw g slope N p (2*j+3)) := by
    rw [CloverSplit.lattice,CloverSplit.actionRead,mul_pow,mul_assoc]
    rfl
  rw [div_le_iff₀' (by positivity),le_div_iff₀' (by positivity),← eq]
  exact ⟨lo,hi⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
