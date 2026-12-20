import Foundations.Substitutions.WilsonTick.RavelCloverNativeTwoPoint

/-! # Sharp Wilson comparison over the full opposite half-lattice -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {ι : Type} [Fintype ι]
open CloverSplit (nested nested_volume nested_mesh)

abbrev halfField (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  PosLink (l := ravelLattice g slope N p) ((p+1)*(N+2)) → g.image

def law (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  let W := ravelWilsonFamily g slope
  wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar

def pairing (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (X Y : halfField g slope N p → ℝ) :=
  reflForm (law g slope N p) X Y

def probe (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (u : ι → ℕ) (v : ι → ℝ)
    (X : halfField g slope N p) :=
  ∑ i, (v i * scale g slope N p) * cloverObs (law g slope N p) (u i) X

theorem probe_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (u : ι → ℕ) (v : ι → ℝ) :
    Continuous (probe g slope N p u v) :=
  continuous_finsetSum _ fun _ _ => (cloverObs_cont _ _).const_mul _

theorem probe_square (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (u : ι → ℕ) (v : ι → ℝ)
    (lo : ∀ i, 1 ≤ u i) (hi : ∀ i, u i + 2 ≤ (p+1)*(N+2)) :
    pairing g slope N p (probe g slope N p u v) (probe g slope N p u v) =
      reflectedSum (read g slope N p) u v := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let μ := wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar
  let X := fun i => cloverObs (h := (p+1)*(N+2)) μ (u i)
  have e (i j : ι) : reflForm μ (X i) (X j) = cloverF μ (u i+u j+1) :=
    clover_entry (β := W.beta N p) W.haar (ravel_lattice_even (g := g) slope N p)
      (lo i) (hi i) (lo j) (hi j)
  refine (SlicePacket.weighted_form μ X X (fun _ => cloverObs_cont _ _)
    (fun _ => cloverObs_cont _ _) (fun i => v i * scale g slope N p)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [e]
  change _ = v i * v j * (scale g slope N p ^ 2 * cloverF μ (u i+u j+1))
  ring

def admissibleCost (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (X : halfField g slope N p → ℝ) : Set ℝ :=
  {B | 0 ≤ B ∧ ∀ Y : halfField g slope N p → ℝ, Continuous Y →
    pairing g slope N p X Y ^ 2 ≤ B * pairing g slope N p Y Y}

theorem pairing_nonneg (hs : 0 ≤ slope) (N p : ℕ) {Y : halfField g slope N p → ℝ}
    (cy : Continuous Y) : 0 ≤ pairing g slope N p Y Y := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  exact reflForm_self_nonneg (ravel_lattice_even (g := g) slope N p) (ravel_h_ge N p)
    (ravel_beta_nonneg (g := g) hs N p) W.haar cy

theorem optimal_cost (hs : 0 ≤ slope) (N p : ℕ) {X : halfField g slope N p → ℝ}
    (cx : Continuous X) :
    IsLeast (admissibleCost g slope N p X) (pairing g slope N p X X) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  refine ⟨⟨pairing_nonneg hs N p cx,fun Y cy => ?_⟩,?_⟩
  · have H := ravel_lattice_even (g := g) slope N p
    have b := reflForm_cs H (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs N p) W.haar cx cy
    rw [wilson_reflForm_symm (β := W.beta N p) H (ravel_h_ge N p) W.haar cy cx] at b
    change (pairing g slope N p X Y + pairing g slope N p X Y)^2 ≤
      4 * pairing g slope N p Y Y * pairing g slope N p X X at b
    nlinarith only [b]
  · intro B h
    by_cases pos : 0 < pairing g slope N p X X
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h.2 X cx) pos
    exact (le_of_not_gt pos).trans h.1

theorem sharp_probe (hs : 0 ≤ slope) (N p : ℕ) (u : ι → ℕ) (v : ι → ℝ)
    (lo : ∀ i, 1 ≤ u i) (hi : ∀ i, u i + 2 ≤ (p+1)*(N+2)) :
    IsLeast (admissibleCost g slope N p (probe g slope N p u v))
      (reflectedSum (read g slope N p) u v) := by
  rw [← probe_square g slope N p u v lo hi]
  exact optimal_cost hs N p (probe_cont _ _ _ _ _ _)

end
end Foundations.Substitutions.WilsonTick.CloverNative
