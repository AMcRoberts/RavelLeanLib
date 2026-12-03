import Mathlib

/-!
# Reconstructing a linear carrier from native overlap probabilities

For positive-amplitude event states, preservation of squared transition
amplitudes determines the full Gram matrix. It consequently preserves EVERY
linear relation among finite superpositions, even over an infinite word/history index set, without assuming a linear action.
The carrier is the coefficient space quotiented by exactly these relations.

This is a reconstruction result, not an assumed Wigner theorem. It does not
identify the reconstructed carrier with original letter counts, nor assert
that all NC histories are faithfully represented by unlabelled windows.
-/
namespace Foundations.Substitutions.Dynamics.ProbabilityCarrierReconstruction

open scoped InnerProductSpace Matrix ComplexConjugate
noncomputable section

variable {I H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def synthesize (v : I → H) : (I →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ v

theorem synthesis_inner_of_gram (v : I → H) (w : I → K)
    (gram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) (c d : I →₀ ℂ) :
    inner ℂ (synthesize v c) (synthesize v d) =
      inner ℂ (synthesize w c) (synthesize w d) := by
  classical
  change inner ℂ (c.sum fun i a => a • v i) (d.sum fun i a => a • v i) =
    inner ℂ (c.sum fun i a => a • w i) (d.sum fun i a => a • w i)
  simp only [Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,gram]

/-- The central reconstruction step: a probability symmetry cannot choose
incompatible images for two presentations of the same superposition. -/
theorem synthesis_kernel_eq_of_gram (v : I → H) (w : I → K)
    (gram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) :
    (synthesize v).ker = (synthesize w).ker := by
  ext c
  change synthesize v c = 0 ↔ synthesize w c = 0
  have he := synthesis_inner_of_gram v w gram c c
  constructor
  · intro zero
    rw [zero,inner_zero_left] at he
    exact inner_self_eq_zero.mp he.symm
  · intro zero
    rw [zero,inner_zero_left] at he
    exact inner_self_eq_zero.mp he

abbrev Carrier (v : I → H) := (I →₀ ℂ) ⧸ (synthesize v).ker

/-- A canonical linear carrier map forced by Gram/probability relations.
Only relation-compatible amplitudes are identified. No pre-existing linear
map on state space is supplied to this construction. -/
def reconstructedEquiv (v : I → H) (w : I → K)
    (gram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) :
    Carrier v ≃ₗ[ℂ] Carrier w := by
  unfold Carrier
  rw [synthesis_kernel_eq_of_gram v w gram]

theorem synthesis_norm_of_gram (v : I → H) (w : I → K)
    (gram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) (c : I →₀ ℂ) :
    ‖synthesize v c‖ = ‖synthesize w c‖ := by
  have he := synthesis_inner_of_gram v w gram c c
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  simp only [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,Complex.norm_real,
    Real.norm_eq_abs,abs_norm] at hn
  nlinarith [norm_nonneg (synthesize v c),norm_nonneg (synthesize w c)]

/-- Native indicator-event states have real nonnegative amplitudes. In this
sector the squared transition probability fixes the amplitude itself, so no
unproved phase choice is hidden in the reconstruction. -/
theorem gram_of_positive_transition_probabilities (v : I → H) (w : I → K)
    (vAmplitude : ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (v i) (v j) = (a : ℂ))
    (wAmplitude : ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (w i) (w j) = (a : ℂ))
    (probability : ∀ i j, ‖inner ℂ (v i) (v j)‖^2 = ‖inner ℂ (w i) (w j)‖^2) :
    ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j) := by
  intro i j
  obtain ⟨a,ha,hva⟩ := vAmplitude i j
  obtain ⟨b,hb,hwb⟩ := wAmplitude i j
  have hp := probability i j
  rw [hva,hwb] at hp
  have hs : a^2 = b^2 := by simpa using hp
  have hab : a = b := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hs) with he | he
    · exact he
    · linarith
  rw [hva,hwb,hab]

def reconstructedFromProbabilities (v : I → H) (w : I → K)
    (vAmplitude : ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (v i) (v j) = (a : ℂ))
    (wAmplitude : ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (w i) (w j) = (a : ℂ))
    (probability : ∀ i j, ‖inner ℂ (v i) (v j)‖^2 = ‖inner ℂ (w i) (w j)‖^2) :
    Carrier v ≃ₗ[ℂ] Carrier w :=
  reconstructedEquiv v w (gram_of_positive_transition_probabilities v w vAmplitude wAmplitude probability)

def rayProbability (x y : H) : ℝ := ‖inner ℂ x y‖^2 / (‖x‖^2*‖y‖^2)

/-- The normalized-ray formulation. Positivity of native event amplitudes
fixes the phase; preservation of probabilities forces a linear realization
of ALL finite word/history superpositions, even with an infinite index set. -/
def reconstructedFromUnitRayProbabilities (v : I → H) (w : I → K)
    (vUnit : ∀ i, ‖v i‖ = 1) (wUnit : ∀ i, ‖w i‖ = 1)
    (vAmplitude : ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (v i) (v j) = (a : ℂ))
    (wAmplitude : ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (w i) (w j) = (a : ℂ))
    (probability : ∀ i j, rayProbability (v i) (v j) = rayProbability (w i) (w j)) :
    Carrier v ≃ₗ[ℂ] Carrier w := by
  apply reconstructedFromProbabilities v w vAmplitude wAmplitude
  intro i j
  simpa only [rayProbability,vUnit,wUnit,one_pow,mul_one,div_one] using probability i j

end
end Foundations.Substitutions.Dynamics.ProbabilityCarrierReconstruction
