import Foundations.Substitutions.Evolution.LorentzChart
import Foundations.Substitutions.Dynamics.PisotDecay

/-! # Pisot substitutions have causal Lorentzian charts

Let a substitution on `d+1` letters be invertible and Pisot, with length
vector `ℓ` and expanding eigenvector `r`. Read time as the length pairing
`v ↦ ℓ ⬝ᵥ v` and read space through any linear map that is blind to `r`.
At refinement level `k` the face step of letter `a` has time `β^k ℓ a`,
while its spatial part is the image of a vector transverse to `ℓ` and so
tends to zero. Hence every such chart is causal at every sufficiently deep
level, and all the commutation theorems of `LorentzChart` apply.
-/

namespace Foundations.Substitutions.Evolution.PisotLorentz

open PisotSpec PisotSpec.Subst Matrix Filter Topology CausalSectors LorentzChart

variable {d : ℕ}

/-- The incidence matrix over the reals. -/
def realMat {n : ℕ} (σ : Subst n) : Matrix (Fin n) (Fin n) ℝ := σ.mat.map (Int.castRingHom ℝ)

theorem spatial_smul (c : ℝ) (x : Event d) : spatial (c • x) = c • spatial x := rfl

/-- Space as a linear map. -/
def spatialL : Event d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := spatial
  map_add' := spatial_add
  map_smul' := spatial_smul

variable {σ : Subst (d+1)} {β : ℝ} {ℓ : Fin (d+1) → ℝ}

theorem length_left (lengths : σ.LengthVec β ℓ) : (realMat σ)ᵀ *ᵥ ℓ = β • ℓ := by
  funext b
  change ∑ a, (σ.mat a b : ℝ) * ℓ a = β * ℓ b
  rw [mul_comm β, lengths.2 b]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem length_pair (lengths : σ.LengthVec β ℓ) (w : Fin (d+1) → ℝ) :
    ℓ ⬝ᵥ (realMat σ *ᵥ w) = β * (ℓ ⬝ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, length_left lengths, smul_dotProduct, smul_eq_mul]

theorem length_pow (lengths : σ.LengthVec β ℓ) (w : Fin (d+1) → ℝ) (K : ℕ) :
    ℓ ⬝ᵥ ((realMat σ ^ K) *ᵥ w) = β ^ K * (ℓ ⬝ᵥ w) := by
  induction K with
  | zero => rw [pow_zero, one_mulVec, pow_zero, one_mul]
  | succ K ih =>
    rw [pow_succ', ← mulVec_mulVec, length_pair lengths, ih, pow_succ', mul_assoc]

theorem eigen_pow {r : Fin (d+1) → ℝ} (hr : realMat σ *ᵥ r = β • r) (K : ℕ) :
    (realMat σ ^ K) *ᵥ r = β ^ K • r := by
  induction K with
  | zero => rw [pow_zero, one_mulVec, pow_zero, one_smul]
  | succ K ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hr, smul_smul, pow_succ]

/-- Face steps over the reals are columns of the real incidence power. -/
theorem real_jump (k : ℕ) (a : Fin (d+1)) :
    real (jump σ k a) = (realMat σ ^ k) *ᵥ Pi.single a 1 := by
  funext i
  have e : realMat σ ^ k = (σ.mat ^ k).map (Int.castRingHom ℝ) := (Matrix.map_pow _ _ _).symm
  rw [e]
  have h := RingHom.map_mulVec (Int.castRingHom ℝ) (σ.mat ^ k) (Pi.single a 1) i
  have hs : (Int.castRingHom ℝ) ∘ (Pi.single a (1 : ℤ) : Fin (d+1) → ℤ) = Pi.single a (1 : ℝ) := by
    funext j
    by_cases hj : j = a
    · rw [hj, Function.comp_apply, Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Function.comp_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  rw [hs] at h
  exact h

/-- Every chart whose time is the length pairing and whose space is blind
to the expanding eigenvector is causal at every sufficiently deep level. -/
theorem eventually_causal (hP : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) {r : Fin (d+1) → ℝ} (hr : realMat σ *ᵥ r = β • r) (hr0 : r ≠ 0)
    (L : (Fin (d+1) → ℝ) →ₗ[ℝ] Event d)
    (hTime : ∀ v, time (L v) = ℓ ⬝ᵥ v) (hBlind : spatial (L r) = 0) :
    ∀ᶠ k in atTop, Causal σ k L := by
  have hℓA := length_left lengths
  have hℓ0 : ℓ ≠ 0 := fun h => (lengths.1 0).ne' (congrFun h 0)
  have one_le : 1 ≤ β := hP.2.1.le
  have hℓr : ℓ ⬝ᵥ r ≠ 0 := by
    intro h0
    have dr := pisot_transverse_decay σ.mat β hP det ℓ hℓ0 hℓA r h0
    have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have small : ‖(0 : Fin (d+1) → ℝ)‖ < ‖r‖ := by
      rw [norm_zero]
      exact hpos
    obtain ⟨K, hK⟩ := (dr.norm.eventually (gt_mem_nhds small)).exists
    change ‖(realMat σ ^ K) *ᵥ r‖ < ‖r‖ at hK
    rw [eigen_pow hr K, norm_smul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans one_le) K)] at hK
    exact absurd hK (not_lt.mpr (le_mul_of_one_le_left hpos.le (one_le_pow₀ one_le)))
  show ∀ᶠ k in atTop, ∀ a, L (real (jump σ k a)) ∈ forwardCone
  rw [eventually_all]
  intro a
  let c := ℓ a / (ℓ ⬝ᵥ r)
  let z : Fin (d+1) → ℝ := Pi.single a 1 - c • r
  have hz : ℓ ⬝ᵥ z = 0 := by
    change ℓ ⬝ᵥ (Pi.single a 1 - c • r) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
      div_mul_cancel₀ _ hℓr, sub_self]
  have dec := pisot_transverse_decay σ.mat β hP det ℓ hℓ0 hℓA z hz
  have cont : Continuous fun w => spatial (L w) :=
    LinearMap.continuous_of_finiteDimensional (spatialL.comp L)
  have h0 : spatial (L 0) = 0 := by
    rw [map_zero]
    rfl
  have tend := ((cont.tendsto 0).comp dec).norm
  rw [h0, norm_zero] at tend
  filter_upwards [tend.eventually (gt_mem_nhds (lengths.1 a))] with K hK
  change ‖spatial (L ((realMat σ ^ K) *ᵥ z))‖ < ℓ a at hK
  change ‖spatial (L (real (jump σ K a)))‖ ≤ time (L (real (jump σ K a)))
  have split : (Pi.single a 1 : Fin (d+1) → ℝ) = c • r + z := (add_sub_cancel (c • r) _).symm
  have tval : time (L ((realMat σ ^ K) *ᵥ Pi.single a 1)) = β ^ K * ℓ a := by
    rw [hTime, length_pow lengths, dotProduct_single, mul_one]
  have sval : spatial (L ((realMat σ ^ K) *ᵥ Pi.single a 1)) =
      spatial (L ((realMat σ ^ K) *ᵥ z)) := by
    rw [split, mulVec_add, mulVec_smul, eigen_pow hr K, map_add, map_smul, map_smul,
      spatial_add, spatial_smul, spatial_smul, hBlind, smul_zero, smul_zero, zero_add]
  rw [real_jump, sval, tval]
  exact hK.le.trans (le_mul_of_one_le_left (lengths.1 a).le (one_le_pow₀ one_le))

end Foundations.Substitutions.Evolution.PisotLorentz
