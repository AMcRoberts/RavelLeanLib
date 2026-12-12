import Foundations.Substitutions.WilsonTick.Signed

/-! The abelian (Cartan) sector of the actual SU(2) Wilson action.

For any angles `θ : links → ℝ`, `cartan θ` is the vendor SU(2) configuration with link
`Φ (cos θ + i sin θ)`: all links lie in one maximal torus and pairwise commute.

* `rot_mul`, `star_rot`: `e^{ia} e^{ib} = e^{i(a+b)}`, `(e^{ia})* = e^{-ia}`.
* `fq_cartan`: the face quaternion is `e^{i (d₁θ)_p}` with the oriented coboundary of `Linear`.
* `cartan_energy`: `energy (cartan θ) = Σ_p (1 - cos (d₁θ)_p)` exactly (compact U(1) action).
* `cartan_le_quad`: `energy (cartan θ) ≤ Q(θ) / 2`: in this sector the nonlinear remainder of the
  actual action is `≤ 0`; it never adds cost to the quadratic form.
* `cartan_ge`: if all `|(d₁θ)_p| ≤ 1`, `energy ≥ Q(θ)/2 - (5/96) Σ_p (d₁θ)_p⁴`.
* `cartan_comm`: the commutator (nonabelian) deficit of any two Cartan links is `0`.
So on the Cartan sector the only Wilson cost is the abelian one, whose quadratic part is the signed
Laplacian `d₁ᵀ d₁` of `Linear`; any decay of slowly varying transverse modes there cannot come from
the nonabelian action term.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

/-- `e^{iθ}` as a unit quaternion. -/
def rot (θ : ℝ) : ℍ[ℝ] := ⟨Real.cos θ, Real.sin θ, 0, 0⟩

@[simp] lemma rot_re (θ : ℝ) : (rot θ).re = Real.cos θ := rfl
@[simp] lemma rot_imI (θ : ℝ) : (rot θ).imI = Real.sin θ := rfl
@[simp] lemma rot_imJ (θ : ℝ) : (rot θ).imJ = 0 := rfl
@[simp] lemma rot_imK (θ : ℝ) : (rot θ).imK = 0 := rfl

lemma rot_mul (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Real.cos_add, Real.sin_add] <;> ring

lemma star_rot (a : ℝ) : star (rot a) = rot (-a) := by
  ext <;> simp [Real.cos_neg, Real.sin_neg]

lemma rot_norm (a : ℝ) : ‖rot a‖ = 1 := by
  have h := SU2.norm_sq_eq (rot a)
  simp only [rot_re, rot_imI, rot_imJ, rot_imK] at h
  have : ‖rot a‖ ^ 2 = 1 := by rw [h]; nlinarith [Real.sin_sq_add_cos_sq a]
  nlinarith [norm_nonneg (rot a)]

/-- `rot θ` on the sphere. -/
def rotS (θ : ℝ) : S3 := ⟨rot θ, by simp [rot_norm]⟩

variable {n : Side}

/-- **The Cartan configuration** with angles `θ`. -/
def cartan (θ : Edge (Site n) → ℝ) : Config SUtwo n := fun l => Φ (rotS (θ l))

lemma lift_Φ (x : S3) : lift (Φ x) = x := Φ_inj (Φ_lift (Φ x))

lemma lift_cartan (θ : Edge (Site n) → ℝ) (l : Edge (Site n)) :
    (lift (cartan θ l) : ℍ[ℝ]) = rot (θ l) := by
  unfold cartan; rw [lift_Φ]; rfl

lemma qread_cartan (θ : Edge (Site n) → ℝ) (p : Face (Per n)) (k : Fin 4) :
    qread (cartan θ) p k = rot (sgn p k * θ (flink p k)) := by
  unfold qread sgn
  split_ifs <;> simp [lift_cartan, star_rot]

/-- The face quaternion is `e^{i (d₁ θ)_p}`. -/
theorem fq_cartan (θ : Edge (Site n) → ℝ) (p : Face (Per n)) :
    fq (cartan θ) p = rot (d1 θ p) := by
  unfold fq d1
  simp only [qread_cartan, rot_mul, Fin.sum_univ_four]

/-- **Exact Cartan action**: `energy (cartan θ) = Σ_p (1 - cos (d₁θ)_p)`. -/
theorem cartan_energy (θ : Edge (Site n) → ℝ) :
    energy (cartan θ) = ∑ p, (1 - Real.cos (d1 θ p)) := by
  unfold energy
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := face_price (cartan θ) p
  rw [norm_sub_one_sq _ (fq_norm _ p), fq_cartan, rot_re] at h
  linarith

/-- **The nonlinear term never adds cost on the Cartan sector**: `energy ≤ Q(θ)/2`. -/
theorem cartan_le_quad (θ : Edge (Site n) → ℝ) : energy (cartan θ) ≤ Q θ / 2 := by
  rw [cartan_energy]
  unfold Q
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun p _ => by
    have := Real.one_sub_sq_div_two_le_cos (x := d1 θ p); linarith

/-- Lower bound for small face angles: `energy ≥ Q/2 - (5/96) Σ (d₁θ)⁴`. -/
theorem cartan_ge (θ : Edge (Site n) → ℝ) (hs : ∀ p, |d1 θ p| ≤ 1) :
    Q θ / 2 - 5 / 96 * ∑ p, (d1 θ p) ^ 4 ≤ energy (cartan θ) := by
  rw [cartan_energy]
  unfold Q
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun p _ => by
    have h := Real.cos_bound (hs p)
    have h4 : |d1 θ p| ^ 4 = (d1 θ p) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4] at h
    have := (abs_le.mp h).2
    linarith

/-- The nonabelian (commutator) deficit vanishes between Cartan links. -/
theorem cartan_comm (a b : ℝ) :
    1 - (rot a * rot b * (rot a)⁻¹ * (rot b)⁻¹).re = 0 := by
  rw [SU2.deficit_zero_iff _ _ (rot_norm a) (rot_norm b), rot_mul, rot_mul, add_comm]

end

end Foundations.Substitutions.WilsonTick.Orient
