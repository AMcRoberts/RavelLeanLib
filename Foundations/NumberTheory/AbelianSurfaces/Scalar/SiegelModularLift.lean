/- Ravel Project
Siegel upper half-space geometry on `Betti.FrameOrbit` and the exact classical-to-adelic
weight-`(2, 2)` holomorphic lift into `Betti.analyticSections K`.

1. **Frame-to-Siegel geometry** (for ANY real infinite place `hv : v.IsReal` of ANY number field `F`):
   - `top`, `siegelCoord P := top P * (bottom P)⁻¹`;
   - `bottom_det_ne_zero`: `det (bottom (movingFrame a v)) ≠ 0` for every `a : Arch F`;
   - `siegelCoord_symm`: `(siegelCoord (movingFrame a v))ᵀ = siegelCoord (movingFrame a v)`;
   - `siegelCoord_im_formula`: exact identity
     `∑ i, ∑ j, w i * (siegelCoord (movingFrame a v) i j).im * w j = realMultiplier hv a * ∑ j, ‖v_ℂ j‖²`;
   - `siegelCoord_mem_siegelHalf`: `0 < realMultiplier hv a → siegelCoord (movingFrame a v) ∈ SiegelHalf`;
   - `realMultiplier_pos_iff`: `0 < realMultiplier hv a ↔ 0 < (siegelCoord (movingFrame a v) 0 0).im`;
   - `siegelCoord_right_mul` & `siegelCoord_four_mul`: exact right `GL₂(ℂ)`-invariance and left
     `GSp₄` fractional-linear transformation `Z ↦ (A Z + B)(C Z + D)⁻¹` with automorphy factor
     `det(C Z + D)`.
2. **Rational level-4 congruence subgroup**:
   - `rational_mem_integralLevel_multiplier`: every `γ : Rational ℚ` with
     `finiteMap ℚ γ ∈ integralLevel ℚ` has `(multiplier ℚ γ).val = 1 ∨ (multiplier ℚ γ).val = -1`;
   - `congruenceLevel_four_multiplier_eq_one`: at level `4` (`e v₂ ≥ 2`), every rational
     `γ ∈ Rational ℚ` with `finiteMap ℚ γ ∈ K` has `multiplier ℚ γ = 1` (`γ ∈ Sp₄(ℤ)`!).
3. **Exact Classical-to-Adelic Lift (`classicalToAdelic`)**:
   - Lifts ANY holomorphic weight-2 Siegel modular form `F : Plane → ℂ` on `SiegelHalf` for
     `Γ_K = { γ : Rational ℚ | finiteMap ℚ γ ∈ K }` directly to an actual element
     `classicalToAdelic K hμ F hF_an hF_mod : analyticSections K` with
     `adelic K (classicalToAdelic ...).val (1, 1) = F (Complex.I • 1)`!
   - Non-vanishing: `F (Complex.I • 1) ≠ 0 → adelic K (classicalToAdelic ...).val ≠ 0`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalNormalizer
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiAnalytic

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

open Matrix NumberField IsDedekindDomain Places Topology Filter
open scoped Matrix.Norms.Elementwise NumberField.AdeleRing Classical

noncomputable section

/-! ### 1. Siegel Upper Half-Space & Real-Place Frame Coordinates -/

/-- Top `2×2` block of a `4×2` complex frame. -/
def top (P : Frame) : Plane := P.submatrix Sum.inl id

/-- Siegel coordinate `Z(P) = top(P) · bottom(P)⁻¹` of a `4×2` complex frame. -/
def siegelCoord (P : Frame) : Plane := top P * (bottom P)⁻¹

/-- The genus-2 Siegel upper half-space: symmetric `2×2` complex matrices with
positive-definite imaginary part. -/
def SiegelHalf : Set Plane :=
  { Z : Plane | Zᵀ = Z ∧ ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < ∑ i : Fin 2, ∑ j : Fin 2, w i * (Z i j).im * w j }

/-- Block extraction for `Four ℂ`. -/
def blockA (M : Four ℂ) : Plane := M.submatrix Sum.inl Sum.inl
def blockB (M : Four ℂ) : Plane := M.submatrix Sum.inl Sum.inr
def blockC (M : Four ℂ) : Plane := M.submatrix Sum.inr Sum.inl
def blockD (M : Four ℂ) : Plane := M.submatrix Sum.inr Sum.inr

/-- Fractional linear action `(A Z + B)(C Z + D)⁻¹` of a `4×4` complex matrix on `Plane`. -/
def siegelAct (M : Four ℂ) (Z : Plane) : Plane :=
  (blockA M * Z + blockB M) * (blockC M * Z + blockD M)⁻¹

theorem frame_eq_fromRows (P : Frame) : P = Matrix.fromRows (top P) (bottom P) := by
  ext i j
  cases i <;> rfl

theorem four_eq_fromBlocks (M : Four ℂ) :
    M = Matrix.fromBlocks (blockA M) (blockB M) (blockC M) (blockD M) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem top_mul_plane (P : Frame) (D : Plane) : top (P * D) = top P * D := by
  rw [frame_eq_fromRows P, Matrix.fromRows_mul]
  rfl

theorem bottom_mul_plane (P : Frame) (D : Plane) : bottom (P * D) = bottom P * D := by
  rw [frame_eq_fromRows P, Matrix.fromRows_mul]
  rfl

theorem top_four_mul (M : Four ℂ) (P : Frame) :
    top (M * P) = blockA M * top P + blockB M * bottom P := by
  conv_lhs => rw [four_eq_fromBlocks M, frame_eq_fromRows P, Matrix.fromBlocks_mul_fromRows]
  rfl

theorem bottom_four_mul (M : Four ℂ) (P : Frame) :
    bottom (M * P) = blockC M * top P + blockD M * bottom P := by
  conv_lhs => rw [four_eq_fromBlocks M, frame_eq_fromRows P, Matrix.fromBlocks_mul_fromRows]
  rfl

theorem siegelCoord_right_mul (P : Frame) (D : Plane) (hP : IsUnit (bottom P).det)
    (hD : IsUnit D.det) :
    siegelCoord (P * D) = siegelCoord P := by
  have hinv : (bottom P * D)⁻¹ = D⁻¹ * (bottom P)⁻¹ := by
    rw [Matrix.inv_eq_right_inv]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, Matrix.mul_nonsing_inv _ hD, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hP]
  unfold siegelCoord
  rw [top_mul_plane, bottom_mul_plane, hinv,
    ← Matrix.mul_assoc, Matrix.mul_assoc (top P), Matrix.mul_nonsing_inv _ hD, Matrix.mul_one]

theorem bottom_four_mul_of_isUnit (M : Four ℂ) (P : Frame) (hP : IsUnit (bottom P).det) :
    bottom (M * P) = (blockC M * siegelCoord P + blockD M) * bottom P := by
  rw [bottom_four_mul, Matrix.add_mul, Matrix.mul_assoc, siegelCoord, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]

theorem top_four_mul_of_isUnit (M : Four ℂ) (P : Frame) (hP : IsUnit (bottom P).det) :
    top (M * P) = (blockA M * siegelCoord P + blockB M) * bottom P := by
  rw [top_four_mul, Matrix.add_mul, Matrix.mul_assoc, siegelCoord, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]

theorem siegelCoord_four_mul (M : Four ℂ) (P : Frame)
    (hP : IsUnit (bottom P).det) (hMP : IsUnit (bottom (M * P)).det) :
    siegelCoord (M * P) = siegelAct M (siegelCoord P) := by
  have hCD : IsUnit (blockC M * siegelCoord P + blockD M).det := by
    rw [bottom_four_mul_of_isUnit M P hP, Matrix.det_mul] at hMP
    exact isUnit_of_mul_isUnit_left hMP
  have hinv : ((blockC M * siegelCoord P + blockD M) * bottom P)⁻¹ =
      (bottom P)⁻¹ * (blockC M * siegelCoord P + blockD M)⁻¹ := by
    rw [Matrix.inv_eq_right_inv]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (bottom P), Matrix.mul_nonsing_inv _ hP,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hCD]
  calc siegelCoord (M * P)
      = top (M * P) * (bottom (M * P))⁻¹ := rfl
    _ = ((blockA M * siegelCoord P + blockB M) * bottom P) *
          ((blockC M * siegelCoord P + blockD M) * bottom P)⁻¹ := by
          rw [top_four_mul_of_isUnit M P hP, bottom_four_mul_of_isUnit M P hP]
    _ = (blockA M * siegelCoord P + blockB M) * (blockC M * siegelCoord P + blockD M)⁻¹ := by
          rw [hinv, ← Matrix.mul_assoc, Matrix.mul_assoc (blockA M * siegelCoord P + blockB M),
            Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    _ = siegelAct M (siegelCoord P) := rfl

section RealPlaceGeometry

variable {F : Type} [Field F] {v : InfinitePlace F} (hv : v.IsReal)

/-- Real-valued homomorphism `InfiniteAdeleRing F →+* ℝ` at a real infinite place `v`. -/
def realRead : InfiniteAdeleRing F →+* ℝ :=
  (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv).comp (Pi.evalRingHom _ v)

theorem complex_ofReal_realRead (x : InfiniteAdeleRing F) :
    (realRead hv x : ℂ) = infiniteRead v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv (x v)

/-- The real similitude multiplier of `a : Arch F` at a real infinite place `v`. -/
def realMultiplier (a : Arch F) : ℝ :=
  realRead hv (multiplier _ a).val

theorem realMultiplier_ne_zero (a : Arch F) : realMultiplier hv a ≠ 0 := by
  have h1 : (realMultiplier hv a : ℂ) = infiniteRead v (multiplier _ a).val :=
    complex_ofReal_realRead hv _
  intro h0
  rw [h0, Complex.ofReal_zero] at h1
  have hu : IsUnit (infiniteRead v (multiplier _ a).val) :=
    (multiplier _ a).isUnit.map (infiniteRead v)
  exact hu.ne_zero h1.symm

theorem realMultiplier_mul (a b : Arch F) :
    realMultiplier hv (a * b) = realMultiplier hv a * realMultiplier hv b := by
  unfold realMultiplier
  rw [map_mul, Units.val_mul, map_mul]

theorem realMultiplier_one : realMultiplier hv (1 : Arch F) = 1 := by
  unfold realMultiplier
  rw [map_one, Units.val_one, map_one]

include hv in
theorem atPlace_conjTranspose_eq_transpose (a : Arch F) :
    (atPlace (infiniteRead v) a)ᴴ = (atPlace (infiniteRead v) a)ᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, atPlace, Matrix.map_apply]
  rw [← complex_ofReal_realRead hv]
  exact Complex.conj_ofReal _

theorem atPlace_symplectic (a : Arch F) :
    (atPlace (infiniteRead v) a)ᵀ * Matrix.J (Fin 2) ℂ * atPlace (infiniteRead v) a =
      infiniteRead v (multiplier _ a).val • Matrix.J (Fin 2) ℂ := by
  have h := congrArg (fun M : Four (InfiniteAdeleRing F) => M.map (infiniteRead v)) a.property
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  unfold atPlace
  change (a.val.1.val.map (infiniteRead v))ᵀ * Matrix.J (Fin 2) ℂ *
      a.val.1.val.map (infiniteRead v) = _
  rw [h]
  ext i j
  have hJ : (infiniteRead v) (Matrix.J (Fin 2) (InfiniteAdeleRing F) i j) = Matrix.J (Fin 2) ℂ i j :=
    congrFun (congrFun (Matrix.map_J (Fin 2) (infiniteRead v)) i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, multiplier, hJ]
  rfl

/-- Key Hermitian symplectic pairing on `basisFrame *ᵥ u`: equals `2 i · ∑ j, ‖u j‖²`. -/
theorem hermitian_pairing_basis (u : Fin 2 → ℂ) :
    star (basisFrame *ᵥ u) ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ (basisFrame *ᵥ u)) =
      2 * Complex.I * ∑ j : Fin 2, ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
  have hJ : Matrix.J (Fin 2) ℂ *ᵥ (basisFrame *ᵥ u) = Complex.I • (basisFrame *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, complex_structure, Matrix.smul_mulVec]
  rw [hJ, dotProduct_smul, smul_eq_mul]
  have htop_u (i : Fin 2) : (basisFrame *ᵥ u) (Sum.inl i) = Complex.I * u i := by
    fin_cases i <;> simp [basisFrame, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hbot_u (i : Fin 2) : (basisFrame *ᵥ u) (Sum.inr i) = u i := by
    fin_cases i <;> simp [basisFrame, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hnorm : star (basisFrame *ᵥ u) ⬝ᵥ (basisFrame *ᵥ u) =
      2 * ∑ j : Fin 2, ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, htop_u, hbot_u, Complex.star_def,
      map_mul, Complex.conj_I]
    have h1 : ∀ j : Fin 2, (-Complex.I) * (starRingEnd ℂ) (u j) * (Complex.I * u j) =
        ((‖u j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      calc (-Complex.I) * (starRingEnd ℂ) (u j) * (Complex.I * u j)
          = -(Complex.I * Complex.I) * (u j * (starRingEnd ℂ) (u j)) := by ring
        _ = u j * (starRingEnd ℂ) (u j) := by rw [Complex.I_mul_I]; ring
        _ = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ∀ j : Fin 2, (starRingEnd ℂ) (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, h2]
    ring
  rw [hnorm]
  ring

/-- Hermitian symplectic pairing on `movingFrame a v *ᵥ u`: scales by `realMultiplier hv a`. -/
theorem hermitian_pairing_movingFrame (a : Arch F) (u : Fin 2 → ℂ) :
    star (movingFrame a v *ᵥ u) ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ (movingFrame a v *ᵥ u)) =
      (realMultiplier hv a : ℂ) * (2 * Complex.I * ∑ j : Fin 2, ((‖u j‖ ^ 2 : ℝ) : ℂ)) := by
  let M := atPlace (infiniteRead v) a
  let x := basisFrame *ᵥ u
  have hMx : movingFrame a v *ᵥ u = M *ᵥ x := by
    rw [movingFrame, Matrix.mulVec_mulVec]
  rw [hMx]
  calc star (M *ᵥ x) ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ (M *ᵥ x))
      = (star x ᵥ* Mᴴ) ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ (M *ᵥ x)) := by rw [Matrix.star_mulVec]
    _ = star x ⬝ᵥ (Mᴴ *ᵥ (Matrix.J (Fin 2) ℂ *ᵥ (M *ᵥ x))) :=
          (Matrix.dotProduct_mulVec (star x) Mᴴ (Matrix.J (Fin 2) ℂ *ᵥ (M *ᵥ x))).symm
    _ = star x ⬝ᵥ ((Mᵀ * Matrix.J (Fin 2) ℂ * M) *ᵥ x) := by
          rw [atPlace_conjTranspose_eq_transpose hv a, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = star x ⬝ᵥ ((infiniteRead v (multiplier _ a).val • Matrix.J (Fin 2) ℂ) *ᵥ x) := by
          rw [atPlace_symplectic]
    _ = (realMultiplier hv a : ℂ) * (star x ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ x)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← complex_ofReal_realRead hv]
          rfl
    _ = (realMultiplier hv a : ℂ) * (2 * Complex.I * ∑ j : Fin 2, ((‖u j‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hermitian_pairing_basis]

include hv in
/-- **Every real-place frame `movingFrame a v` has invertible bottom `2×2` block!** -/
theorem bottom_det_ne_zero (a : Arch F) : (bottom (movingFrame a v)).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let y : Index → ℂ := movingFrame a v *ᵥ u
  have hbot : ∀ j : Fin 2, y (Sum.inr j) = 0 := by
    intro j
    have := congrFun hu_ker j
    simpa [y, bottom, Matrix.mulVec, dotProduct] using this
  have hzero : star y ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ y) = 0 := by
    have h1 : ∀ i : Fin 2, (Matrix.J (Fin 2) ℂ *ᵥ y) (Sum.inl i) = 0 := by
      intro i
      simp only [Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add, hbot, mul_zero]
    have h2 : ∀ i : Fin 2, star (y (Sum.inr i)) = 0 := by
      intro i; rw [hbot i, star_zero]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, h1, h2, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  change star (movingFrame a v *ᵥ u) ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ (movingFrame a v *ᵥ u)) = 0 at hzero
  rw [hermitian_pairing_movingFrame hv a u] at hzero
  have hmul_ne : (realMultiplier hv a : ℂ) * (2 * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (realMultiplier_ne_zero hv a))
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hsum0 : (∑ j : Fin 2, ((‖u j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    have : ((realMultiplier hv a : ℂ) * (2 * Complex.I)) *
        (∑ j : Fin 2, ((‖u j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      linear_combination hzero
    exact (mul_eq_zero.mp this).resolve_left hmul_ne
  have hsum_real : (∑ j : Fin 2, ‖u j‖ ^ 2) = 0 := by
    exact_mod_cast hsum0
  have hall : ∀ j : Fin 2, u j = 0 := by
    intro j
    have hj : ‖u j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (‖u k‖)).mp hsum_real j
        (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  exact hu_ne (funext hall)

include hv in
theorem bottom_isUnit_det (a : Arch F) : IsUnit (bottom (movingFrame a v)).det :=
  isUnit_iff_ne_zero.mpr (bottom_det_ne_zero hv a)

include hv in
/-- **Symmetry of the Siegel coordinate**: `siegelCoord (movingFrame a v)ᵀ = siegelCoord (movingFrame a v)`. -/
theorem siegelCoord_symm (a : Arch F) :
    (siegelCoord (movingFrame a v))ᵀ = siegelCoord (movingFrame a v) := by
  let P := movingFrame a v
  have hPJP : Pᵀ * Matrix.J (Fin 2) ℂ * P = 0 := by
    have h1 : basisFrameᵀ * Matrix.J (Fin 2) ℂ * basisFrame = 0 := by
      rw [Matrix.mul_assoc, complex_structure, Matrix.mul_smul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [basisFrame, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Complex.I_mul_I]
    calc Pᵀ * Matrix.J (Fin 2) ℂ * P
        = basisFrameᵀ * ((atPlace (infiniteRead v) a)ᵀ * Matrix.J (Fin 2) ℂ *
            atPlace (infiniteRead v) a) * basisFrame := by
            simp only [P, movingFrame, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = infiniteRead v (multiplier _ a).val • (basisFrameᵀ * Matrix.J (Fin 2) ℂ * basisFrame) := by
            rw [atPlace_symplectic, Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [h1, smul_zero]
  have hrel : (bottom P)ᵀ * top P = (top P)ᵀ * bottom P := by
    have h0 : -(top P)ᵀ * bottom P + (bottom P)ᵀ * top P = 0 := by
      have hexp : Pᵀ * Matrix.J (Fin 2) ℂ * P = -(top P)ᵀ * bottom P + (bottom P)ᵀ * top P := by
        conv_lhs => rw [frame_eq_fromRows P, Matrix.J]
        ext i j
        simp [Matrix.mul_apply, Fintype.sum_sum_type, top, bottom]
        ring
      rw [← hexp, hPJP]
    calc (bottom P)ᵀ * top P
        = (top P)ᵀ * bottom P + (-(top P)ᵀ * bottom P + (bottom P)ᵀ * top P) := by
            rw [Matrix.neg_mul, add_neg_cancel_left]
      _ = (top P)ᵀ * bottom P := by rw [h0, add_zero]
  have hU : IsUnit (bottom P).det := bottom_isUnit_det hv a
  have hUt : IsUnit (bottom P)ᵀ.det := by rwa [Matrix.det_transpose]
  unfold siegelCoord
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc (bottom P)ᵀ⁻¹ * (top P)ᵀ
      = (bottom P)ᵀ⁻¹ * ((top P)ᵀ * bottom P) * (bottom P)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]
    _ = (bottom P)ᵀ⁻¹ * ((bottom P)ᵀ * top P) * (bottom P)⁻¹ := by rw [← hrel]
    _ = top P * (bottom P)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUt, Matrix.one_mul]

/-- **Exact imaginary-part quadratic form identity**:
for every `w : Fin 2 → ℝ`,
`∑ i, ∑ j, w i * (siegelCoord (movingFrame a v) i j).im * w j = realMultiplier hv a * ∑ j, ‖((bottom P)⁻¹ *ᵥ w) j‖²`. -/
theorem siegelCoord_im_formula (a : Arch F) (w : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, w i * (siegelCoord (movingFrame a v) i j).im * w j) =
      realMultiplier hv a *
        ∑ j : Fin 2, ‖((bottom (movingFrame a v))⁻¹ *ᵥ fun k => (w k : ℂ)) j‖ ^ 2 := by
  let P := movingFrame a v
  let Z := siegelCoord P
  let wC : Fin 2 → ℂ := fun k => (w k : ℂ)
  let u : Fin 2 → ℂ := (bottom P)⁻¹ *ᵥ wC
  let y : Index → ℂ := P *ᵥ u
  have hU : IsUnit (bottom P).det := bottom_isUnit_det hv a
  have hPu_top : ∀ i : Fin 2, y (Sum.inl i) = (Z *ᵥ wC) i := by
    intro i
    have h1 : y (Sum.inl i) = (top P *ᵥ u) i := by
      simp [y, top, Matrix.mulVec, dotProduct]
    rw [h1, show top P *ᵥ u = Z *ᵥ wC by
      dsimp only [u, Z, siegelCoord]; rw [Matrix.mulVec_mulVec]]
  have hPu_bot : ∀ i : Fin 2, y (Sum.inr i) = wC i := by
    intro i
    have h1 : y (Sum.inr i) = (bottom P *ᵥ u) i := by
      simp [y, bottom, Matrix.mulVec, dotProduct]
    rw [h1, show bottom P *ᵥ u = wC by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]]
  have hlhs : star y ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ y) =
      2 * Complex.I * ((∑ i : Fin 2, ∑ j : Fin 2, w i * (Z i j).im * w j : ℝ) : ℂ) := by
    have hJ_inl : ∀ i : Fin 2, (Matrix.J (Fin 2) ℂ *ᵥ y) (Sum.inl i) = -wC i := by
      intro i
      simp only [Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Matrix.neg_apply, zero_mul, Finset.sum_const_zero, zero_add, hPu_bot, neg_mul,
        Finset.sum_neg_distrib, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hJ_inr : ∀ i : Fin 2, (Matrix.J (Fin 2) ℂ *ᵥ y) (Sum.inr i) = (Z *ᵥ wC) i := by
      intro i
      simp only [Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, hPu_top, Matrix.one_apply, ite_mul,
        one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, hPu_top, hPu_bot, hJ_inl, hJ_inr]
    have hw_star : ∀ i : Fin 2, star (wC i) = wC i := fun i => Complex.conj_ofReal (w i)
    simp_rw [hw_star]
    have hcomb : (∑ i : Fin 2, star ((Z *ᵥ wC) i) * (-wC i)) + (∑ i : Fin 2, wC i * (Z *ᵥ wC) i) =
        ∑ i : Fin 2, ∑ j : Fin 2, wC i * (Z i j - star (Z i j)) * wC j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', hw_star, Finset.mul_sum,
        Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hcomb]
    have him : ∀ z : ℂ, z - star z = 2 * Complex.I * (z.im : ℂ) := fun z => by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    simp_rw [him]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrhs := hermitian_pairing_movingFrame hv a u
  change star y ⬝ᵥ (Matrix.J (Fin 2) ℂ *ᵥ y) = _ at hrhs
  rw [hlhs] at hrhs
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have heqC : ((∑ i : Fin 2, ∑ j : Fin 2, w i * (Z i j).im * w j : ℝ) : ℂ) =
      ((realMultiplier hv a * ∑ j : Fin 2, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2I
    rw [hrhs, Complex.ofReal_mul, Complex.ofReal_sum]
    ring
  exact Complex.ofReal_injective heqC

theorem siegelCoord_mem_siegelHalf (a : Arch F) (hpos : 0 < realMultiplier hv a) :
    siegelCoord (movingFrame a v) ∈ SiegelHalf := by
  refine ⟨siegelCoord_symm hv a, fun w hw => ?_⟩
  rw [siegelCoord_im_formula hv a w]
  apply mul_pos hpos
  let u : Fin 2 → ℂ := (bottom (movingFrame a v))⁻¹ *ᵥ fun k => (w k : ℂ)
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hw
    funext k
    have hU : IsUnit (bottom (movingFrame a v)).det := bottom_isUnit_det hv a
    have hwC : (fun k => (w k : ℂ)) = 0 := by
      have := congrArg (bottom (movingFrame a v) *ᵥ ·) h0
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    exact Complex.ofReal_eq_zero.mp (congrFun hwC k)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu_ne
  have hjpos : 0 < ‖u j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj)
  exact lt_of_lt_of_le hjpos (Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j))

/-- Sign of `realMultiplier hv a` is detected purely by `(siegelCoord (movingFrame a v) 0 0).im`! -/
theorem realMultiplier_pos_iff (a : Arch F) :
    0 < realMultiplier hv a ↔ 0 < (siegelCoord (movingFrame a v) 0 0).im := by
  let e0 : Fin 2 → ℝ := ![1, 0]
  have he0_ne : e0 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hform := siegelCoord_im_formula hv a e0
  have hlhs : (∑ i : Fin 2, ∑ j : Fin 2, e0 i * (siegelCoord (movingFrame a v) i j).im * e0 j) =
      (siegelCoord (movingFrame a v) 0 0).im := by
    simp [Fin.sum_univ_two, e0]
  rw [hlhs] at hform
  let u : Fin 2 → ℂ := (bottom (movingFrame a v))⁻¹ *ᵥ fun k => (e0 k : ℂ)
  have hu_pos : 0 < ∑ j : Fin 2, ‖u j‖ ^ 2 := by
    have hu_ne : u ≠ 0 := by
      intro h0
      apply he0_ne
      funext k
      have hU := bottom_isUnit_det hv a
      have hwC : (fun k => (e0 k : ℂ)) = 0 := by
        have := congrArg (bottom (movingFrame a v) *ᵥ ·) h0
        simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      exact Complex.ofReal_eq_zero.mp (congrFun hwC k)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
      (Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j))
  rw [hform]
  exact ⟨fun h => mul_pos h hu_pos, fun h => pos_of_mul_pos_left h hu_pos.le⟩

theorem realMultiplier_neg_iff (a : Arch F) :
    realMultiplier hv a < 0 ↔ (siegelCoord (movingFrame a v) 0 0).im < 0 := by
  let e0 : Fin 2 → ℝ := ![1, 0]
  have he0_ne : e0 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hform := siegelCoord_im_formula hv a e0
  have hlhs : (∑ i : Fin 2, ∑ j : Fin 2, e0 i * (siegelCoord (movingFrame a v) i j).im * e0 j) =
      (siegelCoord (movingFrame a v) 0 0).im := by
    simp [Fin.sum_univ_two, e0]
  rw [hlhs] at hform
  let u : Fin 2 → ℂ := (bottom (movingFrame a v))⁻¹ *ᵥ fun k => (e0 k : ℂ)
  have hu_pos : 0 < ∑ j : Fin 2, ‖u j‖ ^ 2 := by
    have hu_ne : u ≠ 0 := by
      intro h0
      apply he0_ne
      funext k
      have hU := bottom_isUnit_det hv a
      have hwC : (fun k => (e0 k : ℂ)) = 0 := by
        have := congrArg (bottom (movingFrame a v) *ᵥ ·) h0
        simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      exact Complex.ofReal_eq_zero.mp (congrFun hwC k)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
      (Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j))
  rw [hform]
  exact ⟨fun h => mul_neg_of_neg_of_pos h hu_pos, fun h => neg_of_mul_neg_left h hu_pos.le⟩

end RealPlaceGeometry

/-! ### 2. Rational Points in `integralLevel ℚ` & Level-4 Congruence Subgroup -/

/-- The unique infinite place of `ℚ` is real. -/
theorem rat_infinitePlace_isReal (v : InfinitePlace ℚ) : v.IsReal := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  rw [InfinitePlace.isReal_iff]
  ext x
  simp [Rat.infinitePlace]

/-- Every rational `q ∈ ℚ` whose finite adele image is a unit in `intSubring ℚ` satisfies
`|q| = 1` (hence `q = 1 ∨ q = -1`). -/
theorem rat_unit_eq_one_or_neg_one {q : ℚˣ}
    (h1 : (Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom q).val ∈ intSubring ℚ)
    (h2 : (Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom q)⁻¹.val ∈ intSubring ℚ) :
    q.val = 1 ∨ q.val = -1 := by
  have hnorm1 : finiteIdeleNorm ℚ (Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom q) = 1 :=
    finiteIdeleNorm_eq_one_of_int ℚ h1 h2
  rw [finiteIdeleNorm_algebraMap] at hnorm1
  have habs_real : ((|(Algebra.norm ℚ) q.val| : ℚ) : ℝ) = 1 := by
    have := congrArg Inv.inv hnorm1
    rw [Rat.cast_inv, inv_inv, inv_one] at this
    exact this
  have hnorm_eq : (Algebra.norm ℚ) q.val = q.val :=
    congrArg (fun f : ℚ →* ℚ => f q.val) (Algebra.norm_self ℚ)
  have habs : |q.val| = 1 := by
    have hq1 : |(Algebra.norm ℚ) q.val| = 1 := by exact_mod_cast habs_real
    rwa [hnorm_eq] at hq1
  exact eq_or_eq_neg_of_abs_eq habs

/-- Every rational point `γ ∈ Rational ℚ` inside `integralLevel ℚ` has `multiplier ℚ γ = ±1`. -/
theorem rational_mem_integralLevel_multiplier {γ : Rational ℚ}
    (hγ : finiteMap ℚ γ ∈ integralLevel ℚ) :
    (multiplier ℚ γ).val = 1 ∨ (multiplier ℚ γ).val = -1 := by
  have h1 : (Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom (multiplier ℚ γ)).val ∈ intSubring ℚ :=
    hγ.2.2.1
  have h2 : (Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom (multiplier ℚ γ))⁻¹.val ∈ intSubring ℚ := by
    change (multiplier 𝔸ᶠ[ℚ] (finiteMap ℚ γ))⁻¹.val ∈ intSubring ℚ
    rw [← map_inv]
    exact hγ.2.2.2
  exact rat_unit_eq_one_or_neg_one h1 h2

/-- If `K ≤ integralLevel ℚ` imposes congruence mod `4` at a place `v₂` above `2`
(`Valued.v (2 : v₂.adicCompletion ℚ) = exp (-1)` and `v₂ ∈ S`, `2 ≤ e v₂`), then EVERY rational
point `γ ∈ Rational ℚ` with `finiteMap ℚ γ ∈ K` automatically has `multiplier ℚ γ = 1`! -/
theorem congruenceLevel_four_multiplier_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (e : HeightOneSpectrum (𝓞 ℚ) → ℕ)
    (v₂ : HeightOneSpectrum (𝓞 ℚ)) (hv₂S : v₂ ∈ S) (he₂ : 2 ≤ e v₂)
    (h2val : Valued.v (algebraMap ℚ (v₂.adicCompletion ℚ) 2) = WithZero.exp (-1 : ℤ))
    {K : Subgroup (FinitePart ℚ)} (hK : K ≤ congruenceLevel ℚ S e)
    {γ : Rational ℚ} (hγ : finiteMap ℚ γ ∈ K) :
    multiplier ℚ γ = 1 := by
  have hmem := hK hγ
  have hpm := rational_mem_integralLevel_multiplier (congruenceLevel_le_integral ℚ S e hmem)
  rcases hpm with h1 | hm1
  · exact Units.ext h1
  · exfalso
    have hcong := (hmem.2 v₂ hv₂S).2
    have hval_sub : (multiplier 𝔸ᶠ[ℚ] (finiteMap ℚ γ)).val v₂ - 1 =
        -(algebraMap ℚ (v₂.adicCompletion ℚ) 2) := by
      change algebraMap ℚ (v₂.adicCompletion ℚ) (multiplier ℚ γ).val - 1 = _
      rw [hm1]
      have : (-1 : ℚ) - 1 = -(2 : ℚ) := by norm_num
      rw [← map_one (algebraMap ℚ (v₂.adicCompletion ℚ)), ← map_sub, this, map_neg]
    rw [hval_sub, Valuation.map_neg, h2val] at hcong
    have hle : (-1 : ℤ) ≤ -(e v₂ : ℤ) := (WithZero.exp_le_exp).mp hcong
    omega

/-! ### 3. Exact Classical-to-Adelic Weight-`(2, 2)` Holomorphic Lift (`classicalToAdelic`) -/

/-- Analyticity of `P ↦ det (bottom P)` on `Frame`. -/
theorem analyticAt_det_bottom (P : Frame) :
    AnalyticAt ℂ (fun Q : Frame => (bottom Q).det) P := by
  have hentry (i j : Fin 2) : AnalyticAt ℂ (fun Q : Frame => bottom Q i j) P := by
    let L : Frame →L[ℂ] ℂ :=
      { toFun := fun Q => bottom Q i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by
          change Continuous (fun Q : Frame => Q (Sum.inr i) j)
          exact (continuous_apply j).comp (continuous_apply (Sum.inr i)) }
    exact L.analyticAt P
  have hdet : (fun Q : Frame => (bottom Q).det) =
      fun Q => bottom Q 0 0 * bottom Q 1 1 - bottom Q 0 1 * bottom Q 1 0 := by
    funext Q
    rw [Matrix.det_fin_two]
  rw [hdet]
  exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))

/-- Analyticity of `P ↦ siegelCoord P = top P * (bottom P)⁻¹` whenever `(bottom P).det ≠ 0`. -/
theorem analyticAt_siegelCoord (P : Frame) (hdet : (bottom P).det ≠ 0) :
    AnalyticAt ℂ siegelCoord P := by
  have htop (i j : Fin 2) : AnalyticAt ℂ (fun Q : Frame => top Q i j) P := by
    let L : Frame →L[ℂ] ℂ :=
      { toFun := fun Q => top Q i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by
          change Continuous (fun Q : Frame => Q (Sum.inl i) j)
          exact (continuous_apply j).comp (continuous_apply (Sum.inl i)) }
    exact L.analyticAt P
  have hbot (i j : Fin 2) : AnalyticAt ℂ (fun Q : Frame => bottom Q i j) P := by
    let L : Frame →L[ℂ] ℂ :=
      { toFun := fun Q => bottom Q i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by
          change Continuous (fun Q : Frame => Q (Sum.inr i) j)
          exact (continuous_apply j).comp (continuous_apply (Sum.inr i)) }
    exact L.analyticAt P
  have hadj (i j : Fin 2) : AnalyticAt ℂ (fun Q : Frame => (bottom Q).adjugate i j) P := by
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using hbot 1 1
    · change AnalyticAt ℂ (fun Q : Frame => (bottom Q).adjugate 0 1) P
      have : (fun Q : Frame => (bottom Q).adjugate 0 1) = fun Q => -(bottom Q 0 1) := by
        funext Q; simp [Matrix.adjugate_fin_two]
      rw [this]; exact (hbot 0 1).neg
    · change AnalyticAt ℂ (fun Q : Frame => (bottom Q).adjugate 1 0) P
      have : (fun Q : Frame => (bottom Q).adjugate 1 0) = fun Q => -(bottom Q 1 0) := by
        funext Q; simp [Matrix.adjugate_fin_two]
      rw [this]; exact (hbot 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hbot 0 0
  have hinv_det : AnalyticAt ℂ (fun Q : Frame => (bottom Q).det⁻¹) P :=
    (analyticAt_det_bottom P).inv hdet
  have hinv_entry (i j : Fin 2) : AnalyticAt ℂ (fun Q : Frame => (bottom Q)⁻¹ i j) P := by
    have heq : (fun Q : Frame => (bottom Q)⁻¹ i j) =
        fun Q => (bottom Q).det⁻¹ * (bottom Q).adjugate i j := by
      funext Q
      simp [Matrix.inv_def, smul_eq_mul]
    rw [heq]
    exact hinv_det.mul (hadj i j)
  have hentry (i j : Fin 2) : AnalyticAt ℂ (fun Q : Frame => siegelCoord Q i j) P := by
    have heq : (fun Q : Frame => siegelCoord Q i j) =
        fun Q => ∑ k : Fin 2, top Q i k * (bottom Q)⁻¹ k j := by
      funext Q
      simp [siegelCoord, Matrix.mul_apply]
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (htop i k).mul (hinv_entry k j)
  let basis (i j : Fin 2) : Plane := Matrix.single i j 1
  have hdecomp : siegelCoord =
      fun Q => ∑ i : Fin 2, ∑ j : Fin 2, siegelCoord Q i j • basis i j := by
    funext Q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [basis, Matrix.single]
  rw [hdecomp]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (hentry i j).smul analyticAt_const

/-- The finite-adele double-coset support `GSp₄(ℚ) · K ⊆ FinitePart ℚ`. -/
def rationalSupport (K : Subgroup (FinitePart ℚ)) : Set (FinitePart ℚ) :=
  { b : FinitePart ℚ | ∃ (γ : Rational ℚ) (k : FinitePart ℚ), k ∈ K ∧ b = finiteMap ℚ γ * k }

/-- Base classical section on `Arch ℚ` attached to a function `F : Plane → ℂ`, supported on
the positive-multiplier component `0 < realMultiplier`. -/
def archLift (F : Plane → ℂ) (a : Arch ℚ) : ℂ :=
  let v₀ : InfinitePlace ℚ := default
  if 0 < realMultiplier (rat_infinitePlace_isReal v₀) a then
    (normMultiplier ℚ a) ^ 3 * ((bottom (movingFrame a v₀)).det⁻¹ ^ 2) *
      F (siegelCoord (movingFrame a v₀))
  else 0

theorem archLift_left_invariance (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z)
    (γ : Rational ℚ) (hγ : finiteMap ℚ γ ∈ K) (a : Arch ℚ) :
    archLift F (archMap ℚ γ * a) = archLift F a := by
  let v₀ : InfinitePlace ℚ := default
  have hv₀ : v₀.IsReal := rat_infinitePlace_isReal v₀
  have hmult1 : multiplier _ (archMap ℚ γ) = 1 := by
    change Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom (multiplier ℚ γ) = 1
    rw [hμ γ hγ, map_one]
  have hrm : realMultiplier hv₀ (archMap ℚ γ * a) = realMultiplier hv₀ a := by
    rw [realMultiplier_mul]
    have : realMultiplier hv₀ (archMap ℚ γ) = 1 := by
      unfold realMultiplier; rw [hmult1, Units.val_one, map_one]
    rw [this, one_mul]
  have hnm : normMultiplier ℚ (archMap ℚ γ * a) = normMultiplier ℚ a := by
    rw [map_mul]
    have : normMultiplier ℚ (archMap ℚ γ) = 1 := by
      change ∏ v : InfinitePlace ℚ, infiniteRead v (multiplier _ (archMap ℚ γ)).val = 1
      rw [hmult1]
      simp
    rw [this, one_mul]
  unfold archLift
  simp only [hrm]
  split_ifs with hpos
  · let M := atPlace (infiniteRead v₀) (archMap ℚ γ)
    let P := movingFrame a v₀
    have hMP : movingFrame (archMap ℚ γ * a) v₀ = M * P := by
      rw [movingFrame, atPlace_mul, Matrix.mul_assoc]; rfl
    have hP_unit : IsUnit (bottom P).det := bottom_isUnit_det hv₀ a
    have hMP_unit : IsUnit (bottom (M * P)).det := by
      rw [← hMP]; exact bottom_isUnit_det hv₀ (archMap ℚ γ * a)
    have hZ_mem : siegelCoord P ∈ SiegelHalf := siegelCoord_mem_siegelHalf hv₀ a hpos
    have hcoord : siegelCoord (M * P) = siegelAct M (siegelCoord P) :=
      siegelCoord_four_mul M P hP_unit hMP_unit
    have hbot : bottom (M * P) = (blockC M * siegelCoord P + blockD M) * bottom P :=
      bottom_four_mul_of_isUnit M P hP_unit
    have hCD_ne : (blockC M * siegelCoord P + blockD M).det ≠ 0 := by
      rw [hbot, Matrix.det_mul] at hMP_unit
      exact (isUnit_of_mul_isUnit_left hMP_unit).ne_zero
    rw [hnm, hMP, hcoord, hF_mod γ hγ (siegelCoord P) hZ_mem, hbot, Matrix.det_mul,
      mul_inv, mul_pow]
    have hcancel : (blockC M * siegelCoord P + blockD M).det⁻¹ ^ 2 *
        (blockC M * siegelCoord P + blockD M).det ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hCD_ne, one_pow]
    calc normMultiplier ℚ a ^ 3 *
          ((blockC M * siegelCoord P + blockD M).det⁻¹ ^ 2 * (bottom P).det⁻¹ ^ 2) *
          ((blockC M * siegelCoord P + blockD M).det ^ 2 * F (siegelCoord P))
        = normMultiplier ℚ a ^ 3 * (bottom P).det⁻¹ ^ 2 *
            ((blockC M * siegelCoord P + blockD M).det⁻¹ ^ 2 *
              (blockC M * siegelCoord P + blockD M).det ^ 2) * F (siegelCoord P) := by ring
      _ = normMultiplier ℚ a ^ 3 * (bottom P).det⁻¹ ^ 2 * F (siegelCoord P) := by
            rw [hcancel, mul_one]
  · rfl

/-- Right-homogeneity of `archLift F`: `f (point a)` depends ONLY on `framed a` and obeys the
exact weight-`(2, 2)` transformation law `(m^3 / ∏ v, (D v).det^2)`. -/
theorem archLift_homog (F : Plane → ℂ) (a₁ a₂ : Arch ℚ)
    (D : InfinitePlace ℚ → Plane) (m : ℂ)
    (hD : ∀ v, movingFrame a₂ v = movingFrame a₁ v * D v)
    (hm : normMultiplier ℚ a₂ = normMultiplier ℚ a₁ * m) :
    archLift F a₂ = (m ^ 3 / (∏ v : InfinitePlace ℚ, (D v).det ^ 2)) * archLift F a₁ := by
  let v₀ : InfinitePlace ℚ := default
  have hv₀ : v₀.IsReal := rat_infinitePlace_isReal v₀
  have hP₁ : IsUnit (bottom (movingFrame a₁ v₀)).det := bottom_isUnit_det hv₀ a₁
  have hP₂ : IsUnit (bottom (movingFrame a₂ v₀)).det := bottom_isUnit_det hv₀ a₂
  have hD_unit : IsUnit (D v₀).det := by
    rw [hD v₀, bottom_mul_plane, Matrix.det_mul] at hP₂
    exact isUnit_of_mul_isUnit_right hP₂
  have hcoord : siegelCoord (movingFrame a₂ v₀) = siegelCoord (movingFrame a₁ v₀) := by
    rw [hD v₀]
    exact siegelCoord_right_mul _ _ hP₁ hD_unit
  have hsign : (0 < realMultiplier hv₀ a₂) ↔ (0 < realMultiplier hv₀ a₁) := by
    rw [realMultiplier_pos_iff hv₀ a₂, realMultiplier_pos_iff hv₀ a₁, hcoord]
  have hprod : (∏ v : InfinitePlace ℚ, (D v).det ^ 2) = (D v₀).det ^ 2 := by
    rw [Finset.prod_eq_single v₀]
    · intro v _ hv; exact absurd (Subsingleton.elim v v₀) hv
    · intro h; exact absurd (Finset.mem_univ v₀) h
  unfold archLift
  simp only [hsign]
  split_ifs with hpos
  · rw [hm, mul_pow, hcoord, hD v₀, bottom_mul_plane, Matrix.det_mul, mul_inv, mul_pow, hprod]
    rw [div_eq_mul_inv, inv_pow]
    ring
  · simp

/-- Raw adelic extension of `archLift F` on `Arch ℚ × FinitePart ℚ`, supported on `rationalSupport K`. -/
def rawLift (K : Subgroup (FinitePart ℚ)) (F : Plane → ℂ) (a : Arch ℚ) (b : FinitePart ℚ) : ℂ :=
  if hb : b ∈ rationalSupport K then
    archLift F ((archMap ℚ hb.choose)⁻¹ * a)
  else 0

theorem rawLift_indep (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z)
    (a : Arch ℚ) (γ : Rational ℚ) (k : FinitePart ℚ) (hk : k ∈ K) :
    rawLift K F a (finiteMap ℚ γ * k) = archLift F ((archMap ℚ γ)⁻¹ * a) := by
  have hb : finiteMap ℚ γ * k ∈ rationalSupport K := ⟨γ, k, hk, rfl⟩
  unfold rawLift
  rw [dif_pos hb]
  obtain ⟨k', hk', heq⟩ := hb.choose_spec
  let δ : Rational ℚ := hb.choose⁻¹ * γ
  have hδK : finiteMap ℚ δ ∈ K := by
    have : finiteMap ℚ δ = k' * k⁻¹ := by
      dsimp only [δ]
      rw [map_mul, map_inv]
      have h1 := congrArg (fun x => (finiteMap ℚ hb.choose)⁻¹ * x * k⁻¹) heq
      simpa [mul_assoc] using h1
    rw [this]
    exact K.mul_mem hk' (K.inv_mem hk)
  have harch : (archMap ℚ hb.choose)⁻¹ * a = archMap ℚ δ * ((archMap ℚ γ)⁻¹ * a) := by
    dsimp only [δ]
    rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rw [harch]
  exact archLift_left_invariance K hμ F hF_mod δ hδK _

theorem rawLift_homog (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z)
    (a₁ a₂ : Arch ℚ) (D : InfinitePlace ℚ → Plane) (m : ℂ)
    (hD : ∀ v, movingFrame a₂ v = movingFrame a₁ v * D v)
    (hm : normMultiplier ℚ a₂ = normMultiplier ℚ a₁ * m) (b : FinitePart ℚ) :
    rawLift K F a₂ b = (m ^ 3 / (∏ v : InfinitePlace ℚ, (D v).det ^ 2)) * rawLift K F a₁ b := by
  by_cases hb : b ∈ rationalSupport K
  · obtain ⟨γ, k, hk, rfl⟩ := hb
    rw [rawLift_indep K hμ F hF_mod a₂ γ k hk, rawLift_indep K hμ F hF_mod a₁ γ k hk]
    apply archLift_homog F _ _ D m
    · intro v
      have h1 : movingFrame ((archMap ℚ γ)⁻¹ * a₂) v =
          atPlace (infiniteRead v) (archMap ℚ γ)⁻¹ * movingFrame a₂ v := by
        rw [movingFrame, atPlace_mul, Matrix.mul_assoc]; rfl
      have h2 : movingFrame ((archMap ℚ γ)⁻¹ * a₁) v =
          atPlace (infiniteRead v) (archMap ℚ γ)⁻¹ * movingFrame a₁ v := by
        rw [movingFrame, atPlace_mul, Matrix.mul_assoc]; rfl
      rw [h1, h2, hD v, Matrix.mul_assoc]
    · rw [map_mul, map_mul, hm, mul_assoc]
  · unfold rawLift
    rw [dif_neg hb, dif_neg hb, mul_zero]

theorem rawLift_well (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z)
    (a₁ a₂ : Arch ℚ) (hfr : framed a₁ = framed a₂) (b : FinitePart ℚ) :
    rawLift K F a₁ b = rawLift K F a₂ b := by
  have h1 := rawLift_homog K hμ F hF_mod a₁ a₂ (fun _ => 1) 1
    (fun v => by rw [Matrix.mul_one]; exact (congrFun (congrArg Prod.fst hfr) v).symm)
    (by rw [mul_one]; exact (congrArg Prod.snd hfr).symm) b
  simpa using h1.symm

/-- Algebraic weight-`(2, 2)` section in `Betti.sections K` lifted from a classical weight-2
modular form `F`. -/
def classicalSection (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z) :
    sections K :=
  ⟨fun x b => rawLift K F x.property.choose b, by
    have hpt : ∀ (a : Arch ℚ) (b : FinitePart ℚ),
        rawLift K F (point a).property.choose b = rawLift K F a b := fun a b =>
      rawLift_well K hμ F hF_mod (point a).property.choose a (point a).property.choose_spec b
    refine ⟨?_, ?_, ?_⟩
    · intro γ a b
      dsimp only
      rw [hpt, hpt]
      by_cases hb : b ∈ rationalSupport K
      · obtain ⟨γ₀, k, hk, rfl⟩ := hb
        have hmul : finiteMap ℚ γ * (finiteMap ℚ γ₀ * k) = finiteMap ℚ (γ * γ₀) * k := by
          rw [map_mul, mul_assoc]
        rw [hmul, rawLift_indep K hμ F hF_mod _ (γ * γ₀) k hk,
          rawLift_indep K hμ F hF_mod _ γ₀ k hk]
        have : (archMap ℚ (γ * γ₀))⁻¹ * (archMap ℚ γ * a) = (archMap ℚ γ₀)⁻¹ * a := by
          rw [map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [this]
      · have hnb : finiteMap ℚ γ * b ∉ rationalSupport K := by
          rintro ⟨γ₁, k, hk, heq⟩
          apply hb
          refine ⟨γ⁻¹ * γ₁, k, hk, ?_⟩
          rw [map_mul, map_inv, mul_assoc, ← heq, inv_mul_cancel_left]
        unfold rawLift
        rw [dif_neg hnb, dif_neg hb]
    · intro x b k hk
      obtain ⟨_, a, rfl⟩ := x
      change rawLift K F (point a).property.choose (b * k) = rawLift K F (point a).property.choose b
      rw [hpt, hpt]
      by_cases hb : b ∈ rationalSupport K
      · obtain ⟨γ, k₀, hk₀, rfl⟩ := hb
        rw [mul_assoc, rawLift_indep K hμ F hF_mod a γ (k₀ * k) (K.mul_mem hk₀ hk),
          rawLift_indep K hμ F hF_mod a γ k₀ hk₀]
      · have hnb : b * k ∉ rationalSupport K := by
          rintro ⟨γ, k₁, hk₁, heq⟩
          apply hb
          refine ⟨γ, k₁ * k⁻¹, K.mul_mem hk₁ (K.inv_mem hk), ?_⟩
          rw [← mul_assoc, ← heq, mul_inv_cancel_right]
        unfold rawLift
        rw [dif_neg hnb, dif_neg hb]
    · intro x y D m hD hm b
      obtain ⟨_, a₁, rfl⟩ := x
      obtain ⟨_, a₂, rfl⟩ := y
      change rawLift K F (point a₂).property.choose b =
        _ * rawLift K F (point a₁).property.choose b
      rw [hpt, hpt]
      exact rawLift_homog K hμ F hF_mod a₁ a₂ D m hD hm b⟩

theorem classicalSection_apply (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z)
    (a : Arch ℚ) (b : FinitePart ℚ) :
    (classicalSection K hμ F hF_mod).val (point a) b = rawLift K F a b :=
  rawLift_well K hμ F hF_mod (point a).property.choose a (point a).property.choose_spec b

set_option maxHeartbeats 800000 in
/-- Holomorphy of `classicalSection` in `Betti.analyticSections K`. -/
theorem classicalSection_mem_analyticSections (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_an : ∀ Z ∈ SiegelHalf, AnalyticAt ℂ F Z)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z) :
    classicalSection K hμ F hF_mod ∈ analyticSections K := by
  intro b x
  obtain ⟨_, a, rfl⟩ := x
  let v₀ : InfinitePlace ℚ := default
  have hv₀ : v₀.IsReal := rat_infinitePlace_isReal v₀
  by_cases hb : b ∈ rationalSupport K
  · obtain ⟨γ, k, hk, rfl⟩ := hb
    let M := atPlace (infiniteRead v₀) (archMap ℚ γ)⁻¹
    let c_γ : ℂ := (normMultiplier ℚ (archMap ℚ γ)⁻¹) ^ 3
    let shiftP : (InfinitePlace ℚ → Frame) → Frame := fun P => M * P v₀
    have hshift_an : ∀ P₀, AnalyticAt ℂ shiftP P₀ := fun P₀ => by
      let L : (InfinitePlace ℚ → Frame) →L[ℂ] Frame :=
        { toFun := fun P => M * P v₀
          map_add' := fun P Q => Matrix.mul_add M (P v₀) (Q v₀)
          map_smul' := fun c P => Matrix.mul_smul M c (P v₀)
          cont := by
            change Continuous (fun P : InfinitePlace ℚ → Frame => M * P v₀)
            exact continuous_const.matrix_mul (continuous_apply v₀) }
      exact L.analyticAt P₀
    have hshift_eq : ∀ a' : Arch ℚ,
        shiftP (movingFrame a') = movingFrame ((archMap ℚ γ)⁻¹ * a') v₀ := fun a' => by
      dsimp only [shiftP, M]
      symm
      rw [movingFrame, atPlace_mul, Matrix.mul_assoc]
      rfl
    have hdet_ne : (bottom (shiftP (movingFrame a))).det ≠ 0 := by
      rw [hshift_eq a]
      exact bottom_det_ne_zero hv₀ ((archMap ℚ γ)⁻¹ * a)
    have hsc_an : AnalyticAt ℂ (fun P => siegelCoord (shiftP P)) (movingFrame a) :=
      AnalyticAt.comp (g := siegelCoord) (f := shiftP) (analyticAt_siegelCoord _ hdet_ne)
        (hshift_an (movingFrame a))
    have him_cont : ContinuousAt (fun P => (siegelCoord (shiftP P) 0 0).im) (movingFrame a) := by
      have hent : Continuous (fun Z : Plane => (Z 0 0).im) :=
        Complex.continuous_im.comp ((continuous_apply 0).comp (continuous_apply 0))
      exact hent.continuousAt.comp hsc_an.continuousAt
    by_cases hpos : 0 < realMultiplier hv₀ ((archMap ℚ γ)⁻¹ * a)
    · let g : (InfinitePlace ℚ → Frame) → ℂ := fun P =>
        c_γ * ((bottom (shiftP P)).det⁻¹ ^ 2) * F (siegelCoord (shiftP P))
      have hZ_mem : siegelCoord (shiftP (movingFrame a)) ∈ SiegelHalf := by
        rw [hshift_eq a]
        exact siegelCoord_mem_siegelHalf hv₀ _ hpos
      have hg_an : AnalyticAt ℂ g (movingFrame a) := by
        have h1 : AnalyticAt ℂ (fun P => (bottom (shiftP P)).det⁻¹ ^ 2) (movingFrame a) :=
          ((AnalyticAt.comp (g := fun Q : Frame => (bottom Q).det) (f := shiftP)
            (analyticAt_det_bottom _) (hshift_an (movingFrame a))).inv hdet_ne).pow 2
        have h2 : AnalyticAt ℂ (fun P => F (siegelCoord (shiftP P))) (movingFrame a) :=
          AnalyticAt.comp (g := F) (f := fun P => siegelCoord (shiftP P)) (hF_an _ hZ_mem) hsc_an
        exact (analyticAt_const.mul h1).mul h2
      have him_pos : 0 < (siegelCoord (shiftP (movingFrame a)) 0 0).im := by
        rw [hshift_eq a, ← realMultiplier_pos_iff hv₀]
        exact hpos
      have hev_pos : ∀ᶠ P in 𝓝 (movingFrame a), 0 < (siegelCoord (shiftP P) 0 0).im :=
        him_cont.eventually (lt_mem_nhds him_pos)
      refine ⟨g, hg_an, ?_⟩
      filter_upwards [hev_pos] with P hP y hy
      obtain ⟨_, a', rfl⟩ := y
      change (classicalSection K hμ F hF_mod).val (point a') (finiteMap ℚ γ * k) =
        (normMultiplier ℚ a') ^ 3 * g P
      have hy' : movingFrame a' = P := hy
      rw [classicalSection_apply, rawLift_indep K hμ F hF_mod a' γ k hk]
      have ha'_pos : 0 < realMultiplier hv₀ ((archMap ℚ γ)⁻¹ * a') := by
        rw [realMultiplier_pos_iff hv₀, ← hshift_eq a', hy']
        exact hP
      unfold archLift
      rw [if_pos ha'_pos, map_mul, mul_pow, ← hshift_eq a', hy']
      dsimp only [g, c_γ]
      ring
    · have hneg : realMultiplier hv₀ ((archMap ℚ γ)⁻¹ * a) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) (realMultiplier_ne_zero hv₀ _)
      have him_neg : (siegelCoord (shiftP (movingFrame a)) 0 0).im < 0 := by
        rw [hshift_eq a, ← realMultiplier_neg_iff hv₀]
        exact hneg
      have hev_neg : ∀ᶠ P in 𝓝 (movingFrame a), (siegelCoord (shiftP P) 0 0).im < 0 :=
        him_cont.eventually (gt_mem_nhds him_neg)
      refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [hev_neg] with P hP y hy
      obtain ⟨_, a', rfl⟩ := y
      change (classicalSection K hμ F hF_mod).val (point a') (finiteMap ℚ γ * k) =
        (normMultiplier ℚ a') ^ 3 * 0
      have hy' : movingFrame a' = P := hy
      rw [mul_zero, classicalSection_apply, rawLift_indep K hμ F hF_mod a' γ k hk]
      have ha'_not_pos : ¬ 0 < realMultiplier hv₀ ((archMap ℚ γ)⁻¹ * a') := by
        rw [realMultiplier_pos_iff hv₀, ← hshift_eq a', hy']
        exact not_lt.mpr hP.le
      unfold archLift
      rw [if_neg ha'_not_pos]
  · refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun P y _ => ?_⟩
    obtain ⟨_, a', rfl⟩ := y
    change (classicalSection K hμ F hF_mod).val (point a') b = (normMultiplier ℚ a') ^ 3 * 0
    rw [mul_zero, classicalSection_apply]
    unfold rawLift
    rw [dif_neg hb]

/-- **Exact Classical-to-Adelic Lift into `Betti.analyticSections K`**:
Lifts ANY holomorphic weight-2 Siegel modular form `F : Plane → ℂ` on `SiegelHalf` for
`Γ_K = { γ : Rational ℚ | finiteMap ℚ γ ∈ K }` directly to an actual element of
`Betti.analyticSections K`! -/
def classicalToAdelic (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_an : ∀ Z ∈ SiegelHalf, AnalyticAt ℂ F Z)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z) :
    analyticSections K :=
  ⟨classicalSection K hμ F hF_mod, classicalSection_mem_analyticSections K hμ F hF_an hF_mod⟩

/-- Exact evaluation of `classicalToAdelic` at `(1, 1)`: equals `F (i • I₂)`. -/
theorem classicalToAdelic_apply_one (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_an : ∀ Z ∈ SiegelHalf, AnalyticAt ℂ F Z)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z) :
    adelic K (classicalToAdelic K hμ F hF_an hF_mod).val (1, 1) = F (Complex.I • (1 : Plane)) := by
  let v₀ : InfinitePlace ℚ := default
  have hmf : movingFrame (1 : Arch ℚ) v₀ = basisFrame := by
    unfold movingFrame atPlace
    have h1 : ((standard (InfiniteAdeleRing ℚ) (1 : Arch ℚ)).val).map (infiniteRead v₀) = 1 := by
      rw [map_one, Units.val_one]
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [h1, Matrix.one_mul]
  have hcoord1 : siegelCoord (movingFrame (1 : Arch ℚ) v₀) = Complex.I • (1 : Plane) := by
    rw [hmf, siegelCoord]
    have ht : top basisFrame = Complex.I • (1 : Plane) := rfl
    have hb : bottom basisFrame = (1 : Plane) := rfl
    have hinv1 : (1 : Plane)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Plane))
    rw [ht, hb, hinv1, Matrix.mul_one]
  have hbot1 : (bottom (movingFrame (1 : Arch ℚ) v₀)).det = 1 := by
    rw [hmf]; exact Matrix.det_one
  change (classicalSection K hμ F hF_mod).val (point 1) 1 = _
  rw [classicalSection_apply]
  have h1mul : (1 : FinitePart ℚ) = finiteMap ℚ 1 * 1 := by simp
  rw [h1mul, rawLift_indep K hμ F hF_mod 1 1 1 K.one_mem]
  rw [map_one, inv_one, one_mul]
  unfold archLift
  rw [if_pos (by rw [realMultiplier_one]; exact zero_lt_one), map_one, one_pow, hbot1,
    inv_one, one_pow, mul_one, one_mul, hcoord1]

/-- Non-vanishing criterion for `classicalToAdelic`. -/
theorem classicalToAdelic_ne_zero (K : Subgroup (FinitePart ℚ))
    (hμ : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → multiplier ℚ γ = 1)
    (F : Plane → ℂ)
    (hF_an : ∀ Z ∈ SiegelHalf, AnalyticAt ℂ F Z)
    (hF_mod : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
      F (siegelAct (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) Z) =
        (blockC (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)) * Z +
          blockD (atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ))).det ^ 2 * F Z)
    (hne : F (Complex.I • (1 : Plane)) ≠ 0) :
    adelic K (classicalToAdelic K hμ F hF_an hF_mod).val ≠ 0 := by
  intro h0
  apply hne
  rw [← classicalToAdelic_apply_one K hμ F hF_an hF_mod, h0]
  rfl

#print axioms bottom_det_ne_zero
#print axioms siegelCoord_symm
#print axioms siegelCoord_im_formula
#print axioms siegelCoord_mem_siegelHalf
#print axioms congruenceLevel_four_multiplier_eq_one
#print axioms classicalToAdelic
#print axioms classicalToAdelic_apply_one
#print axioms classicalToAdelic_ne_zero

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
