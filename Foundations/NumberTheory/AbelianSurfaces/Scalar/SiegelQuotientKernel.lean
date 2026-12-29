import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaSection

/-!
# Section 94 Theta Constants & Weight-2 Quotient Kernel

Discharges the single-generator `thetaBase` (`O(4)`) obstruction via Section 94
(Lemma 94.1 & Theorem 94.2 of *Modularity of Abelian Surfaces*):

1. The four genus-2 theta constants `θ_{0,b}(Z) = θ(Z + diag(b₀, b₁))` (`b : Fin 2 → Fin 2`)
   and their fourth powers `B_b(Z) = θ_{0,b}(Z)⁴` are holomorphic (`AnalyticAt ℂ`) on all
   of `SiegelHalf` and weight-2 modular for `principalFour` (hence for every `K ≤ principalFour`).
2. **Lemma 94.1 (`exists_thetaConst0_ne_zero`):** For every `Z ∈ SiegelHalf`, there exists
   `b : Fin 2 → Fin 2` with `θ_{0,b}(Z) ≠ 0` (hence `B_b(Z) ≠ 0`).
3. **Theorem 94.2 (`QuotientKernel`):** For any subgroup `K ≤ principalFour` and any
   weight shift `w : ℕ` (e.g. `w = 2` using `B_b = θ_{0,b}⁴`, or `w = 4` using `B_b² = θ_{0,b}⁸`),
   the Koszul kernel
   `QuotientKernel K w = { G : (Fin 2 → Fin 2) → Plane → ℂ | each G_b is holomorphic weight-(2 + 2w) for K, B_{b₁}^w G_{b₂} = B_{b₂}^w G_{b₁} }`
   glues to ALL holomorphic weight-2 Siegel modular forms for `K` (`F = G_b / B_b^w`),
   and lifts every such form directly into `Betti.analyticSections K` via `classicalToAdelic`.
-/

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

open Matrix Complex Real Topology Filter NumberField Places
open scoped Matrix.Norms.Elementwise Classical

noncomputable section

/-! ### 1. The Four Shifted Theta Constants `θ_{0,b}` and Their Fourth Powers `B_b` -/

/-- Binary characteristic vector `b ∈ (Fin 2 → Fin 2)`. -/
abbrev HalfChar := Fin 2 → Fin 2

/-- Integral diagonal shift `diag(b₀, b₁) ∈ M₂(ℤ)` attached to `b : HalfChar`. -/
def diagShift (b : HalfChar) : IntegralPlane :=
  Matrix.diagonal ![(b 0).val, (b 1).val]

/-- Complex diagonal shift `diag(b₀, b₁) ∈ M₂(ℂ)`. -/
def diagShiftC (b : HalfChar) : Plane :=
  (diagShift b).map (Int.castRingHom ℂ)

/-- The four even theta constants `θ_{0,b}(Z) = θ(Z + diag(b₀, b₁))`. -/
def thetaConst0 (b : HalfChar) (Z : Plane) : ℂ :=
  siegelTheta (Z + diagShiftC b)

/-- Weight-2 fourth powers `B_b(Z) = θ_{0,b}(Z)⁴`. -/
def thetaBase4 (b : HalfChar) (Z : Plane) : ℂ :=
  siegelTheta4 (Z + diagShiftC b)

theorem diagShift_symm (b : HalfChar) : (diagShift b)ᵀ = diagShift b := by
  simp [diagShift]

theorem diagShiftC_symm (b : HalfChar) : (diagShiftC b)ᵀ = diagShiftC b := by
  change ((diagShift b)ᵀ).map (Int.castRingHom ℂ) = _
  rw [diagShift_symm]
  rfl

theorem add_diagShiftC_mem_siegelHalf (b : HalfChar) {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    Z + diagShiftC b ∈ SiegelHalf := by
  refine ⟨by rw [transpose_add, hZ.1, diagShiftC_symm], fun w hw => ?_⟩
  simpa only [Matrix.add_apply, Complex.add_im, diagShiftC, Matrix.map_apply, eq_intCast,
    Complex.intCast_im, add_zero] using hZ.2 w hw

/-- Multivariable holomorphy of `θ_{0,b}` on `SiegelHalf`. -/
theorem thetaConst0_analyticAt (b : HalfChar) {Z₀ : Plane} (hZ₀ : Z₀ ∈ SiegelHalf) :
    AnalyticAt ℂ (thetaConst0 b) Z₀ := by
  have hshift : AnalyticAt ℂ (fun Z : Plane => Z + diagShiftC b) Z₀ :=
    analyticAt_id.add analyticAt_const
  exact AnalyticAt.comp (g := siegelTheta) (f := fun Z => Z + diagShiftC b)
    (siegelTheta_analyticAt (add_diagShiftC_mem_siegelHalf b hZ₀)) hshift

/-- Multivariable holomorphy of `B_b = θ_{0,b}⁴` on `SiegelHalf`. -/
theorem thetaBase4_analyticAt (b : HalfChar) {Z₀ : Plane} (hZ₀ : Z₀ ∈ SiegelHalf) :
    AnalyticAt ℂ (thetaBase4 b) Z₀ :=
  (thetaConst0_analyticAt b hZ₀).pow 4

/-- Exact weight-2 modularity of `B_b = θ_{0,b}⁴` under `principalFour` (`Γ(4)`),
with the SAME automorphy factor `det(C Z + D)^2` for all `b : HalfChar`! -/
theorem principalFour_thetaBase4 (b : HalfChar) {γ : Rational ℚ}
    (h : finiteMap ℚ γ ∈ principalFour) (Z : Plane) (hZ : Z ∈ SiegelHalf) :
    let M := atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)
    thetaBase4 b (siegelAct M Z) =
      (blockC M * Z + blockD M).det ^ 2 * thetaBase4 b Z := by
  intro M
  obtain ⟨X, hsym, _, hatInf⟩ := principalFour_symplectic h
  let U : Four ℤ := 1 + (4 : ℤ) • X
  have hM : M = U.map (Int.castRingHom ℂ) := (hatInf default).symm
  let D := diagShift b
  let T : Four ℤ := fromBlocks 1 D 0 1
  let Tinv : Four ℤ := fromBlocks 1 (-D) 0 1
  have hT_inv : T * Tinv = 1 := by
    simp [T, Tinv, fromBlocks_multiply, fromBlocks_one]
  have hTinv_T : Tinv * T = 1 := by
    simp [T, Tinv, fromBlocks_multiply, fromBlocks_one]
  have hT_sym : T ∈ symplecticGroup (Fin 2) ℤ := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [D, diagShift_symm]
  have hTinv_sym : Tinv ∈ symplecticGroup (Fin 2) ℤ := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [D, diagShift_symm]
  let U' : Four ℤ := T * U * Tinv
  have hU'_sym : U'ᵀ * Matrix.J (Fin 2) ℤ * U' = Matrix.J (Fin 2) ℤ := by
    have hU_mem : U ∈ symplecticGroup (Fin 2) ℤ := SymplecticGroup.mem_iff'.mpr hsym
    have hU'_mem : U' ∈ symplecticGroup (Fin 2) ℤ :=
      (symplecticGroup (Fin 2) ℤ).mul_mem ((symplecticGroup (Fin 2) ℤ).mul_mem hT_sym hU_mem) hTinv_sym
    exact SymplecticGroup.mem_iff'.mp hU'_mem
  have hU'_bin : ThetaDescent.binary U' = 1 := by
    have hU'_eq : U' = 1 + (4 : ℤ) • (T * X * Tinv) := by
      dsimp only [U', U]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hT_inv,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [ThetaDescent.binary, hU'_eq]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast,
      Int.cast_add, Int.cast_mul]
    by_cases eq : i = j <;> simp [Matrix.one_apply, eq, show (4 : ZMod 2) = 0 by decide]
  have hU'_act : ThetaDescent.lift U' ∈ thetaActions :=
    ThetaDescent.principal_two U' hU'_sym hU'_bin
  let M' : Four ℂ := ThetaDescent.lift U'
  have hZ' : Z + diagShiftC b ∈ SiegelHalf := add_diagShiftC_mem_siegelHalf b hZ
  have hform := thetaAction_formula hU'_act hZ'
  -- Compute `M' = TC * M * TCinv` where `TC = fromBlocks 1 (diagShiftC b) 0 1`!
  let TC : Four ℂ := fromBlocks 1 (diagShiftC b) 0 1
  let TCinv : Four ℂ := fromBlocks 1 (-(diagShiftC b)) 0 1
  have hM'_eq : M' = TC * M * TCinv := by
    dsimp only [M', ThetaDescent.lift, U']
    rw [Matrix.map_mul, Matrix.map_mul, ← hM]
    congr 1
    · congr 1
      simp only [TC, T, diagShiftC, D, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _)]
    · simp only [TCinv, Tinv, diagShiftC, D, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _)]
      congr 1
      ext i j; simp
  -- Verify blocks of `M'`: `blockC M' = blockC M`, `blockD M' = -blockC M * diagShiftC b + blockD M`,
  -- `blockA M' = blockA M + diagShiftC b * blockC M`, `blockB M' = ...`!
  have hM_blk : M = fromBlocks (blockA M) (blockB M) (blockC M) (blockD M) := by
    ext i j; cases i <;> cases j <;> rfl
  have hM'_blk : M' = fromBlocks
      (blockA M + diagShiftC b * blockC M)
      (-(blockA M + diagShiftC b * blockC M) * diagShiftC b + (blockB M + diagShiftC b * blockD M))
      (blockC M)
      (-blockC M * diagShiftC b + blockD M) := by
    rw [hM'_eq, hM_blk]
    simp only [TC, TCinv, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    congr 1 <;> abel
  have hCD : blockC M' * (Z + diagShiftC b) + blockD M' = blockC M * Z + blockD M := by
    have hc : blockC M' = blockC M := by rw [hM'_blk]; rfl
    have hd : blockD M' = -blockC M * diagShiftC b + blockD M := by rw [hM'_blk]; rfl
    rw [hc, hd, Matrix.mul_add, Matrix.neg_mul]
    abel
  have hAB : blockA M' * (Z + diagShiftC b) + blockB M' =
      (blockA M * Z + blockB M) + diagShiftC b * (blockC M * Z + blockD M) := by
    have ha : blockA M' = blockA M + diagShiftC b * blockC M := by rw [hM'_blk]; rfl
    have hb : blockB M' = -(blockA M + diagShiftC b * blockC M) * diagShiftC b +
        (blockB M + diagShiftC b * blockD M) := by rw [hM'_blk]; rfl
    rw [ha, hb]
    noncomm_ring
  have hact_eq : siegelAct M' (Z + diagShiftC b) = siegelAct M Z + diagShiftC b := by
    unfold siegelAct
    rw [hAB, hCD, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hCD ▸ hform.1),
      Matrix.mul_one]
  have hres := hform.2.2
  rw [hact_eq, hCD] at hres
  exact hres

/-! ### 2. Lemma 94.1: The Four Theta Constants Have No Common Zero on `SiegelHalf` -/

/-- Two-variable genus-2 theta function `θ(Z, z) = ∑_{n ∈ ℤ²} exp(πi nᵀ Z n + 2πi nᵀ z)`. -/
def thetaTwoTerm (Z : Plane) (z : Fin 2 → ℂ) (n : Fin 2 → ℤ) : ℂ :=
  siegelThetaTerm Z n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((n 0 : ℂ) * z 0 + (n 1 : ℂ) * z 1))

def thetaTwo (Z : Plane) (z : Fin 2 → ℂ) : ℂ :=
  ∑' n : Fin 2 → ℤ, thetaTwoTerm Z z n

/-- Shifted theta series `θ_{a, 0}(4Z, 2z) = ∑_{u ∈ ℤ²} exp(πi (2u + a)ᵀ Z (2u + a) + 2πi (2u + a)ᵀ z)`. -/
def thetaShiftTerm (a : HalfChar) (Z : Plane) (z : Fin 2 → ℂ) (u : Fin 2 → ℤ) : ℂ :=
  let v : Fin 2 → ℤ := fun i => 2 * u i + (a i).val
  siegelThetaTerm Z v * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((v 0 : ℂ) * z 0 + (v 1 : ℂ) * z 1))

def thetaShift (a : HalfChar) (Z : Plane) (z : Fin 2 → ℂ) : ℂ :=
  ∑' u : Fin 2 → ℤ, thetaShiftTerm a Z z u

/-- Scaling `c • Z` stays in `SiegelHalf` for positive real `c`. -/
theorem smul_mem_siegelHalf {c : ℝ} (hc : 0 < c) {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    (c : ℂ) • Z ∈ SiegelHalf := by
  refine ⟨by rw [transpose_smul, hZ.1], fun w hw => ?_⟩
  have h1 : (∑ i : Fin 2, ∑ j : Fin 2, w i * (((c : ℂ) • Z) i j).im * w j) =
      c * (∑ i : Fin 2, ∑ j : Fin 2, w i * (Z i j).im * w j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  exact mul_pos hc (hZ.2 w hw)

theorem norm_exp_two_pi_I_real (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

theorem thetaTwo_summable_norm_real {Z : Plane} (hZ : Z ∈ SiegelHalf) (x : Fin 2 → ℝ) :
    Summable (fun n : Fin 2 → ℤ => ‖thetaTwoTerm Z (fun i => (x i : ℂ)) n‖) := by
  have heq : (fun n : Fin 2 → ℤ => ‖thetaTwoTerm Z (fun i => (x i : ℂ)) n‖) =
      (fun n : Fin 2 → ℤ => ‖siegelThetaTerm Z n‖) := by
    funext n
    unfold thetaTwoTerm
    rw [norm_mul]
    have hr : ((n 0 : ℂ) * (x 0 : ℂ) + (n 1 : ℂ) * (x 1 : ℂ)) =
        (((n 0 : ℝ) * x 0 + (n 1 : ℝ) * x 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hr, norm_exp_two_pi_I_real, mul_one]
  rw [heq]
  exact siegelTheta_summable_norm hZ

theorem thetaShift_summable_norm_real (a : HalfChar) {Z : Plane} (hZ : Z ∈ SiegelHalf)
    (x : Fin 2 → ℝ) :
    Summable (fun u : Fin 2 → ℤ => ‖thetaShiftTerm a Z (fun i => (x i : ℂ)) u‖) := by
  let emb : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun u i => 2 * u i + (a i).val
  have hinj : Function.Injective emb := by
    intro u₁ u₂ h
    funext i
    have hi := congrFun h i
    dsimp only [emb] at hi
    omega
  exact (thetaTwo_summable_norm_real hZ x).comp_injective hinj

/-- Parity identity: `exp(π i m²) = exp(π i m)` for every integer `m`. -/
private theorem exp_pi_I_sq_eq (m : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((m : ℂ) ^ 2)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ)) := by
  have hev : Even (m * m - m) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨2 * k * k - k, by ring⟩
    · refine ⟨2 * k * k + k, by ring⟩
  obtain ⟨r, hr⟩ := hev
  have hdiff : (Real.pi : ℂ) * Complex.I * ((m : ℂ) ^ 2) =
      (Real.pi : ℂ) * Complex.I * (m : ℂ) + (r : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : ((m * m - m : ℤ) : ℂ) = ((r + r : ℤ) : ℂ) := by exact_mod_cast hr
    push_cast at hcast
    linear_combination (Real.pi : ℂ) * Complex.I * hcast
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Sign expansion of `θ_{0,b}(Z)` as a signed genus-2 theta series. -/
theorem thetaConst0_eq_tsum (b : HalfChar) (Z : Plane) :
    thetaConst0 b Z =
      ∑' n : Fin 2 → ℤ,
        ((-1 : ℂ) ^ ((b 0).val * n 0 + (b 1).val * n 1)) * siegelThetaTerm Z n := by
  unfold thetaConst0 siegelTheta
  refine tsum_congr fun n => ?_
  unfold siegelThetaTerm
  rw [quadForm_add, mul_add, Complex.exp_add, mul_comm]
  congr 1
  have hq : quadForm (diagShiftC b) n =
      ((b 0).val : ℂ) * (n 0 : ℂ) ^ 2 + ((b 1).val : ℂ) * (n 1 : ℂ) ^ 2 := by
    simp [quadForm, diagShiftC, diagShift, Fin.sum_univ_two]
    ring
  rw [hq, mul_add, Complex.exp_add]
  have hterm' (k : Fin 2) (m : ℤ) :
      Complex.exp ((Real.pi : ℂ) * Complex.I * (((k : ℕ) : ℂ) * (m : ℂ) ^ 2)) =
        (-1 : ℂ) ^ (((k : ℕ) : ℤ) * m) := by
    fin_cases k
    · simp
    · simp only [Nat.cast_one, one_mul]
      rw [exp_pi_I_sq_eq]
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : (Real.pi : ℂ) * Complex.I * ((r + r : ℤ) : ℂ) =
            (r : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [h1, Complex.exp_int_mul_two_pi_mul_I]
        rw [show (r + r : ℤ) = 2 * r by ring, _root_.zpow_mul]
        norm_num
      · have h1 : (Real.pi : ℂ) * Complex.I * ((2 * r + 1 : ℤ) : ℂ) =
            (r : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul]
        norm_num
  rw [hterm' (b 0) (n 0), hterm' (b 1) (n 1), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Fourier inversion on `(Fin 2 → Fin 2)`: expresses `4 * θ_{a, 0}(4Z, 0)` as a linear combination
of the four theta constants `θ_{0,b}(Z)`! -/
theorem four_mul_thetaShift_eq_sum (a : HalfChar) {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    (4 : ℂ) * thetaShift a Z 0 =
      ∑ b : HalfChar,
        ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) * thetaConst0 b Z := by
  have hsum_b (b : HalfChar) : Summable (fun n : Fin 2 → ℤ =>
      ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) *
      (((-1 : ℂ) ^ (((b 0).val : ℤ) * n 0 + ((b 1).val : ℤ) * n 1)) * siegelThetaTerm Z n)) := by
    apply Summable.of_norm
    have hnorm : (fun n : Fin 2 → ℤ =>
        ‖((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) *
        (((-1 : ℂ) ^ (((b 0).val : ℤ) * n 0 + ((b 1).val : ℤ) * n 1)) * siegelThetaTerm Z n)‖) =
        fun n => ‖siegelThetaTerm Z n‖ := by
      funext n
      simp [norm_pow, norm_zpow]
    rw [hnorm]
    exact siegelTheta_summable_norm hZ
  have hrhs : (∑ b : HalfChar,
      ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) * thetaConst0 b Z) =
      ∑' n : Fin 2 → ℤ,
        (∑ b : HalfChar,
          ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) *
          ((-1 : ℂ) ^ (((b 0).val : ℤ) * n 0 + ((b 1).val : ℤ) * n 1))) * siegelThetaTerm Z n := by
    have h1 : ∀ b : HalfChar,
        ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) * thetaConst0 b Z =
        ∑' n : Fin 2 → ℤ,
          ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) *
          (((-1 : ℂ) ^ (((b 0).val : ℤ) * n 0 + ((b 1).val : ℤ) * n 1)) * siegelThetaTerm Z n) := by
      intro b
      rw [thetaConst0_eq_tsum, ← tsum_mul_left]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun b _ => hsum_b b)]
    refine tsum_congr fun n => ?_
    simp only [Finset.sum_mul, mul_assoc]
  rw [hrhs]
  -- Evaluate the finite character sum over `b : HalfChar`: equals `4` iff `n ≡ a (mod 2)`, else `0`!
  have hchar (n : Fin 2 → ℤ) :
      (∑ b : HalfChar,
        ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) *
        ((-1 : ℂ) ^ (((b 0).val : ℤ) * n 0 + ((b 1).val : ℤ) * n 1))) =
      if Even (n 0 - (a 0).val) ∧ Even (n 1 - (a 1).val) then (4 : ℂ) else 0 := by
    have hsum_split :
        (∑ b : HalfChar,
          ((-1 : ℂ) ^ ((a 0).val * (b 0).val + (a 1).val * (b 1).val)) *
          ((-1 : ℂ) ^ (((b 0).val : ℤ) * n 0 + ((b 1).val : ℤ) * n 1))) =
        (1 + (-1 : ℂ) ^ ((a 0).val + n 0)) * (1 + (-1 : ℂ) ^ ((a 1).val + n 1)) := by
      let e := (finTwoArrowEquiv (Fin 2)).symm
      rw [← e.sum_comp]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [e, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
        pow_zero, zpow_zero, Nat.cast_zero, Nat.cast_one]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have hnat (k : ℕ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k : ℤ) := (zpow_natCast (-1 : ℂ) k).symm
      rw [hnat, hnat, hnat, Nat.cast_add, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring
    rw [hsum_split]
    have hpar (k : Fin 2) (m : ℤ) :
        (1 + (-1 : ℂ) ^ (((k : ℕ) : ℤ) + m)) = if Even (m - (k : ℕ)) then 2 else 0 := by
      have hev_iff : Even (((k : ℕ) : ℤ) + m) ↔ Even (m - (k : ℕ)) := by
        constructor <;> rintro ⟨r, hr⟩
        · exact ⟨r - (k : ℕ), by omega⟩
        · exact ⟨r + (k : ℕ), by omega⟩
      split_ifs with h
      · obtain ⟨r, hr⟩ := hev_iff.mpr h
        rw [hr, show r + r = 2 * r by ring, _root_.zpow_mul]
        norm_num
      · have hodd : Odd (((k : ℕ) : ℤ) + m) :=
          Int.not_even_iff_odd.mp (fun he => h (hev_iff.mp he))
        obtain ⟨r, hr⟩ := hodd
        rw [hr, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul]
        norm_num
    rw [hpar (a 0) (n 0), hpar (a 1) (n 1)]
    by_cases h0 : Even (n 0 - (a 0).val) <;> by_cases h1 : Even (n 1 - (a 1).val) <;>
      simp [h0, h1] <;> norm_num
  simp_rw [hchar]
  -- Now match the filtered `tsum` over `n ≡ a (mod 2)` with `4 * ∑' u, thetaShiftTerm a Z 0 u`!
  let emb : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun u i => 2 * u i + (a i).val
  have hinj : Function.Injective emb := by
    intro u₁ u₂ h; funext i; have hi := congrFun h i; dsimp only [emb] at hi; omega
  have hrange (n : Fin 2 → ℤ) :
      (n ∈ Set.range emb) ↔ (Even (n 0 - (a 0).val) ∧ Even (n 1 - (a 1).val)) := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨u 0, by dsimp [emb]; ring⟩, ⟨u 1, by dsimp [emb]; ring⟩⟩
    · rintro ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩⟩
      refine ⟨![u0, u1], ?_⟩
      funext i; fin_cases i
      · dsimp [emb]; omega
      · dsimp [emb]; omega
  unfold thetaShift
  rw [← tsum_mul_left]
  have hlhs : (∑' u : Fin 2 → ℤ, (4 : ℂ) * thetaShiftTerm a Z 0 u) =
      ∑' u : Fin 2 → ℤ, (4 : ℂ) * siegelThetaTerm Z (emb u) := by
    refine tsum_congr fun u => ?_
    simp [thetaShiftTerm, emb]
  rw [hlhs]
  have hfilt : (∑' n : Fin 2 → ℤ,
      (if Even (n 0 - (a 0).val) ∧ Even (n 1 - (a 1).val) then (4 : ℂ) else 0) * siegelThetaTerm Z n) =
      ∑' n : Fin 2 → ℤ, Set.indicator (Set.range emb) (fun n => (4 : ℂ) * siegelThetaTerm Z n) n := by
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ Set.range emb
    · rw [Set.indicator_of_mem hn, if_pos ((hrange n).mp hn)]
    · rw [Set.indicator_of_notMem hn, if_neg (mt (hrange n).mpr hn), zero_mul]
  rw [hfilt, ← tsum_subtype (Set.range emb) (fun n => (4 : ℂ) * siegelThetaTerm Z n),
    tsum_range (fun n => (4 : ℂ) * siegelThetaTerm Z n) hinj]

/-- Elementary quadratic-form duplication identity used in Lemma 94.1. -/
private theorem quad_duplication (Z : Plane) (hsym : Zᵀ = Z) (a : HalfChar)
    (u v : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    let n : Fin 2 → ℤ := fun i => u i + v i + (a i).val
    let m : Fin 2 → ℤ := fun i => u i - v i
    let p : Fin 2 → ℤ := fun i => 2 * u i + (a i).val
    let q : Fin 2 → ℤ := fun i => 2 * v i + (a i).val
    (Real.pi : ℂ) * Complex.I * quadForm ((2 : ℂ) • Z) n +
      (Real.pi : ℂ) * Complex.I * quadForm ((2 : ℂ) • Z) m +
      (2 * (Real.pi : ℂ) * Complex.I * ((n 0 : ℂ) * (x 0 : ℂ) + (n 1 : ℂ) * (x 1 : ℂ)) +
       2 * (Real.pi : ℂ) * Complex.I * ((m 0 : ℂ) * (x 0 : ℂ) + (m 1 : ℂ) * (x 1 : ℂ))) =
    (Real.pi : ℂ) * Complex.I * quadForm Z p +
      (Real.pi : ℂ) * Complex.I * quadForm Z q +
      (2 * (Real.pi : ℂ) * Complex.I * ((p 0 : ℂ) * (x 0 : ℂ) + (p 1 : ℂ) * (x 1 : ℂ)) +
       2 * (Real.pi : ℂ) * Complex.I * ((q 0 : ℂ) * 0 + (q 1 : ℂ) * 0)) := by
  intro n m p q
  have hZ10 : Z 1 0 = Z 0 1 := congrFun (congrFun hsym 0) 1
  simp only [quadForm, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, hZ10, n, m, p, q]
  push_cast
  ring

/-- Exact duplication identity from Lemma 94.1 (p. 850):
`θ(2Z, x)² = ∑_{a ∈ (ℤ/2)²} θ_{a, 0}(4Z, 2x) · θ_{a, 0}(4Z, 0)` for real `x : Fin 2 → ℝ`! -/
theorem thetaTwo_sq_eq_sum_thetaShift {Z : Plane} (hZ : Z ∈ SiegelHalf) (x : Fin 2 → ℝ) :
    thetaTwo ((2 : ℂ) • Z) (fun i => (x i : ℂ)) ^ 2 =
      ∑ a : HalfChar,
        thetaShift a Z (fun i => (x i : ℂ)) * thetaShift a Z 0 := by
  have h2Z : (2 : ℂ) • Z ∈ SiegelHalf := by
    simpa using smul_mem_siegelHalf (show (0 : ℝ) < 2 by norm_num) hZ
  have hsum2 : Summable (fun n : Fin 2 → ℤ => thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) n) :=
    (thetaTwo_summable_norm_real h2Z x).of_norm
  have hsum2_norm : Summable (fun n : Fin 2 → ℤ => ‖thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) n‖) :=
    thetaTwo_summable_norm_real h2Z x
  have hprod_norm : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      ‖thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) p.1 *
       thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) p.2‖) := by
    simp_rw [norm_mul]
    exact hsum2_norm.mul_of_nonneg hsum2_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) p.1 *
      thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) p.2) :=
    hprod_norm.of_norm
  have hlhs : thetaTwo ((2 : ℂ) • Z) (fun i => (x i : ℂ)) ^ 2 =
      ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
        thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) p.1 *
        thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) p.2 := by
    rw [sq, thetaTwo, Summable.tsum_mul_tsum hsum2 hsum2 hprod]
  rw [hlhs]
  -- Explicit bijection `e : (HalfChar × ((Fin 2 → ℤ) × (Fin 2 → ℤ))) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ)`:
  -- `(a, u, v) ↦ (u + v + a, u - v)`!
  let e : HalfChar × ((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    { toFun := fun ⟨a, u, v⟩ => (fun i => u i + v i + (a i).val, fun i => u i - v i)
      invFun := fun ⟨n, m⟩ =>
        let a : HalfChar := fun i => ⟨((n i + m i) % 2).toNat, by omega⟩
        let u : Fin 2 → ℤ := fun i => (n i + m i - (a i).val) / 2
        let v : Fin 2 → ℤ := fun i => (n i - m i - (a i).val) / 2
        (a, u, v)
      left_inv := by
        rintro ⟨a, u, v⟩
        have hmod (i : Fin 2) : ((u i + v i + (a i).val + (u i - v i)) % 2).toNat = (a i).val := by
          have hlt : (a i).val < 2 := (a i).isLt
          have hsum : u i + v i + (a i).val + (u i - v i) = 2 * u i + (a i).val := by ring
          rw [hsum]; omega
        ext i
        · exact hmod i
        · dsimp only
          have hm := hmod i
          omega
        · dsimp only
          have hm := hmod i
          omega
      right_inv := by
        rintro ⟨n, m⟩
        ext i <;> dsimp only <;> omega }
  rw [← e.tsum_eq]
  have hpull : Summable (fun q : HalfChar × ((Fin 2 → ℤ) × (Fin 2 → ℤ)) =>
      thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) (e q).1 *
      thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) (e q).2) :=
    hprod.comp_injective e.injective
  rw [hpull.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsu1 : Summable (fun u => thetaShiftTerm a Z (fun i => (x i : ℂ)) u) :=
    (thetaShift_summable_norm_real a hZ x).of_norm
  have hsu2 : Summable (fun v => thetaShiftTerm a Z 0 v) := by
    have h0 : (0 : Fin 2 → ℂ) = fun i => ((0 : ℝ) : ℂ) := by funext i; simp
    rw [h0]
    exact (thetaShift_summable_norm_real a hZ 0).of_norm
  have hterm_eq (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
      thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) (e (a, p)).1 *
      thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) (e (a, p)).2 =
      thetaShiftTerm a Z (fun i => (x i : ℂ)) p.1 * thetaShiftTerm a Z 0 p.2 := by
    rcases p with ⟨u, v⟩
    unfold thetaTwoTerm thetaShiftTerm siegelThetaTerm
    dsimp only [e]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    exact congrArg Complex.exp (quad_duplication Z hZ.1 a u v x)
  have hprod_uv : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      thetaShiftTerm a Z (fun i => (x i : ℂ)) p.1 * thetaShiftTerm a Z 0 p.2) := by
    have h1 : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) (e (a, p)).1 *
        thetaTwoTerm ((2 : ℂ) • Z) (fun i => (x i : ℂ)) (e (a, p)).2) :=
      hpull.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
    exact (funext hterm_eq) ▸ h1
  rw [tsum_congr hterm_eq]
  exact (Summable.tsum_mul_tsum hsu1 hsu2 hprod_uv).symm

/-- Finite geometric character orthogonality on `Fin N`. -/
private theorem sum_exp_fin_eq (N : ℕ) (hN : 0 < N) (m : ℤ) :
    (∑ k : Fin N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * ((k : ℕ) : ℂ) / (N : ℂ)))) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ))
  have hpow (k : Fin N) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * ((k : ℕ) : ℂ) / (N : ℂ))) =
        ω ^ (k : ℕ) := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((N * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hmul : (m : ℂ) = (N : ℂ) * (q : ℂ) := by
        have h' : (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (N : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (N : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by ring
        have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI h'
        exact (div_eq_iff hN0).mp hdiv |>.trans (mul_comm _ _)
      have hint : m = (N : ℤ) * q := by exact_mod_cast hmul
      exact hdvd ⟨q, hint⟩
    have hωN : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ k : Fin N, ω ^ (k : ℕ)) * (ω - 1) = ω ^ N - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k), geom_sum_mul]
    rw [hωN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- Non-vanishing of `θ(2Z, x)` as a function of real `x : Fin 2 → ℝ` for every `Z ∈ SiegelHalf`!
Proved completely elementarily by averaging over `N`-torsion points `(k₀/N, k₁/N)` and taking
`N` large so the `m = 0` term dominates! -/
theorem exists_thetaTwo_ne_zero {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    ∃ x : Fin 2 → ℝ, thetaTwo ((2 : ℂ) • Z) (fun i => (x i : ℂ)) ≠ 0 := by
  have h2Z : (2 : ℂ) • Z ∈ SiegelHalf := by
    simpa using smul_mem_siegelHalf (show (0 : ℝ) < 2 by norm_num) hZ
  obtain ⟨c, hc, hlow⟩ := siegelHalf_eigen_lower hZ
  have hdom : Summable (fun m : Fin 2 → ℤ => Real.exp (-(Real.pi * c) * intNormSq m)) :=
    summable_exp_neg_intNormSq (mul_pos Real.pi_pos hc)
  let C : ℝ := ∑' m : Fin 2 → ℤ, Real.exp (-(Real.pi * c) * intNormSq m)
  -- Pick `N ≥ 1` large enough that `exp (-π * c * (2 * N² - 1)) * C < 1`.
  have hexN : ∃ N : ℕ, 0 < N ∧ Real.exp (-(Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) * C < 1 := by
    have hC0 : 0 ≤ C := tsum_nonneg fun _ => (Real.exp_pos _).le
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (C + 1) / (Real.pi * c) + 1)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      subst hN0
      have hlog : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
      have hdiv : 0 ≤ Real.log (C + 1) / (Real.pi * c) := div_nonneg hlog (mul_pos Real.pi_pos hc).le
      simp at hN
      linarith
    refine ⟨N, hNpos, ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hsq_ge : (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 - 1 := by nlinarith
    have harg : Real.log (C + 1) < (Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1) := by
      have h1 : Real.log (C + 1) / (Real.pi * c) < (N : ℝ) := by linarith
      have h2 := (div_lt_iff₀ (mul_pos Real.pi_pos hc)).mp h1
      nlinarith [mul_pos Real.pi_pos hc]
    have hexp : C + 1 < Real.exp ((Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) := by
      rw [← Real.exp_log (show 0 < C + 1 by linarith)]
      exact Real.exp_lt_exp.mpr harg
    rw [show -(Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1) = -((Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) by ring,
      Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith
  obtain ⟨N, hN, hN_bound⟩ := hexN
  by_contra hall
  push Not at hall
  -- Average `thetaTwo (2Z) (k₀/N, k₁/N)` over `(k₀, k₁) : Fin N × Fin N`: LHS is `0`!
  have hsum_zero : (∑ p : Fin N × Fin N,
      thetaTwo ((2 : ℂ) • Z) (fun i => (((![p.1.val, p.2.val] i : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun p _ => hall _
  -- Swap finite sum with `tsum`:
  have hsum_swap : (∑ p : Fin N × Fin N,
      thetaTwo ((2 : ℂ) • Z) (fun i => (((![p.1.val, p.2.val] i : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
      ∑' n : Fin 2 → ℤ,
        siegelThetaTerm ((2 : ℂ) • Z) n *
        (if (N : ℤ) ∣ n 0 ∧ (N : ℤ) ∣ n 1 then ((N : ℂ) ^ 2) else 0) := by
    unfold thetaTwo
    rw [← Summable.tsum_finsetSum (fun p _ => (thetaTwo_summable_norm_real h2Z _).of_norm)]
    refine tsum_congr fun n => ?_
    simp only [thetaTwoTerm, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    have hsep (k₀ k₁ : Fin N) :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((n 0 : ℂ) * ((((![(k₀ : ℕ), (k₁ : ℕ)] 0 : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
           (n 1 : ℂ) * ((((![(k₀ : ℕ), (k₁ : ℕ)] 1 : ℝ) / (N : ℝ) : ℝ) : ℂ)))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n 0 : ℂ) * ((k₀ : ℕ) : ℂ) / (N : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n 1 : ℂ) * ((k₁ : ℕ) : ℂ) / (N : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div,
        Complex.ofReal_natCast]; ring
    simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul, sum_exp_fin_eq N hN]
    by_cases h0 : (N : ℤ) ∣ n 0 <;> by_cases h1 : (N : ℤ) ∣ n 1 <;> simp [h0, h1] <;> ring
  rw [hsum_zero] at hsum_swap
  -- Extract the sublattice `n = N • m`:
  let scale : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun m i => (N : ℤ) * m i
  have hscale_inj : Function.Injective scale := by
    intro m₁ m₂ h; funext i
    have hi := congrFun h i
    dsimp only [scale] at hi
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') hi
  have hfilt : (∑' n : Fin 2 → ℤ,
      siegelThetaTerm ((2 : ℂ) • Z) n *
      (if (N : ℤ) ∣ n 0 ∧ (N : ℤ) ∣ n 1 then ((N : ℂ) ^ 2) else 0)) =
      (N : ℂ) ^ 2 * ∑' m : Fin 2 → ℤ, siegelThetaTerm ((2 : ℂ) • Z) (scale m) := by
    rw [← tsum_mul_left]
    have hind : (fun n : Fin 2 → ℤ => siegelThetaTerm ((2 : ℂ) • Z) n *
        (if (N : ℤ) ∣ n 0 ∧ (N : ℤ) ∣ n 1 then ((N : ℂ) ^ 2) else 0)) =
        Set.indicator (Set.range scale) (fun n => (N : ℂ) ^ 2 * siegelThetaTerm ((2 : ℂ) • Z) n) := by
      funext n
      by_cases hn : n ∈ Set.range scale
      · obtain ⟨m, rfl⟩ := hn
        rw [Set.indicator_of_mem (Set.mem_range_self m), if_pos ⟨⟨m 0, rfl⟩, ⟨m 1, rfl⟩⟩, mul_comm]
      · have hnot : ¬ ((N : ℤ) ∣ n 0 ∧ (N : ℤ) ∣ n 1) := by
          rintro ⟨⟨m0, hm0⟩, ⟨m1, hm1⟩⟩
          apply hn
          refine ⟨(![m0, m1] : Fin 2 → ℤ), ?_⟩
          funext i; fin_cases i <;> simp [scale, hm0, hm1]
        rw [Set.indicator_of_notMem hn, if_neg hnot, mul_zero]
    rw [hind, ← tsum_subtype (Set.range scale) (fun n => (N : ℂ) ^ 2 * siegelThetaTerm ((2 : ℂ) • Z) n),
      tsum_range (fun n => (N : ℂ) ^ 2 * siegelThetaTerm ((2 : ℂ) • Z) n) hscale_inj]
  rw [hfilt] at hsum_swap
  have hN2_ne : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  have htsum0 : (∑' m : Fin 2 → ℤ, siegelThetaTerm ((2 : ℂ) • Z) (scale m)) = 0 :=
    (mul_eq_zero.mp hsum_swap.symm).resolve_left hN2_ne
  -- Separate `m = 0` (`= 1`) from `m ≠ 0` (`norm ≤ exp(-π c (2N²-1)) * C < 1`)!
  have hsum_m : Summable (fun m : Fin 2 → ℤ => siegelThetaTerm ((2 : ℂ) • Z) (scale m)) :=
    (siegelTheta_summable h2Z).comp_injective hscale_inj
  have h0_term : siegelThetaTerm ((2 : ℂ) • Z) (scale 0) = 1 := by
    simp [siegelThetaTerm, quadForm, scale]
  have hsplit := hsum_m.tsum_eq_add_tsum_ite (0 : Fin 2 → ℤ)
  rw [htsum0, h0_term] at hsplit
  have htail_eq : (∑' m : Fin 2 → ℤ, if m = 0 then (0 : ℂ) else siegelThetaTerm ((2 : ℂ) • Z) (scale m)) = -1 := by
    linear_combination -hsplit
  have htail_norm : ‖∑' m : Fin 2 → ℤ, if m = 0 then (0 : ℂ) else siegelThetaTerm ((2 : ℂ) • Z) (scale m)‖ = 1 := by
    rw [htail_eq, norm_neg, norm_one]
  -- Bound each `m ≠ 0` term by `exp(-π c (2N²-1)) * exp(-π c intNormSq m)`:
  have hterm_le (m : Fin 2 → ℤ) :
      ‖if m = 0 then (0 : ℂ) else siegelThetaTerm ((2 : ℂ) • Z) (scale m)‖ ≤
        Real.exp (-(Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) *
          Real.exp (-(Real.pi * c) * intNormSq m) := by
    split_ifs with hm
    · rw [norm_zero]; positivity
    · rw [norm_siegelThetaTerm]
      have hge1 : (1 : ℝ) ≤ intNormSq m := by
        unfold intNormSq
        have hnz : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
          by_contra h
          push Not at h
          exact hm (by funext i; fin_cases i <;> [exact h.1; exact h.2])
        rcases hnz with h0 | h1
        · have : (1 : ℝ) ≤ (m 0 : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ m 0 ^ 2 := by rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith
            exact_mod_cast this
          nlinarith [sq_nonneg (m 1 : ℝ)]
        · have : (1 : ℝ) ≤ (m 1 : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ m 1 ^ 2 := by rcases lt_or_gt_of_ne h1 with h | h <;> nlinarith
            exact_mod_cast this
          nlinarith [sq_nonneg (m 0 : ℝ)]
      have him_eq : (∑ i : Fin 2, ∑ j : Fin 2,
          ((scale m i : ℤ) : ℝ) * (((2 : ℂ) • Z) i j).im * ((scale m j : ℤ) : ℝ)) =
          2 * (N : ℝ) ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, (m i : ℝ) * (Z i j).im * (m j : ℝ)) := by
        simp only [scale, Int.cast_mul, Int.cast_natCast, Matrix.smul_apply, smul_eq_mul,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [him_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlow_m := hlow (fun i => (m i : ℝ))
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hNsq : 0 ≤ 2 * (N : ℝ) ^ 2 - 1 := by nlinarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : c * (2 * (N : ℝ) ^ 2 * intNormSq m) ≤
          2 * (N : ℝ) ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, (m i : ℝ) * (Z i j).im * (m j : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlow_m (show 0 ≤ 2 * (N : ℝ) ^ 2 by positivity)
        unfold intNormSq; linarith
      have h2 : (2 * (N : ℝ) ^ 2 - 1) + intNormSq m ≤ 2 * (N : ℝ) ^ 2 * intNormSq m := by
        nlinarith
      nlinarith [mul_pos hpi hc]
  have htail_sum_norm : Summable (fun m : Fin 2 → ℤ =>
      ‖if m = 0 then (0 : ℂ) else siegelThetaTerm ((2 : ℂ) • Z) (scale m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hdom.mul_left _)
  have hle : (1 : ℝ) ≤ Real.exp (-(Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) * C := by
    calc (1 : ℝ)
        = ‖∑' m : Fin 2 → ℤ, if m = 0 then (0 : ℂ) else siegelThetaTerm ((2 : ℂ) • Z) (scale m)‖ := htail_norm.symm
      _ ≤ ∑' m : Fin 2 → ℤ, ‖if m = 0 then (0 : ℂ) else siegelThetaTerm ((2 : ℂ) • Z) (scale m)‖ :=
          norm_tsum_le_tsum_norm htail_sum_norm
      _ ≤ ∑' m : Fin 2 → ℤ, Real.exp (-(Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) *
            Real.exp (-(Real.pi * c) * intNormSq m) :=
          Summable.tsum_le_tsum hterm_le htail_sum_norm (hdom.mul_left _)
      _ = Real.exp (-(Real.pi * c) * (2 * (N : ℝ) ^ 2 - 1)) * C := tsum_mul_left
  linarith

/-- **Lemma 94.1 (No Common Zero on `SiegelHalf`)**:
At EVERY point `Z ∈ SiegelHalf`, at least one of the four theta constants `θ_{0,b}(Z)`
(and hence at least one weight-2 theta base `B_b(Z) = θ_{0,b}(Z)⁴`) is NONZERO! -/
theorem exists_thetaConst0_ne_zero {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    ∃ b : HalfChar, thetaConst0 b Z ≠ 0 := by
  by_contra hall
  push Not at hall
  have hshift0 (a : HalfChar) : thetaShift a Z 0 = 0 := by
    have h4 := four_mul_thetaShift_eq_sum a hZ
    simp only [hall, mul_zero, Finset.sum_const_zero] at h4
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  obtain ⟨x, hx⟩ := exists_thetaTwo_ne_zero hZ
  have hsq := thetaTwo_sq_eq_sum_thetaShift hZ x
  simp only [hshift0, mul_zero, Finset.sum_const_zero] at hsq
  exact hx (eq_zero_of_pow_eq_zero hsq)

theorem exists_thetaBase4_ne_zero {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    ∃ b : HalfChar, thetaBase4 b Z ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_thetaConst0_ne_zero hZ
  exact ⟨b, pow_ne_zero 4 hb⟩

/-! ### 3. Theorem 94.2: Exact Weight-2 Quotient Kernel Recovery into `Betti.analyticSections K` -/

/-- A classical holomorphic Siegel modular form of weight `k` for a compact open level `K`. -/
structure ClassicalSiegelForm (K : Subgroup (FinitePart ℚ)) (k : ℕ) where
  toFun : Plane → ℂ
  analytic : ∀ Z ∈ SiegelHalf, AnalyticAt ℂ toFun Z
  modular : ∀ γ : Rational ℚ, finiteMap ℚ γ ∈ K → ∀ Z ∈ SiegelHalf,
    let M := atPlace (infiniteRead (default : InfinitePlace ℚ)) (archMap ℚ γ)
    toFun (siegelAct M Z) = (blockC M * Z + blockD M).det ^ k * toFun Z

/-- Canonical weight-2 theta base forms `B_b` (`b : HalfChar`) at any level `K ≤ principalFour`. -/
def thetaBaseForm {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) (b : HalfChar) :
    ClassicalSiegelForm K 2 where
  toFun := thetaBase4 b
  analytic := fun _ hZ => thetaBase4_analyticAt b hZ
  modular := fun _ hγ Z hZ => principalFour_thetaBase4 b (hk hγ) Z hZ

/-- **Section 94 Koszul Quotient Kernel** at level `K ≤ principalFour` and power `m : ℕ`:
tuples `(G_b)_{b : HalfChar}` of higher-weight `(2 + 2m)` holomorphic Siegel modular forms
satisfying the exact Koszul cocycle identity `B_{b₁}^m G_{b₂} = B_{b₂}^m G_{b₁}` on `SiegelHalf`.
For `m = 1`, `G_b` has weight `4`; for `m = 2`, `G_b` has weight `6` (`B_b² = θ_{0,b}⁸`), etc. -/
structure QuotientKernel (K : Subgroup (FinitePart ℚ)) (m : ℕ) where
  comp : HalfChar → ClassicalSiegelForm K (2 + 2 * m)
  cocycle : ∀ b₁ b₂ : HalfChar, ∀ Z ∈ SiegelHalf,
    (thetaBase4 b₁ Z) ^ m * (comp b₂).toFun Z = (thetaBase4 b₂ Z) ^ m * (comp b₁).toFun Z

/-- Continuous `ℂ`-linear symmetrization `Z ↦ ½(Z + Zᵀ)` on `Plane = M₂(ℂ)`. -/
def symCLM : Plane →L[ℂ] Plane where
  toFun Z := ((2 : ℂ)⁻¹) • (Z + Zᵀ)
  map_add' X Y := by rw [transpose_add]; module
  map_smul' c X := by rw [transpose_smul]; simp only [RingHom.id_apply]; module
  cont := by
    have hev (i j : Fin 2) : Continuous (fun Z : Plane => Z i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul ((hev i j).add (hev j i))

theorem symCLM_eq_self {Z : Plane} (hZ : Z ∈ SiegelHalf) : symCLM Z = Z := by
  change ((2 : ℂ)⁻¹) • (Z + Zᵀ) = Z
  rw [hZ.1]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- For every `Z₀ ∈ SiegelHalf`, `symCLM Z ∈ SiegelHalf` holds on an open `Plane`-neighborhood of `Z₀`! -/
theorem eventually_symCLM_mem_siegelHalf {Z₀ : Plane} (hZ₀ : Z₀ ∈ SiegelHalf) :
    ∀ᶠ Z in 𝓝 Z₀, symCLM Z ∈ SiegelHalf := by
  -- Sylvester criterion: `a > 0` and `a * d - b^2 > 0` for `Im (symCLM Z)`.
  let fa : Plane → ℝ := fun Z => (symCLM Z 0 0).im
  let fb : Plane → ℝ := fun Z => (symCLM Z 0 1).im
  let fd : Plane → ℝ := fun Z => (symCLM Z 1 1).im
  have hcont (i j : Fin 2) : Continuous (fun Z : Plane => (symCLM Z i j).im) := by
    have hev : Continuous (fun Z : Plane => Z i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact Complex.continuous_im.comp (hev.comp symCLM.continuous)
  have ha0 : 0 < fa Z₀ := by
    dsimp only [fa]; rw [symCLM_eq_self hZ₀]
    have := hZ₀.2 ![1, 0] (fun h => one_ne_zero (congrFun h 0))
    simpa [Fin.sum_univ_two] using this
  have hdet0 : 0 < fa Z₀ * fd Z₀ - fb Z₀ ^ 2 := by
    dsimp only [fa, fb, fd]; rw [symCLM_eq_self hZ₀]
    have hsym_im : (Z₀ 1 0).im = (Z₀ 0 1).im := congrArg Complex.im (congrFun (congrFun hZ₀.1 0) 1)
    have hne : (![-(Z₀ 0 1).im, (Z₀ 0 0).im] : Fin 2 → ℝ) ≠ 0 := fun h => by
      have h1 := congrFun h 1
      dsimp only [Matrix.cons_val_one, Matrix.head_cons] at h1
      have ha' : 0 < (Z₀ 0 0).im := by simpa [fa, symCLM_eq_self hZ₀] using ha0
      exact ha'.ne' h1
    have hval := hZ₀.2 ![-(Z₀ 0 1).im, (Z₀ 0 0).im] hne
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsym_im] at hval
    have hfac : (Z₀ 0 0).im * ((Z₀ 0 0).im * (Z₀ 1 1).im - (Z₀ 0 1).im ^ 2) =
        -(Z₀ 0 1).im * (Z₀ 0 0).im * -(Z₀ 0 1).im + -(Z₀ 0 1).im * (Z₀ 0 1).im * (Z₀ 0 0).im +
          ((Z₀ 0 0).im * (Z₀ 0 1).im * -(Z₀ 0 1).im + (Z₀ 0 0).im * (Z₀ 1 1).im * (Z₀ 0 0).im) := by
      ring
    rw [← hfac] at hval
    have ha' : 0 < (Z₀ 0 0).im := by simpa [fa, symCLM_eq_self hZ₀] using ha0
    exact pos_of_mul_pos_right hval ha'.le
  have hev_a : ∀ᶠ Z in 𝓝 Z₀, 0 < fa Z :=
    (hcont 0 0).continuousAt.eventually (lt_mem_nhds ha0)
  have hev_det : ∀ᶠ Z in 𝓝 Z₀, 0 < fa Z * fd Z - fb Z ^ 2 :=
    (((hcont 0 0).mul (hcont 1 1)).sub ((hcont 0 1).pow 2)).continuousAt.eventually (lt_mem_nhds hdet0)
  filter_upwards [hev_a, hev_det] with Z ha hdet
  have hsym : (symCLM Z)ᵀ = symCLM Z := by
    change (((2 : ℂ)⁻¹) • (Z + Zᵀ))ᵀ = ((2 : ℂ)⁻¹) • (Z + Zᵀ)
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  refine ⟨hsym, fun w hw => ?_⟩
  have h10 : (symCLM Z 1 0).im = fb Z := congrArg Complex.im (congrFun (congrFun hsym 0) 1)
  have hquad : fa Z * (∑ i : Fin 2, ∑ j : Fin 2, w i * (symCLM Z i j).im * w j) =
      (fa Z * w 0 + fb Z * w 1) ^ 2 + (fa Z * fd Z - fb Z ^ 2) * w 1 ^ 2 := by
    simp only [Fin.sum_univ_two, h10, fa, fb, fd]
    ring
  have hpos_rhs : 0 < (fa Z * w 0 + fb Z * w 1) ^ 2 + (fa Z * fd Z - fb Z ^ 2) * w 1 ^ 2 := by
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 ≠ 0 := by
        intro h0; apply hw; funext i; fin_cases i <;> assumption
      have : 0 < (fa Z * w 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hw0)
      rw [hw1]; nlinarith
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hw1))
  rw [← hquad] at hpos_rhs
  exact pos_of_mul_pos_right hpos_rhs ha.le

/-- Glued classical weight-2 function `F(Z) = G_b(sym Z) / B_b(sym Z)^m` from a `QuotientKernel` tuple!
Using `symCLM` guarantees full `Plane`-analyticity at every `Z₀ ∈ SiegelHalf` with ZERO off-diagonal
cocycle assumptions, while coinciding identically with `G_b(Z) / B_b(Z)^m` on `SiegelHalf`! -/
def QuotientKernel.glue {K : Subgroup (FinitePart ℚ)} {m : ℕ} (G : QuotientKernel K m)
    (Z : Plane) : ℂ :=
  if hZ : symCLM Z ∈ SiegelHalf then
    let b := (exists_thetaBase4_ne_zero hZ).choose
    (G.comp b).toFun (symCLM Z) / (thetaBase4 b (symCLM Z)) ^ m
  else 0

theorem QuotientKernel.glue_eq_div_sym {K : Subgroup (FinitePart ℚ)} {m : ℕ}
    (G : QuotientKernel K m) {Z : Plane} (hZ : symCLM Z ∈ SiegelHalf)
    (b : HalfChar) (hb : thetaBase4 b (symCLM Z) ≠ 0) :
    G.glue Z = (G.comp b).toFun (symCLM Z) / (thetaBase4 b (symCLM Z)) ^ m := by
  unfold QuotientKernel.glue
  rw [dif_pos hZ]
  set b₀ := (exists_thetaBase4_ne_zero hZ).choose
  have hb₀ : thetaBase4 b₀ (symCLM Z) ≠ 0 := (exists_thetaBase4_ne_zero hZ).choose_spec
  have h1 : (thetaBase4 b₀ (symCLM Z)) ^ m ≠ 0 := pow_ne_zero m hb₀
  have h2 : (thetaBase4 b (symCLM Z)) ^ m ≠ 0 := pow_ne_zero m hb
  rw [div_eq_div_iff h1 h2]
  have hcoc := G.cocycle b b₀ (symCLM Z) hZ
  linear_combination hcoc

theorem QuotientKernel.glue_eq_div {K : Subgroup (FinitePart ℚ)} {m : ℕ}
    (G : QuotientKernel K m) {Z : Plane} (hZ : Z ∈ SiegelHalf)
    (b : HalfChar) (hb : thetaBase4 b Z ≠ 0) :
    G.glue Z = (G.comp b).toFun Z / (thetaBase4 b Z) ^ m := by
  have hZ' : symCLM Z ∈ SiegelHalf := by rwa [symCLM_eq_self hZ]
  have hb' : thetaBase4 b (symCLM Z) ≠ 0 := by rwa [symCLM_eq_self hZ]
  rw [G.glue_eq_div_sym hZ' b hb', symCLM_eq_self hZ]

/-- **Theorem 94.2 (Glue to a Classical Weight-2 Siegel Modular Form)**:
Every tuple `G ∈ QuotientKernel K m` of higher-weight `(2 + 2m)` forms glues to an actual
holomorphic weight-2 Siegel modular form `G.glueForm hk : ClassicalSiegelForm K 2`! -/
def QuotientKernel.glueForm {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) {m : ℕ}
    (G : QuotientKernel K m) : ClassicalSiegelForm K 2 where
  toFun := G.glue
  analytic := by
    intro Z₀ hZ₀
    obtain ⟨b, hb⟩ := exists_thetaBase4_ne_zero hZ₀
    have hZ₀' : symCLM Z₀ ∈ SiegelHalf := by rwa [symCLM_eq_self hZ₀]
    have hsym_an : AnalyticAt ℂ symCLM Z₀ := symCLM.analyticAt Z₀
    have hB1_an : AnalyticAt ℂ (fun Z => thetaBase4 b (symCLM Z)) Z₀ :=
      AnalyticAt.comp (g := thetaBase4 b) (f := symCLM) (thetaBase4_analyticAt b hZ₀') hsym_an
    have hB_an : AnalyticAt ℂ (fun Z => (thetaBase4 b (symCLM Z)) ^ m) Z₀ :=
      hB1_an.pow m
    have hG_an : AnalyticAt ℂ (fun Z => (G.comp b).toFun (symCLM Z)) Z₀ :=
      AnalyticAt.comp (g := (G.comp b).toFun) (f := symCLM) ((G.comp b).analytic _ hZ₀') hsym_an
    have hB0 : (thetaBase4 b (symCLM Z₀)) ^ m ≠ 0 := by
      rw [symCLM_eq_self hZ₀]; exact pow_ne_zero m hb
    have hdiv_an : AnalyticAt ℂ (fun Z => (G.comp b).toFun (symCLM Z) / (thetaBase4 b (symCLM Z)) ^ m) Z₀ :=
      hG_an.div hB_an hB0
    have hev_ne : ∀ᶠ Z in 𝓝 Z₀, thetaBase4 b (symCLM Z) ≠ 0 :=
      hB1_an.continuousAt.eventually (isOpen_ne.mem_nhds (by dsimp; rw [symCLM_eq_self hZ₀]; exact hb))
    have hev_eq : G.glue =ᶠ[𝓝 Z₀] fun Z => (G.comp b).toFun (symCLM Z) / (thetaBase4 b (symCLM Z)) ^ m := by
      filter_upwards [eventually_symCLM_mem_siegelHalf hZ₀, hev_ne] with Z hZs hBn
      exact G.glue_eq_div_sym hZs b hBn
    exact hdiv_an.congr hev_eq.symm
  modular := by
    intro γ hγ Z hZ M
    obtain ⟨b, hb⟩ := exists_thetaBase4_ne_zero hZ
    have hact_mem : siegelAct M Z ∈ SiegelHalf :=
      (thetaAction_formula (principalFour_action (hk hγ) default) hZ).2.1
    have hdet_unit : IsUnit (blockC M * Z + blockD M).det :=
      (thetaAction_formula (principalFour_action (hk hγ) default) hZ).1
    have hdet_ne : (blockC M * Z + blockD M).det ≠ 0 := hdet_unit.ne_zero
    have hB_mod : thetaBase4 b (siegelAct M Z) =
        (blockC M * Z + blockD M).det ^ 2 * thetaBase4 b Z :=
      principalFour_thetaBase4 b (hk hγ) Z hZ
    have hB_act_ne : thetaBase4 b (siegelAct M Z) ≠ 0 := by
      rw [hB_mod]
      exact mul_ne_zero (pow_ne_zero 2 hdet_ne) hb
    have hG_mod := (G.comp b).modular γ hγ Z hZ
    dsimp only at hG_mod
    rw [G.glue_eq_div hact_mem b hB_act_ne, G.glue_eq_div hZ b hb, hG_mod, hB_mod, mul_pow,
      ← pow_mul, pow_add]
    have hpow_ne : (blockC M * Z + blockD M).det ^ (2 * m) ≠ 0 := pow_ne_zero _ hdet_ne
    have hBm_ne : (thetaBase4 b Z) ^ m ≠ 0 := pow_ne_zero _ hb
    dsimp only [M] at hpow_ne ⊢
    field_simp [hpow_ne, hBm_ne]

/-- **Exact Lift of Any `ClassicalSiegelForm K 2` into `Betti.analyticSections K`**. -/
def ClassicalSiegelForm.toAdelicSection {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour)
    (F : ClassicalSiegelForm K 2) : analyticSections K :=
  classicalToAdelic K (fun _ h => principalFour_multiplier (hk h)) F.toFun F.analytic F.modular

/-- **Exact Embedding of ALL Classical Weight-2 Forms into `QuotientKernel K m`**:
Multiply `F` by `B_b^m = θ_{0,b}^{4m}` to obtain a higher-weight `(2 + 2m)` tuple in `QuotientKernel K m`! -/
def ClassicalSiegelForm.toQuotientKernel {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour)
    (m : ℕ) (F : ClassicalSiegelForm K 2) : QuotientKernel K m where
  comp b :=
    { toFun := fun Z => (thetaBase4 b Z) ^ m * F.toFun Z
      analytic := fun Z hZ => ((thetaBase4_analyticAt b hZ).pow m).mul (F.analytic Z hZ)
      modular := fun γ hγ Z hZ => by
        dsimp only
        rw [principalFour_thetaBase4 b (hk hγ) Z hZ, F.modular γ hγ Z hZ, mul_pow, ← pow_mul,
          pow_add]
        ring }
  cocycle := fun b₁ b₂ Z _ => by dsimp only; ring

/-- **Exact Round-Trip Identity (Theorem 94.2 Surjectivity)**:
Gluing `(B_b^m · F)_b` recovers EVERY weight-2 Siegel modular form `F` identically on `SiegelHalf`! -/
theorem ClassicalSiegelForm.glue_toQuotientKernel {K : Subgroup (FinitePart ℚ)}
    (hk : K ≤ principalFour) (m : ℕ) (F : ClassicalSiegelForm K 2)
    {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    (F.toQuotientKernel hk m).glue Z = F.toFun Z := by
  obtain ⟨b, hb⟩ := exists_thetaBase4_ne_zero hZ
  rw [(F.toQuotientKernel hk m).glue_eq_div hZ b hb]
  dsimp only [ClassicalSiegelForm.toQuotientKernel]
  exact mul_div_cancel_left₀ _ (pow_ne_zero m hb)

/-- **Exact Lift of Any Section 94 `QuotientKernel K m` Tuple into `Betti.analyticSections K`**:
Recovers ALL holomorphic weight-2 forms (including ALL weight-2 cusp forms `S_2(K)`, not just
the single-generator `thetaBase` cyclic module!) from higher-weight `(2 + 2m)` forms! -/
def QuotientKernel.toAdelicSection {K : Subgroup (FinitePart ℚ)} (hk : K ≤ principalFour) {m : ℕ}
    (G : QuotientKernel K m) : analyticSections K :=
  (G.glueForm hk).toAdelicSection hk

theorem QuotientKernel.toAdelicSection_apply_one {K : Subgroup (FinitePart ℚ)}
    (hk : K ≤ principalFour) {m : ℕ} (G : QuotientKernel K m) :
    adelic K (G.toAdelicSection hk).val (1, 1) = G.glue (Complex.I • (1 : Plane)) :=
  classicalToAdelic_apply_one K _ (G.glueForm hk).toFun (G.glueForm hk).analytic (G.glueForm hk).modular

/-- **Every classical weight-2 form `F` at ANY level `K ≤ principalFour`** is recovered identically
as an actual element of `Betti.analyticSections K` from its Section 94 higher-weight tuple
`F.toQuotientKernel hk m`, with exact evaluation at `(1, 1)` equal to `F (i • I₂)`! -/
theorem QuotientKernel.recovers_classical_weight_two {K : Subgroup (FinitePart ℚ)}
    (hk : K ≤ principalFour) (m : ℕ) (F : ClassicalSiegelForm K 2) :
    let G := F.toQuotientKernel hk m
    (∀ Z ∈ SiegelHalf, G.glue Z = F.toFun Z) ∧
    adelic K (G.toAdelicSection hk).val (1, 1) = F.toFun (Complex.I • (1 : Plane)) := by
  refine ⟨fun Z hZ => F.glue_toQuotientKernel hk m hZ, ?_⟩
  rw [QuotientKernel.toAdelicSection_apply_one, F.glue_toQuotientKernel hk m I_smul_one_mem_siegelHalf]

#print axioms thetaBase4_analyticAt
#print axioms principalFour_thetaBase4
#print axioms exists_thetaConst0_ne_zero
#print axioms exists_thetaBase4_ne_zero
#print axioms QuotientKernel.glueForm
#print axioms QuotientKernel.toAdelicSection
#print axioms QuotientKernel.recovers_classical_weight_two

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
