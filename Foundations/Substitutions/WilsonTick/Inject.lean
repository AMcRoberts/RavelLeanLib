import Foundations.Substitutions.WilsonTick.Mean

/-! A lower bound on the shared-noise injection (relative-holonomy rotation).

`Sweep.stoch_moment` bounds the stochastic part of the realized deviation from above by `24 K |J|²/κ`.
Here it is shown to be genuinely of that order, on the actual paired update.

* Isotropy (`iso_inv`): coordinate flips/permutations of the imaginary parts are isometries of `ℍ`
  fixing `Re`, so they preserve the centered conditional law. Hence `E[y_a y_b] = 0` (`a ≠ b`),
  `E[y_J²] = E[y_K²] = E[y_I²]`, `E[(Re y - 1) y_a] = 0`.
* `stoch_second`: `E[stoch²] = J₀² E[v²] + (R² + J₁² + J₂²) E[y_I²]` (exact).
* `Ev2_upper`: `E[v²] ≤ 16 e⁻² K / κ²`; `Ev_sq_le`: `E[v]² ≤ E[v²]`; `three_EI`: `3 E[y_I²] = 2E[v] - E[v²]`;
  `Ey2_lower`: `E[y_I²] ≥ c₀/(3κ)` for `κ ≥ max(2, 16 e⁻² K / c₀)`, `c₀ = e^{-3/2}/(2√2)`.
* `dev_lower`: for every constant `c`, `E[(c + stoch)²] ≥ (R² + J₁² + J₂²) E[y_I²]`.
* `realized_epsJ`: the realized color-`J` deviation of the matched update is
  `ε_det,J + stoch(J_J, J_K, J_I, J_re)(cyc y)`.
* `cartan_inject`: for every deterministic `m`, `E[(ε_J - m)²] ≥ (J_re² + J_K² + J_I²) c₀/(3κ)`: a Cartan
  (color-`I`) mismatch is rotated into color `J` with variance `Θ(J_I²/β)` that no deterministic shift
  (no choice of center, no gauge fixing at `e`) removes.
* `energy_inject`: the expected color-`J` curl energy of the actual updated difference (only link `e`
  changed, exterior common) is at least `Q - L_e²/D_e + D_e (J_re² + J_K² + J_I²) c₀/(3κ)`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere sphere_isometry)
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real

noncomputable section

set_option autoImplicit false

attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI
  Quaternion.continuous_imJ Quaternion.continuous_imK

/-! ### Coordinate isometries -/

/-- A quaternion from its components. -/
def mkq (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩
@[simp] lemma mkq_re (a b c d : ℝ) : (mkq a b c d).re = a := rfl
@[simp] lemma mkq_imI (a b c d : ℝ) : (mkq a b c d).imI = b := rfl
@[simp] lemma mkq_imJ (a b c d : ℝ) : (mkq a b c d).imJ = c := rfl
@[simp] lemma mkq_imK (a b c d : ℝ) : (mkq a b c d).imK = d := rfl

lemma norm_of_comps (p q : ℍ[ℝ]) (h : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 =
    q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) : ‖p‖ = ‖q‖ := by
  rw [← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_sq (norm_nonneg q), SU2.norm_sq_eq p, SU2.norm_sq_eq q, h]

def flipIf (q : ℍ[ℝ]) : ℍ[ℝ] := mkq q.re (-q.imI) q.imJ q.imK
def flipJf (q : ℍ[ℝ]) : ℍ[ℝ] := mkq q.re q.imI (-q.imJ) q.imK
def swIJf (q : ℍ[ℝ]) : ℍ[ℝ] := mkq q.re q.imJ q.imI q.imK
def swIKf (q : ℍ[ℝ]) : ℍ[ℝ] := mkq q.re q.imK q.imJ q.imI
/-- The cycle: new `(I, J, K)` = old `(J, K, I)`. -/
def cycf (q : ℍ[ℝ]) : ℍ[ℝ] := mkq q.re q.imJ q.imK q.imI
def cycinvf (q : ℍ[ℝ]) : ℍ[ℝ] := mkq q.re q.imK q.imI q.imJ

/-- A linear isometry from a coordinate map. -/
def coordIso (f g : ℍ[ℝ] → ℍ[ℝ]) (hadd : ∀ p q, f (p + q) = f p + f q)
    (hsmul : ∀ (c : ℝ) q, f (c • q) = c • f q) (hl : ∀ q, g (f q) = q) (hr : ∀ q, f (g q) = q)
    (hn : ∀ q, ‖f q‖ = ‖q‖) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := f
  invFun := g
  map_add' := hadd
  map_smul' := hsmul
  left_inv := hl
  right_inv := hr
  norm_map' := hn

def flipI : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := coordIso flipIf flipIf
  (fun p q => by ext <;> simp [flipIf] <;> ring)
  (fun c q => by ext <;> simp [flipIf, Quaternion.re_smul])
  (fun q => by ext <;> simp [flipIf]) (fun q => by ext <;> simp [flipIf])
  (fun q => norm_of_comps _ _ (by simp [flipIf]))
def flipJ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := coordIso flipJf flipJf
  (fun p q => by ext <;> simp [flipJf] <;> ring)
  (fun c q => by ext <;> simp [flipJf, Quaternion.re_smul])
  (fun q => by ext <;> simp [flipJf]) (fun q => by ext <;> simp [flipJf])
  (fun q => norm_of_comps _ _ (by simp [flipJf]))
def swIJ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := coordIso swIJf swIJf
  (fun p q => by ext <;> simp [swIJf])
  (fun c q => by ext <;> simp [swIJf, Quaternion.re_smul])
  (fun q => by ext <;> simp [swIJf]) (fun q => by ext <;> simp [swIJf])
  (fun q => norm_of_comps _ _ (by simp only [swIJf, mkq_re, mkq_imI, mkq_imJ, mkq_imK]; ring))
def swIK : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := coordIso swIKf swIKf
  (fun p q => by ext <;> simp [swIKf])
  (fun c q => by ext <;> simp [swIKf, Quaternion.re_smul])
  (fun q => by ext <;> simp [swIKf]) (fun q => by ext <;> simp [swIKf])
  (fun q => norm_of_comps _ _ (by simp only [swIKf, mkq_re, mkq_imI, mkq_imJ, mkq_imK]; ring))
def cyc : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := coordIso cycf cycinvf
  (fun p q => by ext <;> simp [cycf])
  (fun c q => by ext <;> simp [cycf, Quaternion.re_smul])
  (fun q => by ext <;> simp [cycf, cycinvf]) (fun q => by ext <;> simp [cycf, cycinvf])
  (fun q => norm_of_comps _ _ (by simp only [cycf, mkq_re, mkq_imI, mkq_imJ, mkq_imK]; ring))

lemma iso_emb (T : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : MeasurableEmbedding (onSphere T) := by
  have hcont : Continuous (onSphere T) := (T.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (onSphere T) := fun x y h =>
    Subtype.ext (T.injective (congr_arg Subtype.val h))
  exact (hcont.isClosedEmbedding hinj).measurableEmbedding

/-- **Isotropy**: an isometry fixing `Re` preserves the centered conditional law. -/
theorem iso_inv (T : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (hT : ∀ q, (T q).re = q.re) (κ : ℝ) (G : ℍ[ℝ] → ℝ) :
    ∫ y, G (T y) * fc κ y ∂σ = ∫ y, G (y : ℍ[ℝ]) * fc κ y ∂σ := by
  have h := (sphere_isometry T).integral_comp (iso_emb T) (fun y : S3 => G (y : ℍ[ℝ]) * fc κ y)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hv : ((onSphere T y : S3) : ℍ[ℝ]) = T y := rfl
  have hf : fc κ (onSphere T y) = fc κ y := by unfold fc; rw [hv, hT]
  simp only [hv, hf]

/-! ### Linearity under the centered law -/

variable {κ : ℝ} {n : Side}

lemma cont_fc_mul {G : ℍ[ℝ] → ℝ} (hG : Continuous G) :
    Continuous fun y : S3 => G (y : ℍ[ℝ]) * fc κ y := (hG.comp continuous_subtype_val).mul (fc_cont κ)

/-- Finite linear combinations integrate termwise. -/
lemma int_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℍ[ℝ] → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    ∫ y, (∑ i ∈ s, c i * f i (y : ℍ[ℝ])) * fc κ y ∂σ =
      ∑ i ∈ s, c i * ∫ y, f i (y : ℍ[ℝ]) * fc κ y ∂σ := by
  have e : ∀ y : S3, (∑ i ∈ s, c i * f i (y : ℍ[ℝ])) * fc κ y =
      ∑ i ∈ s, c i * (f i (y : ℍ[ℝ]) * fc κ y) := fun y => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum s fun i _ => (integrable_cont (cont_fc_mul (κ := κ) (hf i))).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-! ### Second moments of the centered draw -/

theorem E_IJ (κ : ℝ) : ∫ y, (y : ℍ[ℝ]).imI * (y : ℍ[ℝ]).imJ * fc κ y ∂σ = 0 := by
  have h := iso_inv flipI (fun q => rfl) κ (fun q => q.imI * q.imJ)
  have e : ∀ y : S3, (fun q : ℍ[ℝ] => q.imI * q.imJ) (flipI y) * fc κ y =
      -((y : ℍ[ℝ]).imI * (y : ℍ[ℝ]).imJ * fc κ y) := fun y => by
    show (flipIf y).imI * (flipIf y).imJ * fc κ y = _
    simp [flipIf]
  simp_rw [e, integral_neg] at h
  linarith

theorem E_IK (κ : ℝ) : ∫ y, (y : ℍ[ℝ]).imI * (y : ℍ[ℝ]).imK * fc κ y ∂σ = 0 := by
  have h := iso_inv flipI (fun q => rfl) κ (fun q => q.imI * q.imK)
  have e : ∀ y : S3, (fun q : ℍ[ℝ] => q.imI * q.imK) (flipI y) * fc κ y =
      -((y : ℍ[ℝ]).imI * (y : ℍ[ℝ]).imK * fc κ y) := fun y => by
    show (flipIf y).imI * (flipIf y).imK * fc κ y = _
    simp [flipIf]
  simp_rw [e, integral_neg] at h
  linarith

theorem E_JK (κ : ℝ) : ∫ y, (y : ℍ[ℝ]).imJ * (y : ℍ[ℝ]).imK * fc κ y ∂σ = 0 := by
  have h := iso_inv flipJ (fun q => rfl) κ (fun q => q.imJ * q.imK)
  have e : ∀ y : S3, (fun q : ℍ[ℝ] => q.imJ * q.imK) (flipJ y) * fc κ y =
      -((y : ℍ[ℝ]).imJ * (y : ℍ[ℝ]).imK * fc κ y) := fun y => by
    show (flipJf y).imJ * (flipJf y).imK * fc κ y = _
    simp [flipJf]
  simp_rw [e, integral_neg] at h
  linarith

theorem E_JJ (κ : ℝ) :
    ∫ y, (y : ℍ[ℝ]).imJ ^ 2 * fc κ y ∂σ = ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ :=
  (iso_inv swIJ (fun q => rfl) κ (fun q => q.imI ^ 2)).symm.trans rfl |>.symm.trans rfl |>.symm
    |> fun h => by
      have := iso_inv swIJ (fun q => rfl) κ (fun q => q.imI ^ 2)
      exact this

theorem E_KK (κ : ℝ) :
    ∫ y, (y : ℍ[ℝ]).imK ^ 2 * fc κ y ∂σ = ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ :=
  iso_inv swIK (fun q => rfl) κ (fun q => q.imI ^ 2)

theorem E_reI (κ : ℝ) (a : Fin 3) :
    ∫ y, ((y : ℍ[ℝ]).re - 1) * imL a (y : ℍ[ℝ]) * fc κ y ∂σ = 0 := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans
    (odd_mean a (fun t => (t - 1) * (Real.exp (κ * t) / Zc κ)))
  simp only [fc]; ring

/-- **Exact second moment** of the stochastic part. -/
theorem stoch_second (J0 J1 J2 R : ℝ) :
    ∫ y, stoch J0 J1 J2 R y ^ 2 * fc κ y ∂σ =
      J0 ^ 2 * ∫ y, vr y ^ 2 * fc κ y ∂σ +
        (R ^ 2 + J1 ^ 2 + J2 ^ 2) * ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ := by
  let cs : Fin 10 → ℝ := ![J0 ^ 2, R ^ 2, J1 ^ 2, J2 ^ 2, 2 * J0 * R, 2 * J0 * J1, -(2 * J0 * J2),
    2 * R * J1, -(2 * R * J2), -(2 * J1 * J2)]
  let fs : Fin 10 → ℍ[ℝ] → ℝ := ![fun q => (q.re - 1) ^ 2, fun q => q.imI ^ 2, fun q => q.imK ^ 2,
    fun q => q.imJ ^ 2, fun q => (q.re - 1) * q.imI, fun q => (q.re - 1) * q.imK,
    fun q => (q.re - 1) * q.imJ, fun q => q.imI * q.imK, fun q => q.imI * q.imJ,
    fun q => q.imJ * q.imK]
  have hfs : ∀ i, Continuous (fs i) := by
    intro i; fin_cases i <;> simp [fs] <;> fun_prop
  have e : ∀ y : S3, stoch J0 J1 J2 R y ^ 2 * fc κ y =
      (∑ i, cs i * fs i (y : ℍ[ℝ])) * fc κ y := fun y => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
      Matrix.cons_val_succ, stoch]
    ring
  simp_rw [e]
  rw [int_sum Finset.univ cs fs hfs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero]
  have hv : ∫ y, ((y : ℍ[ℝ]).re - 1) ^ 2 * fc κ y ∂σ = ∫ y, vr y ^ 2 * fc κ y ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [vr]; ring)
  have h0 : ∫ y, ((y : ℍ[ℝ]).re - 1) * (y : ℍ[ℝ]).imI * fc κ y ∂σ = 0 := E_reI κ 0
  have h1 : ∫ y, ((y : ℍ[ℝ]).re - 1) * (y : ℍ[ℝ]).imJ * fc κ y ∂σ = 0 := E_reI κ 1
  have h2 : ∫ y, ((y : ℍ[ℝ]).re - 1) * (y : ℍ[ℝ]).imK * fc κ y ∂σ = 0 := E_reI κ 2
  linear_combination J0 ^ 2 * hv + J1 ^ 2 * E_KK κ + J2 ^ 2 * E_JJ κ + 2 * J0 * R * h0 +
    2 * J0 * J1 * h2 - 2 * J0 * J2 * h1 + 2 * R * J1 * E_IK κ - 2 * R * J2 * E_IJ κ -
    2 * J1 * J2 * E_JK κ

/-! ### Radial second moment and the transverse variance -/

lemma sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 16 * Real.exp (-2) * Real.exp (x / 2) := by
  have h1 := Real.add_one_le_exp (x / 4 - 1)
  have h2 : Real.exp (x / 4 - 1) ^ 2 = Real.exp (-2) * Real.exp (x / 2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : (x / 4) ^ 2 ≤ Real.exp (x / 4 - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith

/-- **Radial second moment**: `E[v²] ≤ 16 e⁻² K / κ²`. -/
theorem Ev2_upper (hκ : 1 ≤ κ) : ∫ y, vr y ^ 2 * fc κ y ∂σ ≤ 16 * Real.exp (-2) * K / κ ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have c1 : Continuous fun y : S3 => (κ * vr y) ^ 2 * fc κ y :=
    ((continuous_const.mul vr_cont).pow 2).mul (fc_cont κ)
  have c2 : Continuous fun y : S3 => 16 * Real.exp (-2) * (Real.exp (κ * vr y / 2) * fc κ y) :=
    continuous_const.mul ((Real.continuous_exp.comp
      ((continuous_const.mul vr_cont).div_const 2)).mul (fc_cont κ))
  have hmono : ∫ y, (κ * vr y) ^ 2 * fc κ y ∂σ ≤
      ∫ y, 16 * Real.exp (-2) * (Real.exp (κ * vr y / 2) * fc κ y) ∂σ :=
    integral_mono (integrable_cont c1) (integrable_cont c2) fun y => by
      have h := sq_le_exp (mul_nonneg hκ0.le (vr_nonneg y))
      have hf := fc_nonneg hκ y
      have := mul_le_mul_of_nonneg_right h hf
      simp only
      linarith
  rw [integral_const_mul] at hmono
  have e : ∫ y, (κ * vr y) ^ 2 * fc κ y ∂σ = κ ^ 2 * ∫ y, vr y ^ 2 * fc κ y ∂σ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; ring)
  rw [e] at hmono
  have hm := fc_moment hκ
  have he : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma fc_one (hκ : 1 ≤ κ) : ∫ y, (fun _ : ℍ[ℝ] => (1 : ℝ)) (y : ℍ[ℝ]) * fc κ y ∂σ = 1 := by
  simp only [one_mul]; exact fc_int hκ

lemma vr_eq (y : S3) : vr y = (fun q : ℍ[ℝ] => 1 - q.re) (y : ℍ[ℝ]) := rfl

/-- **Jensen**: `E[v]² ≤ E[v²]`. -/
theorem Ev_sq_le (hκ : 1 ≤ κ) :
    (∫ y, vr y * fc κ y ∂σ) ^ 2 ≤ ∫ y, vr y ^ 2 * fc κ y ∂σ := by
  set m := ∫ y, vr y * fc κ y ∂σ
  have h0 : 0 ≤ ∫ y, (vr y - m) ^ 2 * fc κ y ∂σ :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (fc_nonneg hκ y)
  let cs : Fin 3 → ℝ := ![1, -(2 * m), m ^ 2]
  let fs : Fin 3 → ℍ[ℝ] → ℝ := ![fun q => (1 - q.re) ^ 2, fun q => 1 - q.re, fun _ => 1]
  have hfs : ∀ i, Continuous (fs i) := by intro i; fin_cases i <;> simp [fs] <;> fun_prop
  have e : ∀ y : S3, (vr y - m) ^ 2 * fc κ y = (∑ i, cs i * fs i (y : ℍ[ℝ])) * fc κ y := fun y => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
      Matrix.cons_val_succ, vr]
    ring
  simp_rw [e] at h0
  rw [int_sum Finset.univ cs fs hfs] at h0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul] at h0
  rw [fc_int hκ] at h0
  have a1 : ∫ y, (1 - (y : ℍ[ℝ]).re) ^ 2 * fc κ y ∂σ = ∫ y, vr y ^ 2 * fc κ y ∂σ := rfl
  have a2 : ∫ y, (1 - (y : ℍ[ℝ]).re) * fc κ y ∂σ = m := rfl
  rw [a1, a2] at h0
  nlinarith

/-- **Transverse second moment**: `3 E[y_I²] = 2 E[v] - E[v²]`. -/
theorem three_EI (κ : ℝ) :
    3 * ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ =
      2 * ∫ y, vr y * fc κ y ∂σ - ∫ y, vr y ^ 2 * fc κ y ∂σ := by
  have hpt : ∀ y : S3, ((y : ℍ[ℝ]).imI ^ 2 + (y : ℍ[ℝ]).imJ ^ 2 + (y : ℍ[ℝ]).imK ^ 2) * fc κ y =
      (2 * (1 - (y : ℍ[ℝ]).re) - (1 - (y : ℍ[ℝ]).re) ^ 2) * fc κ y := fun y => by
    have h := SU2.norm_sq_eq (y : ℍ[ℝ])
    rw [unit_of y] at h
    congr 1
    linear_combination -h
  let cs3 : Fin 3 → ℝ := ![1, 1, 1]
  let fs3 : Fin 3 → ℍ[ℝ] → ℝ := ![fun q => q.imI ^ 2, fun q => q.imJ ^ 2, fun q => q.imK ^ 2]
  let cs2 : Fin 2 → ℝ := ![2, -1]
  let fs2 : Fin 2 → ℍ[ℝ] → ℝ := ![fun q => 1 - q.re, fun q => (1 - q.re) ^ 2]
  have hf3 : ∀ i, Continuous (fs3 i) := by intro i; fin_cases i <;> simp [fs3] <;> fun_prop
  have hf2 : ∀ i, Continuous (fs2 i) := by intro i; fin_cases i <;> simp [fs2] <;> fun_prop
  have L3 := int_sum (κ := κ) Finset.univ cs3 fs3 hf3
  have L2 := int_sum (κ := κ) Finset.univ cs2 fs2 hf2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs3, fs3, cs2, fs2, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul] at L3 L2
  have heq : ∫ y, ((y : ℍ[ℝ]).imI ^ 2 + ((y : ℍ[ℝ]).imJ ^ 2 + (y : ℍ[ℝ]).imK ^ 2)) * fc κ y ∂σ =
      ∫ y, (2 * (1 - (y : ℍ[ℝ]).re) + -1 * (1 - (y : ℍ[ℝ]).re) ^ 2) * fc κ y ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by beta_reduce; rw [← add_assoc, hpt y]; ring)
  have a1 : ∫ y, (1 - (y : ℍ[ℝ]).re) ^ 2 * fc κ y ∂σ = ∫ y, vr y ^ 2 * fc κ y ∂σ := rfl
  have a2 : ∫ y, (1 - (y : ℍ[ℝ]).re) * fc κ y ∂σ = ∫ y, vr y * fc κ y ∂σ := rfl
  linear_combination -L3 + heq + L2 - E_JJ κ - E_KK κ + 2 * a2 - a1

/-- The constant of the radial lower bound. -/
def c0 : ℝ := Real.exp (-(3 / 2)) / (2 * √2)

lemma c0_pos : 0 < c0 := by unfold c0; positivity

/-- **Transverse lower bound**: `E[y_I²] ≥ c₀/(3κ)` once `κ ≥ 2` and `κ ≥ 16 e⁻² K / c₀`. -/
theorem Ey2_lower (hκ2 : 2 ≤ κ) (hκK : 16 * Real.exp (-2) * K / c0 ≤ κ) :
    c0 / κ / 3 ≤ ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ := by
  have hκ0 : 0 < κ := by linarith
  have hlow : c0 / κ ≤ ∫ y, vr y * fc κ y ∂σ := Ev_lower hκ2
  have hup := Ev2_upper (κ := κ) (by linarith)
  have h3 := three_EI κ
  have hA : 16 * Real.exp (-2) * K ≤ κ * c0 := by rwa [div_le_iff₀ c0_pos] at hκK
  have hB : 16 * Real.exp (-2) * K / κ ^ 2 ≤ c0 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ0]; nlinarith
  linarith

/-! ### The variance of the realized deviation -/

lemma stoch_cont (J0 J1 J2 R : ℝ) : Continuous (stoch J0 J1 J2 R) := by unfold stoch; fun_prop

/-- **No deterministic shift removes the injection**: for every constant `c`,
`E[(c + stoch)²] ≥ (R² + J₁² + J₂²) E[y_I²]`. -/
theorem dev_lower (hκ : 1 ≤ κ) (J0 J1 J2 R c : ℝ) :
    (R ^ 2 + J1 ^ 2 + J2 ^ 2) * ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ ≤
      ∫ y, (c + stoch J0 J1 J2 R y) ^ 2 * fc κ y ∂σ := by
  let cs : Fin 3 → ℝ := ![c ^ 2, 2 * c, 1]
  let fs : Fin 3 → ℍ[ℝ] → ℝ := ![fun _ => 1, stoch J0 J1 J2 R, fun q => stoch J0 J1 J2 R q ^ 2]
  have hfs : ∀ i, Continuous (fs i) := by
    intro i; fin_cases i
    · exact continuous_const
    · exact stoch_cont J0 J1 J2 R
    · exact (stoch_cont J0 J1 J2 R).pow 2
  have e : ∀ y : S3, (c + stoch J0 J1 J2 R y) ^ 2 * fc κ y =
      (∑ i, cs i * fs i (y : ℍ[ℝ])) * fc κ y := fun y => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  simp_rw [e]
  rw [int_sum Finset.univ cs fs hfs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul]
  rw [fc_int hκ, mean_stoch, stoch_second]
  have hJ := Ev_sq_le hκ
  nlinarith [sq_nonneg (c - J0 * ∫ y, vr y * fc κ y ∂σ), sq_nonneg J0]

/-- **Realized color-`J` deviation** of the matched update:
`ε_J = ε_det,J + stoch(J_J, J_K, J_I, J_re)(cyc y)`. -/
theorem realized_epsJ (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : 0 < ‖sq U e‖) (y : ℍ[ℝ]) :
    ((cq e U - cq e U') * y).imJ - center (comp U 1 - comp U' 1) e =
      epsDet U U' e 1 + stoch (Jc U U' e 1) (Jc U U' e 2) (Jc U U' e 0) (Jre U U' e) (cycf y) := by
  have hI := dIm_exact hn U U' e 0 (D_ne hn e) hs
  have hJ := dIm_exact hn U U' e 1 (D_ne hn e) hs
  have hK := dIm_exact hn U U' e 2 (D_ne hn e) hs
  have hR := re_exact hn U U' e hs
  simp only [imL, LinearMap.coe_mk, AddHom.coe_mk] at hI hJ hK
  rw [reL_apply, reL_apply] at hR
  obtain ⟨_, m2, _⟩ := im_mul_split (cq e U - cq e U') y
  rw [m2]
  simp only [Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_sub]
  rw [hI, hJ, hK, hR, Jc_center U U' e 1 hs]
  simp only [stoch, cycf, mkq_re, mkq_imI, mkq_imJ, mkq_imK]
  ring

/-- **Cartan-to-off-Cartan injection, variance form**: for every deterministic `m`,
`E[(ε_J - m)²] ≥ (J_re² + J_K² + J_I²) c₀/(3κ)`. -/
theorem cartan_inject (hn : 2 ≤ (n : ℕ)) (hκ2 : 2 ≤ κ) (hκK : 16 * Real.exp (-2) * K / c0 ≤ κ)
    (U U' : Config SUtwo n) (e : Edge (Site n)) (hs : 0 < ‖sq U e‖) (m : ℝ) :
    (Jre U U' e ^ 2 + Jc U U' e 2 ^ 2 + Jc U U' e 0 ^ 2) * (c0 / κ / 3) ≤
      ∫ y, (((cq e U - cq e U') * (y : ℍ[ℝ])).imJ - center (comp U 1 - comp U' 1) e - m) ^ 2 *
        fc κ y ∂σ := by
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  set S := stoch (Jc U U' e 1) (Jc U U' e 2) (Jc U U' e 0) (Jre U U' e)
  have hiso := iso_inv cyc (fun q => rfl) κ (fun q => (epsDet U U' e 1 - m + S q) ^ 2)
  have hW : 0 ≤ Jre U U' e ^ 2 + Jc U U' e 2 ^ 2 + Jc U U' e 0 ^ 2 := by positivity
  calc (Jre U U' e ^ 2 + Jc U U' e 2 ^ 2 + Jc U U' e 0 ^ 2) * (c0 / κ / 3)
      ≤ (Jre U U' e ^ 2 + Jc U U' e 2 ^ 2 + Jc U U' e 0 ^ 2) *
          ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ :=
        mul_le_mul_of_nonneg_left (Ey2_lower hκ2 hκK) hW
    _ ≤ ∫ y, (epsDet U U' e 1 - m + S y) ^ 2 * fc κ y ∂σ :=
        dev_lower hκ1 (Jc U U' e 1) (Jc U U' e 2) (Jc U U' e 0) (Jre U U' e) _
    _ = ∫ y, (epsDet U U' e 1 - m + S (cyc y)) ^ 2 * fc κ y ∂σ := hiso.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => by
        have hc : cyc (y : ℍ[ℝ]) = cycf y := rfl
        simp only [S]
        rw [hc, realized_epsJ hn U U' e hs]
        ring)

/-- **Expected curl-energy increase at the actual link**: with `A = A^J - A'^J`, the expected curl
energy of the matched update (only link `e` changed, common exterior) satisfies
`E[Q(A with A_e := Im_J((c - c') y))] ≥ Q A - L_e²/D_e + D_e (J_re² + J_K² + J_I²) c₀/(3κ)`. -/
theorem energy_inject (hn : 2 ≤ (n : ℕ)) (hκ2 : 2 ≤ κ) (hκK : 16 * Real.exp (-2) * K / c0 ≤ κ)
    (U U' : Config SUtwo n) (e : Edge (Site n)) (hs : 0 < ‖sq U e‖) :
    Q (comp U 1 - comp U' 1) - L (comp U 1 - comp U' 1) e ^ 2 / D e +
        D e * ((Jre U U' e ^ 2 + Jc U U' e 2 ^ 2 + Jc U U' e 0 ^ 2) * (c0 / κ / 3)) ≤
      ∫ y, Q (Function.update (comp U 1 - comp U' 1) e (((cq e U - cq e U') * (y : ℍ[ℝ])).imJ)) *
        fc κ y ∂σ := by
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  set A := comp U 1 - comp U' 1
  set g : ℍ[ℝ] → ℝ := fun q => (((cq e U - cq e U') * q).imJ - center A e) ^ 2
  have hg : Continuous g := by
    simp only [g]
    exact ((Quaternion.continuous_imJ.comp (continuous_const.mul continuous_id)).sub
      continuous_const).pow 2
  have hD : 0 ≤ D e := by rw [D_through hn]; positivity
  let cs : Fin 2 → ℝ := ![Q A - L A e ^ 2 / D e, D e]
  let fs : Fin 2 → ℍ[ℝ] → ℝ := ![fun _ => 1, g]
  have hfs : ∀ i, Continuous (fs i) := by
    intro i; fin_cases i
    · exact continuous_const
    · exact hg
  have e1 : ∀ y : S3, Q (Function.update A e (((cq e U - cq e U') * (y : ℍ[ℝ])).imJ)) * fc κ y =
      (∑ i, cs i * fs i (y : ℍ[ℝ])) * fc κ y := fun y => by
    have hq := Q_eps A e (((cq e U - cq e U') * (y : ℍ[ℝ])).imJ - center A e) (D_ne hn e)
    rw [add_sub_cancel] at hq
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
      Matrix.cons_val_succ, g, hq]
    ring
  have hint : ∫ y, Q (Function.update A e (((cq e U - cq e U') * (y : ℍ[ℝ])).imJ)) * fc κ y ∂σ =
      Q A - L A e ^ 2 / D e + D e * ∫ y, g (y : ℍ[ℝ]) * fc κ y ∂σ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), int_sum Finset.univ cs fs hfs]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, one_mul]
    rw [fc_int hκ1, mul_one]
  rw [hint]
  have hc := cartan_inject hn hκ2 hκK U U' e hs 0
  simp only [sub_zero] at hc
  have : D e * ((Jre U U' e ^ 2 + Jc U U' e 2 ^ 2 + Jc U U' e 0 ^ 2) * (c0 / κ / 3)) ≤
      D e * ∫ y, g (y : ℍ[ℝ]) * fc κ y ∂σ := mul_le_mul_of_nonneg_left hc hD
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
