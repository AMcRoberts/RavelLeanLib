import Foundations.Substitutions.WilsonTick.Exterior

/-! A block sweep in the gauge-invariant curl energy, with the exact signed remainder.

The link-square distance charges gauge and slow modes. Here the replica difference `D` (one color)
is measured by the gauge-invariant curl energy `Q(D) = ‖d₁ D‖²` (`Linear.Q_gauge`: gauge directions
cost nothing; `SmoothMode`: slow modes cost `O(m⁻²)`).

**Quadratic model, exact.**
* `Q_eps`: updating link `e` to `center(D)_e + ε` changes the energy by exactly
  `-(d₁ᵀ d₁ D)_e² / D_e + D_e ε²` (from `Linear.Q_update`).
* `sweep`, `sweepLoss`, `sweep_energy`: for any ordered sweep `(e₁, ε₁), …, (e_N, ε_N)`,
  `Q(D_N) = Q(D₀) - Σ_k [ (d₁ᵀ d₁ D_{k-1})_{e_k}² / D_{e_k} - D_{e_k} ε_k² ]` (realized losses, each
  computed on the current field). `sweep_off`: links outside the sweep (the common exterior) are not
  changed. With `ε ≡ 0` (synchronous matched noise in the flat quadratic model) the energy decreases
  by exactly the realized losses (`sweep_exact_loss`).

**The actual paired Wilson update: the realized `ε`, exactly.** With shared noise `y` the new color-`a`
difference at `e` is `Im_a((c - c') y)`:
* `epsDet`, `Jc_center`: `Im_a c - Im_a c' = center(A^a - A'^a)_e + ε_det`, with
  `ε_det = ((D_e - ‖s‖) center − (ρ - ρ') − (‖s‖ - ‖s'‖) Im_a c') / ‖s‖` (coefficient defect, nonlinear
  face remainders, radial tilt).
* `im_mul_split`: `Im_a(w y) = Re y · Im_a w + Re w · Im_a y + (Im w × Im y)_a`.
* `realized_eps`: the realized deviation from the signed center is
  `ε_a = ε_det + (Re y - 1) J_a + J_re Im_a y + (J × Im y)_a` (multiplicative noise / relative holonomy).

**Noise moments of the centered draw.**
* `odd_mean`: `E[Im_a y] = 0` (conjugation symmetry of the sphere measure);
* `im_sq_le`: `|Im y|² ≤ 2 v`, `v = 1 - Re y`; `mean_v`: `E[v] ≤ 2K/κ`.
So the stochastic part of `ε` has second moment `O(|J|²/κ) = O(|J|² / β)`, to be compared with the
linear loss, which for the smooth slow mode is `O(m⁻²)` relative to `Q` (`SmoothMode`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere sphere_isometry)
open Foundations.Substitutions.WilsonTick.Radial (K)

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### The quadratic model: exact sweep identity -/

/-- **One step**: `Q(D with D_e := center + ε) = Q(D) - L_e²/D_e + D_e ε²`. -/
theorem Q_eps (A : Edge (Site n) → ℝ) (e : Edge (Site n)) (ε : ℝ) (hD : D e ≠ 0) :
    Q (Function.update A e (center A e + ε)) = Q A - L A e ^ 2 / D e + D e * ε ^ 2 := by
  rw [Q_update]
  unfold center
  field_simp
  ring

/-- The sweep: each step sets `D_e := center(D)_e + ε` on the current field. -/
def sweep : (Edge (Site n) → ℝ) → List (Edge (Site n) × ℝ) → (Edge (Site n) → ℝ)
  | A, [] => A
  | A, (e, ε) :: rest => sweep (Function.update A e (center A e + ε)) rest

/-- The realized net loss of a sweep. -/
def sweepLoss : (Edge (Site n) → ℝ) → List (Edge (Site n) × ℝ) → ℝ
  | _, [] => 0
  | A, (e, ε) :: rest => (L A e ^ 2 / D e - D e * ε ^ 2) +
      sweepLoss (Function.update A e (center A e + ε)) rest

/-- **Exact sweep identity**: `Q(D_N) = Q(D₀) - Σ_k (L_k²/D_k - D_k ε_k²)`. -/
theorem sweep_energy (hn : 2 ≤ (n : ℕ)) (A : Edge (Site n) → ℝ) (steps : List (Edge (Site n) × ℝ)) :
    Q (sweep A steps) = Q A - sweepLoss A steps := by
  induction steps generalizing A with
  | nil => simp [sweep, sweepLoss]
  | cons st rest ih =>
    obtain ⟨e, ε⟩ := st
    simp only [sweep, sweepLoss]
    rw [ih, Q_eps A e ε (D_ne hn e)]
    ring

/-- Links outside the sweep (the common exterior) are not changed. -/
theorem sweep_off (A : Edge (Site n) → ℝ) (steps : List (Edge (Site n) × ℝ)) (l : Edge (Site n))
    (hl : ∀ st ∈ steps, st.1 ≠ l) : sweep A steps l = A l := by
  induction steps generalizing A with
  | nil => rfl
  | cons st rest ih =>
    obtain ⟨e, ε⟩ := st
    simp only [sweep]
    rw [ih _ (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
    exact Function.update_of_ne (Ne.symm (hl (e, ε) List.mem_cons_self)) _ _

/-- The realized linear loss with `ε ≡ 0`. -/
def linLoss : (Edge (Site n) → ℝ) → List (Edge (Site n)) → ℝ
  | _, [] => 0
  | A, e :: rest => L A e ^ 2 / D e + linLoss (Function.update A e (center A e)) rest

/-- **Synchronous matched noise, flat quadratic model**: the curl energy decreases by exactly the
realized losses `Σ (d₁ᵀ d₁ D)_e² / D_e`. -/
theorem sweep_exact_loss (hn : 2 ≤ (n : ℕ)) (A : Edge (Site n) → ℝ) (es : List (Edge (Site n))) :
    Q (sweep A (es.map fun e => (e, 0))) = Q A - linLoss A es := by
  rw [sweep_energy hn]
  congr 1
  induction es generalizing A with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, sweepLoss, linLoss, add_zero]
    rw [ih]; ring

lemma linLoss_nonneg (hn : 2 ≤ (n : ℕ)) (A : Edge (Site n) → ℝ) (es : List (Edge (Site n))) :
    0 ≤ linLoss A es := by
  induction es generalizing A with
  | nil => exact le_refl _
  | cons e rest ih =>
    have hD : 0 < D e := by rw [D_through hn]; exact_mod_cast (through_nonempty e).card_pos
    exact add_nonneg (div_nonneg (sq_nonneg _) hD.le) (ih _)

/-- **Energy bound with injection**: `Q(D_N) ≤ Q(D₀) + Σ_k D_k ε_k²` minus the (nonnegative) linear
losses; the net injection is the only term that can increase the gauge-invariant energy. -/
theorem sweep_inject (hn : 2 ≤ (n : ℕ)) (A : Edge (Site n) → ℝ) (steps : List (Edge (Site n) × ℝ)) :
    Q (sweep A steps) ≤ Q A + (steps.map fun st => D st.1 * st.2 ^ 2).sum := by
  rw [sweep_energy hn]
  suffices h : -(steps.map fun st => D st.1 * st.2 ^ 2).sum ≤ sweepLoss A steps by linarith
  induction steps generalizing A with
  | nil => simp [sweepLoss]
  | cons st rest ih =>
    obtain ⟨e, ε⟩ := st
    simp only [List.map_cons, List.sum_cons, sweepLoss]
    have hD : 0 < D e := by rw [D_through hn]; exact_mod_cast (through_nonempty e).card_pos
    have := ih (Function.update A e (center A e + ε))
    have h0 : 0 ≤ L A e ^ 2 / D e := div_nonneg (sq_nonneg _) hD.le
    linarith

/-! ### The actual paired update: the realized deviation from the signed center -/

/-- The deterministic signed remainder. -/
def epsDet (U U' : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) : ℝ :=
  ((D e - ‖sq U e‖) * center (comp U a - comp U' a) e - (rho U e a - rho U' e a) -
    (‖sq U e‖ - ‖sq U' e‖) * imL a (cq e U')) / ‖sq U e‖

/-- `J_a = center(A^a - A'^a)_e + ε_det` (exact). -/
theorem Jc_center (U U' : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) (hs : 0 < ‖sq U e‖) :
    Jc U U' e a = center (comp U a - comp U' a) e + epsDet U U' e a := by
  unfold Jc epsDet
  field_simp
  ring

/-- Imaginary components of a product. -/
lemma im_mul_split (w y : ℍ[ℝ]) :
    (w * y).imI = y.re * w.imI + w.re * y.imI + (w.imJ * y.imK - w.imK * y.imJ) ∧
    (w * y).imJ = y.re * w.imJ + w.re * y.imJ + (w.imK * y.imI - w.imI * y.imK) ∧
    (w * y).imK = y.re * w.imK + w.re * y.imK + (w.imI * y.imJ - w.imJ * y.imI) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- **Realized deviation in color `I`** of the matched update from the signed center:
`ε_I = ε_det + (Re y - 1) J_I + J_re Im_I y + (J × Im y)_I`. -/
theorem realized_eps (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : 0 < ‖sq U e‖) (y : ℍ[ℝ]) :
    ((cq e U - cq e U') * y).imI - center (comp U 0 - comp U' 0) e =
      epsDet U U' e 0 + (y.re - 1) * Jc U U' e 0 + Jre U U' e * y.imI +
        (Jc U U' e 1 * y.imK - Jc U U' e 2 * y.imJ) := by
  have hI := dIm_exact hn U U' e 0 (D_ne hn e) hs
  have hJ := dIm_exact hn U U' e 1 (D_ne hn e) hs
  have hK := dIm_exact hn U U' e 2 (D_ne hn e) hs
  have hR := re_exact hn U U' e hs
  simp only [imL, LinearMap.coe_mk, AddHom.coe_mk] at hI hJ hK
  rw [reL_apply, reL_apply] at hR
  obtain ⟨m1, _, _⟩ := im_mul_split (cq e U - cq e U') y
  rw [m1]
  simp only [Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_sub]
  rw [hI, hJ, hK, hR, Jc_center U U' e 0 hs]
  ring

/-! ### Noise moments of the centered draw -/

/-- Conjugation as a linear isometry. -/
def starIso : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' c q := Quaternion.star_smul c q
  left_inv := star_star
  right_inv := star_star
  norm_map' := _root_.norm_star

lemma star_emb : MeasurableEmbedding (onSphere starIso) := by
  have hcont : Continuous (onSphere starIso) :=
    (starIso.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (onSphere starIso) := fun x y h => by
    apply Subtype.ext
    exact starIso.injective (congr_arg Subtype.val h)
  exact (hcont.isClosedEmbedding hinj).measurableEmbedding

/-- **No transverse drift**: `∫ Im_a y · w(Re y) dσ = 0`. -/
theorem odd_mean (a : Fin 3) (w : ℝ → ℝ) :
    ∫ y, imL a (y : ℍ[ℝ]) * w (y : ℍ[ℝ]).re ∂σ = 0 := by
  have h := (sphere_isometry starIso).integral_comp star_emb
    (fun y : S3 => imL a (y : ℍ[ℝ]) * w (y : ℍ[ℝ]).re)
  have e : ∀ y : S3, imL a ((onSphere starIso y : S3) : ℍ[ℝ]) * w ((onSphere starIso y : S3) : ℍ[ℝ]).re =
      -(imL a (y : ℍ[ℝ]) * w (y : ℍ[ℝ]).re) := fun y => by
    have hv : ((onSphere starIso y : S3) : ℍ[ℝ]) = star (y : ℍ[ℝ]) := rfl
    rw [hv, imL_star]
    have : (star (y : ℍ[ℝ])).re = (y : ℍ[ℝ]).re := by simp
    rw [this]; ring
  simp_rw [e, integral_neg] at h
  linarith

/-- `|Im y|² ≤ 2 v` for unit `y`. -/
lemma im_sq_le (y : S3) :
    (y : ℍ[ℝ]).imI ^ 2 + (y : ℍ[ℝ]).imJ ^ 2 + (y : ℍ[ℝ]).imK ^ 2 ≤ 2 * vr y := by
  have h := SU2.norm_sq_eq (y : ℍ[ℝ])
  rw [unit_of y] at h
  have hre : |(y : ℍ[ℝ]).re| ≤ 1 := by
    have := re_le (y : ℍ[ℝ]); rwa [unit_of y] at this
  unfold vr
  nlinarith [abs_le.mp hre]

/-- **Radial mean of the centered draw**: `E[v] ≤ 2K/κ`. -/
theorem mean_v {κ : ℝ} (hκ : 1 ≤ κ) : ∫ y, vr y * fc κ y ∂σ ≤ 2 * K / κ := by
  have h := cond_mean 1 (by simp) hκ
  simp only [inner_one] at h
  have hZ := Zc_pos hκ
  have hκ0 : 0 < κ := by linarith
  have e : ∫ y, vr y * fc κ y ∂σ =
      (∫ x, κ * (1 - (x : ℍ[ℝ]).re) * Real.exp (κ * (x : ℍ[ℝ]).re) ∂σ) / (κ * Zc κ) := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [vr, fc]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have : (2 * K / κ) * (κ * Zc κ) = 2 * K * Zc κ := by field_simp
  rw [this]
  exact h

/-! ### Size of the stochastic (relative-holonomy) part -/

/-- The stochastic part of the realized deviation in color `I`. -/
def stoch (J0 J1 J2 R : ℝ) (y : ℍ[ℝ]) : ℝ :=
  (y.re - 1) * J0 + R * y.imI + (J1 * y.imK - J2 * y.imJ)

lemma vr_le_two (y : S3) : vr y ≤ 2 := by
  have := re_le (y : ℍ[ℝ]); rw [unit_of y] at this
  unfold vr; linarith [(abs_le.mp this).1]

/-- **Pointwise**: `stoch² ≤ 12 v (J₀² + J₁² + J₂² + R²)`. -/
theorem stoch_sq (J0 J1 J2 R : ℝ) (y : S3) :
    stoch J0 J1 J2 R y ^ 2 ≤ 12 * vr y * (J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2) := by
  have hv0 := vr_nonneg y
  have hv2 := vr_le_two y
  have him := im_sq_le y
  set a := (y : ℍ[ℝ]).imI; set b := (y : ℍ[ℝ]).imJ; set c := (y : ℍ[ℝ]).imK
  have hre : ((y : ℍ[ℝ]).re - 1) ^ 2 = vr y ^ 2 := by unfold vr; ring
  have h1 : ((y : ℍ[ℝ]).re - 1) ^ 2 ≤ 2 * vr y := by rw [hre]; nlinarith
  have ha : a ^ 2 ≤ 2 * vr y := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hbc : b ^ 2 + c ^ 2 ≤ 2 * vr y := by nlinarith [sq_nonneg a]
  have hcross : (J1 * c - J2 * b) ^ 2 ≤ (J1 ^ 2 + J2 ^ 2) * (b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (J1 * b + J2 * c)]
  have h3 : ∀ p q r : ℝ, (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
  unfold stoch
  refine (h3 _ _ _).trans ?_
  have e1 : (((y : ℍ[ℝ]).re - 1) * J0) ^ 2 ≤ 2 * vr y * J0 ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have e2 : (R * a) ^ 2 ≤ 2 * vr y * R ^ 2 := by
    rw [mul_pow, mul_comm (R ^ 2)]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have e3 : (J1 * c - J2 * b) ^ 2 ≤ 2 * vr y * (J1 ^ 2 + J2 ^ 2) := by
    refine hcross.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbc (by positivity)
  nlinarith

/-- **Conditional second moment of the stochastic part**:
`E[stoch²] ≤ 24 K (J₀² + J₁² + J₂² + R²) / κ` under the centered conditional law. -/
theorem stoch_moment {κ : ℝ} (hκ : 1 ≤ κ) (J0 J1 J2 R : ℝ) :
    ∫ y, stoch J0 J1 J2 R y ^ 2 * fc κ y ∂σ ≤
      24 * K * (J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2) / κ := by
  have hcs : Continuous fun y : S3 => stoch J0 J1 J2 R y ^ 2 * fc κ y := by
    unfold stoch
    exact ((((Quaternion.continuous_re.comp continuous_subtype_val).sub continuous_const).mul
      continuous_const).add ((continuous_const.mul
      (Quaternion.continuous_imI.comp continuous_subtype_val))) |>.add
      ((continuous_const.mul (Quaternion.continuous_imK.comp continuous_subtype_val)).sub
      (continuous_const.mul (Quaternion.continuous_imJ.comp continuous_subtype_val)))).pow 2 |>.mul
      (fc_cont κ)
  have hcv : Continuous fun y : S3 => 12 * (J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2) * (vr y * fc κ y) :=
    continuous_const.mul (vr_cont.mul (fc_cont κ))
  have hJ : 0 ≤ J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2 := by positivity
  calc ∫ y, stoch J0 J1 J2 R y ^ 2 * fc κ y ∂σ
      ≤ ∫ y, 12 * (J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2) * (vr y * fc κ y) ∂σ :=
        integral_mono (integrable_cont hcs) (integrable_cont hcv) fun y => by
          have := stoch_sq J0 J1 J2 R y
          have hf := fc_nonneg hκ y
          nlinarith [mul_le_mul_of_nonneg_right this hf]
    _ = 12 * (J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2) * ∫ y, vr y * fc κ y ∂σ := integral_const_mul _ _
    _ ≤ 12 * (J0 ^ 2 + J1 ^ 2 + J2 ^ 2 + R ^ 2) * (2 * K / κ) :=
        mul_le_mul_of_nonneg_left (mean_v hκ) (by positivity)
    _ = _ := by ring

/-- **Realized deviation, size**: `ε_I² ≤ 2 ε_det² + 24 v (|J|² + J_re²)`. -/
theorem realized_eps_sq (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : 0 < ‖sq U e‖) (y : S3) :
    (((cq e U - cq e U') * y).imI - center (comp U 0 - comp U' 0) e) ^ 2 ≤
      2 * epsDet U U' e 0 ^ 2 + 24 * vr y *
        (Jc U U' e 0 ^ 2 + Jc U U' e 1 ^ 2 + Jc U U' e 2 ^ 2 + Jre U U' e ^ 2) := by
  rw [realized_eps hn U U' e hs]
  have hs2 := stoch_sq (Jc U U' e 0) (Jc U U' e 1) (Jc U U' e 2) (Jre U U' e) y
  unfold stoch at hs2
  nlinarith [sq_nonneg (epsDet U U' e 0 - ((((y : ℍ[ℝ]).re - 1) * Jc U U' e 0 +
    Jre U U' e * (y : ℍ[ℝ]).imI + (Jc U U' e 1 * (y : ℍ[ℝ]).imK - Jc U U' e 2 * (y : ℍ[ℝ]).imJ))))]

end

end Foundations.Substitutions.WilsonTick.Orient
