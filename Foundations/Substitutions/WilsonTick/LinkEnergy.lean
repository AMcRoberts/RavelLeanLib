import Foundations.Substitutions.WilsonTick.LossPrice
import Foundations.Substitutions.WilsonTick.BridgeVariance
import Foundations.Substitutions.WilsonTick.Curvature

/-! The fast loss of the singlet link energy under the actual Wilson law, at order `β⁻²`.

`fe e U = Σ_{p ∋ e} price_p(U)` is gauge invariant (a sum of plaquette class functions).

* `blockMean_link`: the one-link block mean is the exact conditional sphere law,
  `E_e g (W) = ∫ g(W[e ↦ Φ x]) e^{β⟨x, s̄⟩} dσ / ∫ e^{β⟨x, s̄⟩} dσ`, `s = sq W e`.
* `fe_update`: `fe e (W[e ↦ Φ x]) = |through e| - ⟨x, s̄⟩` (exact).
* `varE_lower`: if `β‖s‖ ≥ 1`, the conditional variance is `≥ e⁻¹/(2048 β²)`, for every exterior
  (no dependence on the frustration `|through e| - ‖s‖`).
* `varE_upper`: for every exterior, the conditional variance is `≤ max(8K, 4)/β²`.
* `fast_upper`, `fast_lower`: integrated, uniformly in the volume, for `β ≥ 2`,
  `e⁻¹/(2048 β²) (1 - 48 R(β)) ≤ ‖Q_e fe‖² ≤ max(8K,4)/β²`.

This replaces, for the singlet energy, the first-moment comparison of `LossPrice`
(`‖Q_e f‖² ≤ C R(β)`, order `log β / β`), which loses a factor `β log β` against the true order.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-- The singlet link energy. -/
def fe (e : Edge (Site n)) (U : Cf) : ℝ := ∑ p ∈ through e, SUtwo.price (faceValue U p)

lemma fe_cont (e : Edge (Site n)) : Continuous (fe (n := n) e) :=
  continuous_finset_sum _ fun p _ => face_cont p

lemma fe_nonneg (e : Edge (Site n)) (U : Cf) : 0 ≤ fe e U :=
  Finset.sum_nonneg fun p _ => (SUtwo.price_range _).1

lemma energy_fe (U : Cf) (e : Edge (Site n)) : energy U = Eout U e + fe e U := by
  classical
  unfold energy Eout fe
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => p ∈ through e)]
  have hf : univ.filter (fun p => p ∈ through e) = through e := by ext p; simp
  rw [hf, add_comm]

lemma fe_update (hn : 2 ≤ (n : ℕ)) (U : Cf) (e : Edge (Site n)) (x : S3) :
    fe e (Function.update U e (Φ x)) = (through e).card - inner ℝ (x : ℍ[ℝ]) (star (sq U e)) := by
  have h1 := energy_update hn U e (Φ x)
  rw [pairing_Φ x (sq U e) _ (stapleSum_q U e)] at h1
  have h2 := energy_fe (Function.update U e (Φ x)) e
  rw [Eout_update] at h2
  linarith

lemma merge_single (W U : Cf) (e : Edge (Site n)) : merge {e} W U = Function.update W e (U e) := by
  classical
  funext e'
  by_cases h : e' = e
  · subst h; simp [merge]
  · simp [merge, h]

lemma update_merge (W : Cf) (e : Edge (Site n)) (u : SUtwo.El) :
    Function.update W e u = merge {e} W (Function.update W e u) := by
  rw [merge_single, Function.update_self]

lemma link_int (e : Edge (Site n)) {h : SUtwo.El → ℝ} (hh : Continuous h) :
    ∫ U, h (U e) ∂prior SUtwo n = ∫ u, h u ∂SUtwo.probHaar := by
  have hev := measurePreserving_eval (fun _ : Edge (Site n) => SUtwo.probHaar) e
  have key := integral_map (μ := Measure.pi fun _ : Edge (Site n) => SUtwo.probHaar)
    hev.measurable.aemeasurable (f := h) hh.aestronglyMeasurable
  rw [hev.map_eq] at key
  exact key.symm

/-- The one-link conditional weight. -/
def wt (β : ℝ) (e : Edge (Site n)) (W : Cf) (x : S3) : ℝ :=
  Real.exp (β * inner ℝ (x : ℍ[ℝ]) (star (sq W e)))

lemma wt_cont (β : ℝ) (e : Edge (Site n)) (W : Cf) : Continuous (wt β e W) := by
  unfold wt; fun_prop

lemma wt_pos (β : ℝ) (e : Edge (Site n)) (W : Cf) (x : S3) : 0 < wt β e W x := Real.exp_pos _

lemma sphere_int {g : S3 → ℝ} (hg : Continuous g) : Integrable g σ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Zw_pos (β : ℝ) (e : Edge (Site n)) (W : Cf) : 0 < ∫ x, wt β e W x ∂σ := by
  have h := Real.add_one_le_exp (0 : ℝ)
  have hpos : ∀ x, Real.exp (-(|β| * ‖sq W e‖)) ≤ wt β e W x := fun x => by
    unfold wt
    apply Real.exp_le_exp.mpr
    have h1 := abs_real_inner_le_norm (x : ℍ[ℝ]) (star (sq W e))
    rw [unit_of x, _root_.norm_star, one_mul] at h1
    have h3 : |β * inner ℝ (x : ℍ[ℝ]) (star (sq W e))| ≤ |β| * ‖sq W e‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    linarith [(abs_le.mp h3).1]
  have hσ := σ_univ_pos
  calc (0 : ℝ) < ∫ _x, Real.exp (-(|β| * ‖sq W e‖)) ∂σ := by
        rw [integral_const, smul_eq_mul]; exact mul_pos hσ (Real.exp_pos _)
    _ ≤ ∫ x, wt β e W x ∂σ :=
        integral_mono (sphere_int continuous_const) (sphere_int (wt_cont β e W)) hpos

/-- **The one-link block mean is the exact conditional sphere law.** -/
theorem blockMean_link (hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) {g : Cf → ℝ}
    (hg : Continuous g) (W : Cf) :
    blockMean β {e} g W =
      (∫ x, g (Function.update W e (Φ x)) * wt β e W x ∂σ) / ∫ x, wt β e W x ∂σ := by
  have hp : ∀ x : S3, (SUtwo.mat (Φ x) * stapleSum W e).trace.re / SUtwo.repDim =
      inner ℝ (x : ℍ[ℝ]) (star (sq W e)) := fun x => pairing_Φ x _ _ (stapleSum_q W e)
  have hnum : ∀ {h : Cf → ℝ}, Continuous h →
      ∫ U, h (merge {e} W U) * bare β (merge {e} W U) ∂prior SUtwo n =
        (σ Set.univ).toReal⁻¹ * Real.exp (-β * (Eout W e + (through e).card)) *
          ∫ x, h (Function.update W e (Φ x)) * wt β e W x ∂σ := by
    intro h hh
    simp_rw [merge_single W _ e]
    have hu : Continuous fun u : SUtwo.El => Function.update W e u :=
      continuous_const.update e continuous_id
    have hc : Continuous fun u : SUtwo.El =>
        h (Function.update W e u) * bare β (Function.update W e u) :=
      (hh.comp hu).mul ((bare_cont β).comp hu)
    rw [link_int e (h := fun u => h (Function.update W e u) * bare β (Function.update W e u)) hc,
      haar_integral]
    simp_rw [bare_update hn β W e, hp]
    have hx : ∀ x : S3, h (Function.update W e (Φ x)) * (Real.exp (-β * (Eout W e + (through e).card)) *
        Real.exp (β * inner ℝ (x : ℍ[ℝ]) (star (sq W e)))) =
        Real.exp (-β * (Eout W e + (through e).card)) * (h (Function.update W e (Φ x)) * wt β e W x) :=
      fun x => by simp only [wt]; ring
    simp_rw [hx]
    rw [integral_const_mul]; ring
  have hZ : ZB β {e} W = ∫ U, (fun _ : Cf => (1 : ℝ)) (merge {e} W U) * bare β (merge {e} W U)
      ∂prior SUtwo n := by simp [ZB]
  unfold blockMean
  rw [hZ, hnum hg, hnum (h := fun _ => (1 : ℝ)) continuous_const]
  simp only [one_mul]
  have hac : (σ Set.univ).toReal⁻¹ * Real.exp (-β * (Eout W e + (through e).card)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero σ_univ_pos.ne') (Real.exp_pos _).ne'
  rw [mul_div_mul_left _ _ hac]

/-- The conditional variance of the singlet link energy. -/
def varE (β : ℝ) (e : Edge (Site n)) (W : Cf) : ℝ :=
  blockMean β {e} (fun U => (fe e U - blockMean β {e} (fe e) U) ^ 2) W

lemma varE_cont (β : ℝ) (e : Edge (Site n)) : Continuous (varE (n := n) β e) :=
  blockMean_cont β {e} (((fe_cont e).sub (blockMean_cont β {e} (fe_cont e))).pow 2)

/-- The conditional energy profile `F(x) = |through e| - ⟨x, s̄⟩`. -/
def Fx (e : Edge (Site n)) (W : Cf) (x : S3) : ℝ :=
  (through e).card - inner ℝ (x : ℍ[ℝ]) (star (sq W e))

lemma Fx_cont (e : Edge (Site n)) (W : Cf) : Continuous (Fx e W) := by unfold Fx; fun_prop

lemma mean_eq (hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) (W : Cf) :
    blockMean β {e} (fe e) W = (∫ x, Fx e W x * wt β e W x ∂σ) / ∫ x, wt β e W x ∂σ := by
  rw [blockMean_link hn β e (fe_cont e) W]
  simp only [fe_update hn, Fx]

lemma varE_eq (hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) (W : Cf) :
    varE β e W = (∫ x, (Fx e W x - blockMean β {e} (fe e) W) ^ 2 * wt β e W x ∂σ) /
      ∫ x, wt β e W x ∂σ := by
  unfold varE
  rw [blockMean_link hn β e (g := fun U => (fe e U - blockMean β {e} (fe e) U) ^ 2)
    (((fe_cont e).sub (blockMean_cont β {e} (fe_cont e))).pow 2) W]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [fe_update hn, update_merge W e (Φ x), blockMean_merge, Fx]

lemma varE_nonneg (hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) (W : Cf) : 0 ≤ varE β e W := by
  rw [varE_eq hn]
  exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (wt_pos β e W x).le)
    (Zw_pos β e W).le

lemma star_eq (e : Edge (Site n)) (W : Cf) (hs : sq W e ≠ 0) :
    star (sq W e) = ‖sq W e‖ • cq e W := by
  have hr : ‖sq W e‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  unfold cq; rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- **Lower bound**, pointwise in the exterior, independent of the frustration. -/
theorem varE_lower (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) (W : Cf)
    (hκ : 1 ≤ β * ‖sq W e‖) :
    Real.exp (-1) / (2048 * β ^ 2) ≤ varE β e W := by
  set r := ‖sq W e‖ with hr
  have hs : sq W e ≠ 0 := by
    intro h; rw [hr, h, norm_zero, mul_zero] at hκ; linarith
  have hrpos : 0 < r := norm_pos_iff.mpr hs
  set c := cq e W
  have hc : ‖c‖ = 1 := cq_norm e W hs
  set m := blockMean β {e} (fe e) W with hm
  set m' := (m - (through e).card + r) / r
  have hin : ∀ x : S3, inner ℝ (x : ℍ[ℝ]) (star (sq W e)) = r * inner ℝ (x : ℍ[ℝ]) c := fun x => by
    rw [star_eq e W hs, real_inner_smul_right]
  have key := conditional_centered_radial_lower c hc hκ m'
  have e1 : ∀ x : S3, (Fx e W x - m) ^ 2 * wt β e W x =
      r ^ 2 * ((1 - inner ℝ (x : ℍ[ℝ]) c - m') ^ 2 *
        Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c)) := fun x => by
    simp only [Fx, wt, hin, m']
    rw [show β * (r * inner ℝ (x : ℍ[ℝ]) c) = β * r * inner ℝ (x : ℍ[ℝ]) c by ring]
    field_simp
    ring
  have e2 : ∀ x : S3, wt β e W x = Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c) := fun x => by
    simp only [wt, hin]; ring_nf
  rw [varE_eq hn, ← hm]
  simp_rw [e1, e2]
  rw [integral_const_mul, mul_div_assoc]
  calc Real.exp (-1) / (2048 * β ^ 2) = r ^ 2 * (Real.exp (-1) / (2048 * (β * r) ^ 2)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (sq_nonneg r)

/-- Weighted mean minimizes the weighted square deviation. -/
lemma wmean_min {F w : S3 → ℝ} (hF : Continuous F) (hw : Continuous w) (hZ : 0 < ∫ x, w x ∂σ) (a : ℝ) :
    ∫ x, (F x - (∫ y, F y * w y ∂σ) / ∫ y, w y ∂σ) ^ 2 * w x ∂σ ≤ ∫ x, (F x - a) ^ 2 * w x ∂σ := by
  set Z := ∫ y, w y ∂σ
  set m := (∫ y, F y * w y ∂σ) / Z
  have hmZ : ∫ y, F y * w y ∂σ = m * Z := by simp only [m]; field_simp
  have e : ∀ x, (F x - a) ^ 2 * w x =
      (F x - m) ^ 2 * w x + (2 * (m - a)) * (F x * w x) + (-(2 * (m - a) * m) + (m - a) ^ 2) * w x :=
    fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x => (F x - m) ^ 2 * w x) σ := sphere_int (((hF.sub continuous_const).pow 2).mul hw)
  have i2 : Integrable (fun x => (2 * (m - a)) * (F x * w x)) σ := sphere_int (continuous_const.mul (hF.mul hw))
  have i3 : Integrable (fun x => (-(2 * (m - a) * m) + (m - a) ^ 2) * w x) σ :=
    sphere_int (continuous_const.mul hw)
  rw [integral_add (f := fun x => (F x - m) ^ 2 * w x + 2 * (m - a) * (F x * w x))
    (g := fun x => (-(2 * (m - a) * m) + (m - a) ^ 2) * w x) (i1.add i2) i3,
    integral_add (f := fun x => (F x - m) ^ 2 * w x) (g := fun x => 2 * (m - a) * (F x * w x)) i1 i2, integral_const_mul, integral_const_mul, hmZ]
  nlinarith [sq_nonneg (m - a), hZ.le]

/-- **Upper bound**, pointwise in the exterior. -/
theorem varE_upper (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) (W : Cf) :
    varE β e W ≤ max (8 * K) 4 / β ^ 2 := by
  set r := ‖sq W e‖ with hr
  set Z := ∫ x, wt β e W x ∂σ
  have hZ : 0 < Z := Zw_pos β e W
  rw [varE_eq hn, mean_eq hn, div_le_iff₀ hZ]
  refine (wmean_min (Fx_cont e W) (wt_cont β e W) hZ ((through e).card - r)).trans ?_
  have hdev : ∀ x : S3, Fx e W x - ((through e).card - r) = r - inner ℝ (x : ℍ[ℝ]) (star (sq W e)) :=
    fun x => by simp only [Fx]; ring
  simp_rw [hdev]
  have hb : 0 < β ^ 2 := by positivity
  by_cases hκ : 1 ≤ β * r
  · -- radial moment
    have hs : sq W e ≠ 0 := by
      intro h; rw [hr, h, norm_zero, mul_zero] at hκ; linarith
    have hrpos : 0 < r := norm_pos_iff.mpr hs
    set c := cq e W
    have hc : ‖c‖ = 1 := cq_norm e W hs
    have hin : ∀ x : S3, inner ℝ (x : ℍ[ℝ]) (star (sq W e)) = r * inner ℝ (x : ℍ[ℝ]) c := fun x => by
      rw [star_eq e W hs, real_inner_smul_right]
    have hmom := cond_moment c hc hκ
    have hpt : ∀ x : S3, (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) ^ 2 * wt β e W x ≤
        8 / β ^ 2 * (Real.exp (β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) *
          Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c)) := fun x => by
      have hv : 0 ≤ 1 - inner ℝ (x : ℍ[ℝ]) c := by
        have := real_inner_le_norm (x : ℍ[ℝ]) c
        rw [unit_of x, hc, one_mul] at this; linarith
      set t := β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2
      have ht : 0 ≤ t := by positivity
      have hq := Real.quadratic_le_exp_of_nonneg ht
      have hw : wt β e W x = Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c) := by
        simp only [wt, hin]; ring_nf
      rw [hw, hin]
      have hE := Real.exp_pos (β * r * inner ℝ (x : ℍ[ℝ]) c)
      have hsq : (r - r * inner ℝ (x : ℍ[ℝ]) c) ^ 2 = 4 * t ^ 2 / β ^ 2 := by
        simp only [t]; field_simp; ring
      rw [hsq]
      have : 4 * t ^ 2 / β ^ 2 ≤ 8 / β ^ 2 * Real.exp t := by
        rw [div_le_iff₀ hb]
        have : 8 / β ^ 2 * Real.exp t * β ^ 2 = 8 * Real.exp t := by field_simp
        rw [this]; nlinarith
      have h5 := mul_le_mul_of_nonneg_right this hE.le
      have e7 : β * (r * inner ℝ (x : ℍ[ℝ]) c) = β * r * inner ℝ (x : ℍ[ℝ]) c := by ring
      linarith
    have hint1 : Integrable (fun x : S3 => (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) ^ 2 * wt β e W x) σ :=
      sphere_int (((continuous_const.sub (by fun_prop)).pow 2).mul (wt_cont β e W))
    have hint2 : Integrable (fun x : S3 => 8 / β ^ 2 * (Real.exp (β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) *
          Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c))) σ := sphere_int (by fun_prop)
    have hZc : Z = ∫ x, Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
      simp only [Z, wt, hin]; congr 1; funext x; ring_nf
    calc _ ≤ ∫ x, 8 / β ^ 2 * (Real.exp (β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) *
          Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c)) ∂σ := integral_mono hint1 hint2 hpt
      _ = 8 / β ^ 2 * ∫ x, Real.exp (β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) *
          Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c) ∂σ := integral_const_mul _ _
      _ ≤ 8 / β ^ 2 * (K * Z) := by
          rw [hZc]; exact mul_le_mul_of_nonneg_left hmom (by positivity)
      _ ≤ max (8 * K) 4 / β ^ 2 * Z := by
          rw [show 8 / β ^ 2 * (K * Z) = 8 * K / β ^ 2 * Z by ring]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hb.le) hZ.le
  · -- small staple: `|r - ⟨x, s̄⟩| ≤ 2r ≤ 2/β`
    push_neg at hκ
    have hpt : ∀ x : S3, (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) ^ 2 * wt β e W x ≤
        4 / β ^ 2 * wt β e W x := fun x => by
      have h1 := abs_real_inner_le_norm (x : ℍ[ℝ]) (star (sq W e))
      rw [unit_of x, _root_.norm_star, one_mul] at h1
      have hr0 : 0 ≤ r := norm_nonneg _
      have hbr : β * r ≤ 1 := hκ.le
      have h2 : (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) ^ 2 ≤ 4 / β ^ 2 := by
        rw [le_div_iff₀ hb]
        have hi := abs_le.mp h1
        rw [← hr] at hi
        have h5 : (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [hi.1, hi.2]
        have h6 : (2 * r) ^ 2 * β ^ 2 ≤ 4 := by nlinarith [mul_nonneg hβ.le hr0, hbr]
        nlinarith [mul_le_mul_of_nonneg_right h5 hb.le, h6]
      exact mul_le_mul_of_nonneg_right h2 (wt_pos β e W x).le
    calc _ ≤ ∫ x, 4 / β ^ 2 * wt β e W x ∂σ :=
          integral_mono (sphere_int (((continuous_const.sub (by fun_prop)).pow 2).mul (wt_cont β e W)))
            (sphere_int (continuous_const.mul (wt_cont β e W))) hpt
      _ = 4 / β ^ 2 * Z := integral_const_mul _ _
      _ ≤ max (8 * K) 4 / β ^ 2 * Z :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hb.le) hZ.le

/-! ### Integrated two-sided fast loss, uniform in the volume -/

theorem fast_upper (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) :
    ∫ W, (fe e W - blockMean β {e} (fe e) W) ^ 2 ∂wmeas β ≤ max (8 * K) 4 / β ^ 2 := by
  haveI := wmeas_prob (n := n) β
  rw [tower β {e} (F := fun W => (fe e W - blockMean β {e} (fe e) W) ^ 2)
    (((fe_cont e).sub (blockMean_cont β {e} (fe_cont e))).pow 2)]
  calc ∫ W, varE β e W ∂wmeas β ≤ ∫ _W, max (8 * K) 4 / β ^ 2 ∂wmeas β :=
        integral_mono ((varE_cont β e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun W => varE_upper hn hβ e W
    _ = _ := by simp

lemma fe_ge (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) (W : Cf) :
    ((through e).card : ℝ) - ‖sq W e‖ ≤ fe e W := by
  have hW : Function.update W e (Φ (lift (W e))) = W := by
    rw [Φ_lift, Function.update_eq_self]
  have h0 := fe_update hn W e (lift (W e))
  rw [hW] at h0
  rw [h0]
  have h := real_inner_le_norm ((lift (W e) : S3) : ℍ[ℝ]) (star (sq W e))
  rw [unit_of, _root_.norm_star, one_mul] at h
  linarith

theorem fast_lower (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 2 ≤ β) (e : Edge (Site n)) :
    Real.exp (-1) / (2048 * β ^ 2) * (1 - 48 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β)) ≤
      ∫ W, (fe e W - blockMean β {e} (fe e) W) ^ 2 ∂wmeas β := by
  haveI := wmeas_prob (n := n) β
  set a := Real.exp (-1) / (2048 * β ^ 2)
  set R := (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β
  have ha : 0 ≤ a := by positivity
  have hβ0 : 0 < β := by linarith
  have hcard : (1 : ℝ) ≤ (through e).card := by exact_mod_cast (through_nonempty e).card_pos
  have hpt : ∀ W, a * (1 - 2 * fe e W) ≤ varE β e W := fun W => by
    by_cases hf : fe e W < 1 / 2
    · have h1 := fe_ge hn e W
      have hκ : 1 ≤ β * ‖sq W e‖ := by nlinarith
      have := varE_lower hn hβ0 e W hκ
      nlinarith [fe_nonneg e W]
    · push_neg at hf
      nlinarith [varE_nonneg hn β e W]
  have hmean : ∫ W, fe e W ∂wmeas β ≤ 24 * R := by
    unfold fe
    rw [integral_finset_sum _ fun p _ => (face_cont p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
    calc ∑ p ∈ through e, ∫ W, SUtwo.price (faceValue W p) ∂wmeas β ≤ ∑ _p ∈ through e, R :=
          Finset.sum_le_sum fun p _ => price_wmean (by linarith) p
      _ = (through e).card * R := by simp
      _ ≤ 24 * R := by
          have hR : 0 ≤ R := by
            have := price_wmean (n := n) (by linarith : (1 : ℝ) ≤ β) (p := (through_nonempty e).choose)
            have h0 : 0 ≤ ∫ W, SUtwo.price (faceValue W (through_nonempty e).choose) ∂wmeas β :=
              integral_nonneg fun W => (SUtwo.price_range _).1
            linarith
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_through_le e) hR
  rw [tower β {e} (F := fun W => (fe e W - blockMean β {e} (fe e) W) ^ 2)
    (((fe_cont e).sub (blockMean_cont β {e} (fe_cont e))).pow 2)]
  have hi : Integrable (fun W => a * (1 - 2 * fe e W)) (wmeas β) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul (fe_cont e)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv := integral_mono hi ((varE_cont β e).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hpt
  have hl : ∫ W, a * (1 - 2 * fe e W) ∂wmeas β = a * (1 - 2 * ∫ W, fe e W ∂wmeas β) := by
    rw [integral_const_mul, integral_sub (f := fun _ => (1 : ℝ)) (g := fun W => 2 * fe e W) (integrable_const _)
      ((continuous_const.mul (fe_cont e)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul]
    simp
  rw [hl] at hv
  change _ ≤ ∫ W, varE β e W ∂wmeas β
  nlinarith [mul_le_mul_of_nonneg_left hmean ha]

end

end Foundations.Substitutions.WilsonTick.Orient
