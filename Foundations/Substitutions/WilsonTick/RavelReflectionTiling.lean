import Foundations.Substitutions.WilsonTick.RavelPlaquetteEnergyScale
import Foundations.Substitutions.WilsonTick.RavelSolenoidHilbert
import Foundations.Substitutions.WilsonTick.RavelTransferPositivity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Reflection dissemination on a periodic Wilson row

A cut of a circular interval has exact reflected copies. Maximizing the
normalized row integrals makes the reflection bound independent of the
parity of the half-period.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set Filter Topology YangMills
open scoped ENNReal

noncomputable section

/-- The two exact interval doublings imply the full-period power bound. -/
theorem reflection_doubling_power (A : ℕ → ℝ) {h : ℕ} (hh : 0 < h)
    (hzero : A 0 = 1) (hfull : 0 < A (2 * h))
    (small : ∀ n ≤ h, A n ^ 2 ≤ A (2 * n))
    (large : ∀ n, h ≤ n → n ≤ 2 * h → A n ^ 2 ≤ A (2 * h) * A (2 * n - 2 * h)) :
    ∀ n ≤ 2 * h, A n ^ (2 * h) ≤ A (2 * h) ^ n := by
  let B (n : ℕ) := A n ^ (2 * h) / A (2 * h) ^ n
  have pos (n : ℕ) : 0 < A (2 * h) ^ n := pow_pos hfull _
  have B0 : B 0 = 1 := by simp [B, hzero]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (2 * h + 1)) B
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hk' : k ≤ 2 * h := by have := Finset.mem_range.mp hk; omega
  have Bk : 1 ≤ B k := B0 ▸ hmax 0 (Finset.mem_range.mpr (by omega))
  have square : (B k) ^ 2 = (A k ^ 2) ^ (2 * h) / A (2 * h) ^ (2 * k) := by
    unfold B
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm (2 * h) 2]
  have step : (B k) ^ 2 ≤ B k := by
    rw [square]
    by_cases hkh : k ≤ h
    · have lhs := pow_le_pow_left₀ (sq_nonneg (A k)) (small k hkh) (2 * h)
      calc
        _ ≤ B (2 * k) := div_le_div_of_nonneg_right lhs (pos _).le
        _ ≤ _ := hmax _ (Finset.mem_range.mpr (by omega))
    · have lhs := pow_le_pow_left₀ (sq_nonneg (A k)) (large k (by omega) hk') (2 * h)
      calc
        _ ≤ B (2 * k - 2 * h) := by
          let r := 2 * k - 2 * h
          have hsum : 2 * k = 2 * h + r := by dsimp [r]; omega
          have den : A (2 * h) ^ (2 * k) = A (2 * h) ^ (2 * h) * A (2 * h) ^ r := by
            exact (congrArg (fun n : ℕ => A (2 * h) ^ n) hsum).trans (pow_add _ _ _)
          have num : (A k ^ 2) ^ (2 * h) ≤ A (2 * h) ^ (2 * h) * A r ^ (2 * h) := by
            simpa only [mul_pow] using lhs
          calc
            _ = (A k ^ 2) ^ (2 * h) / (A (2 * h) ^ (2 * h) * A (2 * h) ^ r) := by rw [← den]
            _ ≤ (A (2 * h) ^ (2 * h) * A r ^ (2 * h)) /
                (A (2 * h) ^ (2 * h) * A (2 * h) ^ r) :=
              div_le_div_of_nonneg_right num (by positivity)
            _ = B r := by dsimp only [B]; field_simp [(pos _).ne']
        _ ≤ _ := hmax _ (Finset.mem_range.mpr (by omega))
  have hle : B k ≤ 1 := by
    have hpos : 0 < B k := zero_lt_one.trans_le Bk
    exact le_of_mul_le_mul_left (by simpa only [pow_two, mul_one] using step) hpos
  intro n hn
  exact (div_le_one (pos n)).mp
    ((hmax n (Finset.mem_range.mpr (by omega))).trans hle)

variable {g : GaugeGroup} {l : ℕ+}

/-- The partition comparison bounds the exponential of the full scaled
action by an exponential of the exact lattice volume. -/
theorem wilson_action_exponential_moment (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    ∃ D > 0, ∀ l : ℕ+, ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) →
      ∫ U, Real.exp ((β / 2) * wilsonEnergy U) ∂wilsonLaw g l β haar ≤
        Real.exp (D * (l.val : ℝ) ^ 4) := by
  obtain ⟨c, C, K, hK, logs⟩ := wilsonPartition_temporal_log_bounds haar
  let p := (Module.finrank ℝ g.lieAlgebra : ℝ) / 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let D := K + 3 * |C| + 4 * |c| + 4 * p + 3 * p * Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun l β hβ hβL => ?_⟩
  let L : ℝ := l.val
  let V := L ^ 4
  let S := L ^ 3
  let a := 3 * (L - 1) * S
  let b := 3 * V + S
  have hL : 2 ≤ L := hβ.trans hβL
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSL : S * L = V := by dsimp [S, V]; ring
  have hSV : S ≤ V := by rw [← hSL]; nlinarith
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hS
  have ha3 : a ≤ 3 * V := by dsimp only [a]; rw [← hSL]; nlinarith
  have hb4 : b ≤ 4 * V := by dsimp only [b]; linarith
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hab : b = a + 4 * S := by dsimp [a, b, S, V]; ring
  have hβ0 : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hlogL : Real.log β ≤ L := (Real.log_le_sub_one_of_pos hβ0).trans (by linarith)
  have hseam : 4 * p * S * Real.log β ≤ 4 * p * V := by
    rw [← hSL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogL (by positivity)
  have hcC : a * C ≤ 3 * V * |C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self C) ha0).trans
      (mul_le_mul_of_nonneg_right ha3 (abs_nonneg _))
  have hcb : -(b * c) ≤ 4 * V * |c| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs c) hb0).trans
      (mul_le_mul_of_nonneg_right hb4 (abs_nonneg _))
  have hlo : -K * V + b * (c - p * Real.log β) ≤ Real.log (wilsonPartition l β haar) :=
    (logs l β hβ1).1
  have hhalf : Real.log (wilsonPartition l (β / 2) haar) ≤
      a * (C - p * Real.log (β / 2)) := (logs l (β / 2) (by linarith)).2
  rw [Real.log_div hβ0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hhalf
  have hgain := mul_le_mul_of_nonneg_right ha3
    (mul_nonneg hp (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
  have hpoly : a * (C - p * (Real.log β - Real.log 2)) -
      (-K * V + b * (c - p * Real.log β)) =
        K * V + a * C - b * c + 4 * p * S * Real.log β + a * (p * Real.log 2) := by
    rw [hab]
    ring
  have hratio : Real.log (wilsonPartition l (β / 2) haar) -
      Real.log (wilsonPartition l β haar) ≤ D * V := by
    dsimp only [D]
    linarith only [hlo, hhalf, hpoly, hgain, hseam, hcC, hcb]
  have hZ := wilsonPartition_pos l β haar
  have hZ' := wilsonPartition_pos l (β / 2) haar
  have heq : (∫ U, Real.exp ((β / 2) * wilsonEnergy U) ∂wilsonLaw g l β haar) =
      wilsonPartition l (β / 2) haar / wilsonPartition l β haar := by
    rw [integral_wilsonLaw]
    have eq (U : Configuration g l) :
        (Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar) *
          Real.exp ((β / 2) * wilsonEnergy U) =
        Real.exp (-(β / 2) * wilsonEnergy U) / wilsonPartition l β haar := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    simp_rw [eq]
    rw [integral_div]
    rfl
  rw [heq, ← Real.exp_log hZ', ← Real.exp_log hZ, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr hratio

/-- Coordinate change on the exact periodic sites. -/
def permuteSite (σ : Equiv.Perm Axis) : Site l ≃ Site l :=
  Equiv.arrowCongr σ (Equiv.refl (ZMod l.val))

private theorem permuteSite_apply (σ : Equiv.Perm Axis) (x : Site l) (i : Axis) :
    permuteSite σ x i = x (σ.symm i) := rfl

theorem permuteSite_step (σ : Equiv.Perm Axis) (x : Site l) (i : Axis) :
    permuteSite σ (x + Pi.single i 1) = permuteSite σ x + Pi.single (σ i) 1 := by
  funext j
  simp only [permuteSite_apply, Pi.add_apply, Pi.single_apply]
  by_cases h : j = σ i
  · simp [h]
  · have h' : σ.symm j ≠ i := fun e => h (σ.symm_apply_eq.mp e)
    simp [h, h']

private def orderAxes (i j : Axis) (hij : i ≠ j) : Directions :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hij.symm⟩

private theorem orderAxes_swap (i j : Axis) (hij : i ≠ j) :
    orderAxes i j hij = orderAxes j i hij.symm := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [orderAxes, h, not_lt_of_gt h]
  · simp [orderAxes, h, not_lt_of_gt h]

private def permuteAxes (σ : Equiv.Perm Axis) (d : Directions) : Directions :=
  orderAxes (σ d.val.1) (σ d.val.2) (fun h => (ne_of_lt d.2) (σ.injective h))

private theorem permuteAxes_symm (σ : Equiv.Perm Axis) (d : Directions) :
    permuteAxes σ.symm (permuteAxes σ d) = d := by
  rcases d with ⟨⟨i, j⟩, hij⟩
  unfold permuteAxes
  by_cases h : σ i < σ j
  · simp [orderAxes, h, hij]
  · change orderAxes (σ.symm (orderAxes (σ i) (σ j) _).val.1)
      (σ.symm (orderAxes (σ i) (σ j) _).val.2) _ = _
    simp only [orderAxes, h, dite_false, Equiv.symm_apply_apply]
    have e : orderAxes j i (ne_of_gt hij) = ⟨(i, j), hij⟩ := by
      rw [orderAxes_swap]
      simp [orderAxes, hij]
    simpa only [orderAxes, hij, not_lt_of_gt hij, dite_false] using e

def permuteDirections (σ : Equiv.Perm Axis) : Directions ≃ Directions :=
  ⟨permuteAxes σ, permuteAxes σ.symm, permuteAxes_symm σ, fun d => by
    simpa using permuteAxes_symm σ.symm d⟩

/-- Reordering the two axes preserves the unoriented support of each face. -/
theorem permuteDirections_mem (σ : Equiv.Perm Axis) (d : Directions) (i : Axis) :
    (σ i = (permuteDirections σ d).val.1 ∨ σ i = (permuteDirections σ d).val.2) ↔
      (i = d.val.1 ∨ i = d.val.2) := by
  change (σ i = (permuteAxes σ d).val.1 ∨ σ i = (permuteAxes σ d).val.2) ↔ _
  unfold permuteAxes orderAxes
  split_ifs <;> simp [or_comm]

private def permuteLinks (σ : Equiv.Perm Axis) : (Site l × Axis) ≃ (Site l × Axis) :=
  (permuteSite σ).prodCongr σ

/-- Reindex a connection by an axis permutation. -/
def permuteConf (σ : Equiv.Perm Axis) (U : Configuration g l) : Configuration g l :=
  fun e => U (permuteSite σ e.1, σ e.2)

theorem permuteConf_continuous (σ : Equiv.Perm Axis) :
    Continuous (permuteConf (g := g) (l := l) σ) :=
  continuous_pi fun _ => continuous_apply _

private theorem plaquette_permute (σ : Equiv.Perm Axis) (U : Configuration g l)
    (x : Site l) (i j : Axis) :
    plaquette (permuteConf σ U) x i j = plaquette U (permuteSite σ x) (σ i) (σ j) := by
  simp only [plaquette, permuteConf, permuteSite_step]

private theorem plaquette_swap_axes (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette U x j i = (plaquette U x i j)⁻¹ := by
  unfold plaquette
  group

theorem plaqEnergy_permute (σ : Equiv.Perm Axis) (U : Configuration g l)
    (x : Site l) (d : Directions) :
    plaqEnergy x d (permuteConf σ U) =
      plaqEnergy (permuteSite σ x) (permuteDirections σ d) U := by
  unfold plaqEnergy
  rw [plaquette_permute]
  change 1 - (gmat (plaquette U (permuteSite σ x) (σ d.val.1) (σ d.val.2))).trace.re / _ =
    1 - (gmat (plaquette U (permuteSite σ x) (permuteAxes σ d).val.1
      (permuteAxes σ d).val.2)).trace.re / _
  unfold permuteAxes orderAxes
  split_ifs with h
  · rfl
  · have e := trace_re_conj_inv (1 : g.image)
      (plaquette U (permuteSite σ x) (σ d.val.1) (σ d.val.2))
    simp only [inv_one, one_mul, mul_one] at e
    change _ = 1 - (gmat (plaquette U (permuteSite σ x) (σ d.val.2) (σ d.val.1))).trace.re / _
    rw [plaquette_swap_axes U _ (σ d.val.1) (σ d.val.2), e]

theorem wilsonEnergy_permute (σ : Equiv.Perm Axis) (U : Configuration g l) :
    wilsonEnergy (permuteConf σ U) = wilsonEnergy U := by
  simp only [wilsonEnergy_eq_sum, plaqEnergy_permute]
  exact Fintype.sum_equiv ((permuteSite σ).prodCongr (permuteDirections σ)) _ _ fun _ => rfl

/-- Axis permutations preserve the actual Wilson law, with the ordered
plaquette convention restored by inversion where required. -/
theorem wilsonLaw_integral_permute (σ : Equiv.Perm Axis) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (F : Configuration g l → ℝ) :
    ∫ U, F (permuteConf σ U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  let E := MeasurableEquiv.arrowCongr' (permuteLinks (l := l) σ).symm (MeasurableEquiv.refl g.image)
  have hE : ∀ U, E U = permuteConf σ U := fun _ => rfl
  have hp : MeasurePreserving E (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) :=
    measurePreserving_arrowCongr' _ _ _ _ fun _ => MeasurePreserving.id _
  rw [integral_wilsonLaw, integral_wilsonLaw, ← hp.integral_comp' (fun U =>
    Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * F U)]
  simp_rw [hE, wilsonEnergy_permute]

section Intervals

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Exponential of the insertion field on one exact ordered row interval. -/
def rowWeight (f : ℤ → X → ℝ) (a : ℤ) (k : ℕ) (U : X) : ℝ :=
  Real.exp (∑ j ∈ Finset.range k, f (a + j) U)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem rowWeight_continuous {f : ℤ → X → ℝ} (hf : ∀ i, Continuous (f i))
    (a : ℤ) (k : ℕ) : Continuous (rowWeight f a k) :=
  Real.continuous_exp.comp (continuous_finsetSum _ fun _ _ => hf _)

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem rowWeight_append (f : ℤ → X → ℝ) (a : ℤ) (k m : ℕ) (U : X) :
    rowWeight f a (k + m) U = rowWeight f a k U * rowWeight f (a + k) m U := by
  unfold rowWeight
  rw [Finset.sum_range_add, Real.exp_add]
  simp only [Nat.cast_add, add_assoc, add_comm (a : ℤ)]

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem rowWeight_reflected {f : ℤ → X → ℝ} {R : X → X} {h : ℕ}
    (hR : ∀ i : ℤ, 0 ≤ i → i < h → ∀ U, f i (R U) = f (-1 - i) U)
    (a : ℤ) (k : ℕ) (ha : 0 ≤ a) (hk : a + k ≤ h) (U : X) :
    rowWeight f a k (R U) = rowWeight f (-a - k) k U := by
  unfold rowWeight
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (-a - (k : ℤ) + (j : ℤ)) U) k]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hjn)
  rw [hR _ (by positivity) (by omega), Nat.cast_sub (by omega : j ≤ k - 1),
    Nat.cast_sub (by omega : 1 ≤ k)]
  congr 1
  ring

private theorem reflection_cauchy_schwarz {R : X → X} (hR : Continuous R)
    (hRR : Function.Involutive R) (hmp : MeasurePreserving R μ μ)
    {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hRP : ∀ t : ℝ, 0 ≤ ∫ U, (F U + t * G U) * (F (R U) + t * G (R U)) ∂μ) :
    (∫ U, F U * G (R U) ∂μ) ^ 2 ≤
      (∫ U, F U * F (R U) ∂μ) * (∫ U, G U * G (R U) ∂μ) := by
  let b := ∫ U, F U * G (R U) ∂μ
  let a := ∫ U, F U * F (R U) ∂μ
  let d := ∫ U, G U * G (R U) ∂μ
  have hc : (∫ U, G U * F (R U) ∂μ) = b := by
    let e : X ≃ᵐ X := ⟨⟨R, R, hRR, hRR⟩, hR.measurable, hR.measurable⟩
    have he := hmp.integral_comp e.measurableEmbedding (fun U => F U * G (R U))
    have hRR' (U : X) : R (R U) = U := hRR U
    simpa only [hRR', mul_comm, b] using he
  have hint {P Q : X → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
      Integrable (fun U => P U * Q (R U)) μ :=
    (hP.mul (hQ.comp hR)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hquad (t : ℝ) : 0 ≤ d * (t * t) + (2 * b) * t + a := by
    have e (U : X) : (F U + t * G U) * (F (R U) + t * G (R U)) =
        ((t * t) * (G U * G (R U)) + t * (F U * G (R U))) +
          (t * (G U * F (R U)) + F U * F (R U)) := by ring
    have hi₁ := (hint hG hG).const_mul (t * t)
    have hi₂ := (hint hF hG).const_mul t
    have hi₃ := (hint hG hF).const_mul t
    have hi₄ := hint hF hF
    have hh := hRP t
    simp_rw [e] at hh
    have outer := integral_add (hi₁.add hi₂) (hi₃.add hi₄)
    have l := integral_add hi₁ hi₂
    have r := integral_add hi₃ hi₄
    simp only [Pi.add_apply] at outer l r
    rw [outer, l, r, integral_const_mul, integral_const_mul, integral_const_mul, hc] at hh
    dsimp only [a, b, d]
    linarith only [hh]
  have h := discrim_le_zero hquad
  unfold discrim at h
  exact (show b ^ 2 ≤ a * d by nlinarith)

/-- Disseminate one row insertion along the whole periodic axis. The
two doubling steps use exact complementary row intervals. -/
theorem reflection_row_chessboard (f : ℤ → X → ℝ) {h : ℕ} (hh : 0 < h)
    (hf : ∀ i, Continuous (f i))
    (R : X → X) (hRcont : Continuous R) (hRR : Function.Involutive R)
    (hRpres : MeasurePreserving R μ μ)
    (hR : ∀ i : ℤ, 0 ≤ i → i < h → ∀ U, f i (R U) = f (-1 - i) U)
    (period : ∀ (i : ℤ) (U : X), f (i + 2 * (h : ℤ)) U = f i U)
    (shiftInvariant : ∀ a k, ∫ U, rowWeight f a k U ∂μ = ∫ U, rowWeight f 0 k U ∂μ)
    (rp : ∀ (a b : ℤ) (k m : ℕ), 0 ≤ a → a + k ≤ h → 0 ≤ b → b + m ≤ h →
      ∀ t : ℝ, 0 ≤ ∫ U, (rowWeight f a k U + t * rowWeight f b m U) *
        (rowWeight f a k (R U) + t * rowWeight f b m (R U)) ∂μ) :
    (∫ U, rowWeight f 0 1 U ∂μ) ^ (2 * h) ≤ ∫ U, rowWeight f 0 (2 * h) U ∂μ := by
  let A (k : ℕ) := ∫ U, rowWeight f 0 k U ∂μ
  have A0 : A 0 = 1 := by simp [A, rowWeight]
  have pos : 0 < A (2 * h) := by
    have int := (rowWeight_continuous hf 0 (2 * h)).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    have supp : Function.support (rowWeight f 0 (2 * h)) = univ :=
      eq_univ_of_forall fun U => (Real.exp_pos _).ne'
    exact (integral_pos_iff_support_of_nonneg (fun U => Real.exp_nonneg _) int).2
      (by change 0 < μ (Function.support (rowWeight f 0 (2 * h)))
          rw [supp, measure_univ]; exact zero_lt_one)
  have glued (a : ℤ) (k b : ℕ) (e : a + (k : ℤ) = b) :
      (∫ U, rowWeight f a k U * rowWeight f b k U ∂μ) = A (2 * k) := by
    have he (U : X) : rowWeight f a k U * rowWeight f b k U = rowWeight f a (k + k) U := by
      rw [rowWeight_append, e]
    simp_rw [he]
    rw [shiftInvariant, two_mul]
  have small (k : ℕ) (hk : k ≤ h) : A k ^ 2 ≤ A (2 * k) := by
    have hk0 : (0 : ℤ) + k ≤ h := by simpa only [zero_add] using (show (k : ℤ) ≤ h by exact_mod_cast hk)
    have cs := reflection_cauchy_schwarz μ hRcont hRR hRpres (rowWeight_continuous hf 0 k)
      (rowWeight_continuous hf 0 0) (rp 0 0 k 0 (by norm_num) hk0 (by norm_num) (by positivity))
    have e (U : X) : rowWeight f 0 0 U = 1 := by simp [rowWeight]
    have shaft (U : X) : rowWeight f 0 k (R U) = rowWeight f (-(k : ℤ)) k U := by
      simpa using rowWeight_reflected hR 0 k (by norm_num) hk0 U
    have first : (∫ U, rowWeight f 0 k U * rowWeight f 0 k (R U) ∂μ) = A (2 * k) := by
      calc
        _ = ∫ U, rowWeight f (-(k : ℤ)) k U * rowWeight f 0 k U ∂μ := by
          simp_rw [shaft, mul_comm (rowWeight f 0 k _)]
        _ = _ := glued (-(k : ℤ)) k 0 (by ring)
    rw [first] at cs
    simp_rw [e, mul_one, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul] at cs
    simpa only [A, mul_one] using cs
  have large (k : ℕ) (hk : h ≤ k) (hk' : k ≤ 2 * h) :
      A k ^ 2 ≤ A (2 * h) * A (2 * k - 2 * h) := by
    let m := k - h
    let a := (h : ℤ) - m
    have hm : m ≤ h := by dsimp [m]; omega
    have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hm)
    have hae : a + m = (h : ℤ) := by dsimp [a]; ring
    have hmH : a + m ≤ (h : ℤ) := hae.le
    have cs := reflection_cauchy_schwarz μ hRcont hRR hRpres (rowWeight_continuous hf 0 h)
      (rowWeight_continuous hf a m) (rp 0 a h m (by norm_num) (by simp) ha hmH)
    have period_h (U : X) : rowWeight f (-(h : ℤ)) m U = rowWeight f (h : ℤ) m U := by
      unfold rowWeight
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have e : (-(h : ℤ)) + (j : ℤ) + 2 * (h : ℤ) = (h : ℤ) + j := by ring
      rw [← e, period]
    have shadow (U : X) : rowWeight f a m (R U) = rowWeight f (h : ℤ) m U := by
      rw [rowWeight_reflected hR a m ha hmH U, show -a - (m : ℤ) = -(h : ℤ) by linarith, period_h]
    have e (U : X) : rowWeight f 0 h U * rowWeight f a m (R U) =
        rowWeight f 0 k U := by
      rw [shadow, ← show (0 : ℤ) + (h : ℤ) = h by simp, ← rowWeight_append,
        show h + m = k by dsimp [m]; omega]
    have first : (∫ U, rowWeight f 0 h U * rowWeight f 0 h (R U) ∂μ) = A (2 * h) := by
      simp_rw [show ∀ U, rowWeight f 0 h (R U) = rowWeight f (-(h : ℤ)) h U from fun U => by
        simpa using rowWeight_reflected hR 0 h (by norm_num) (by simp) U,
        mul_comm (rowWeight f 0 h _)]
      exact glued (-(h : ℤ)) h 0 (by ring)
    have second : (∫ U, rowWeight f a m U * rowWeight f a m (R U) ∂μ) = A (2 * k - 2 * h) := by
      simp_rw [shadow, ← hae, ← rowWeight_append]
      rw [shiftInvariant, show m + m = 2 * k - 2 * h by dsimp [m]; omega]
    simp_rw [e] at cs
    rwa [first, second] at cs
  simpa only [A, pow_one] using reflection_doubling_power A hh A0 pos small large 1 (by omega)

end Intervals


section WilsonRow

variable {h : ℕ} (hl : l.val = 2 * h) (hh : 2 ≤ h)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

private def linkReflectedConf (U : Configuration g l) : Configuration g l :=
  fun e => orientAxis e.2 (U (reflLink e))

private theorem linkReflectedConf_continuous :
    Continuous (linkReflectedConf (g := g) (l := l)) := by
  apply continuous_pi
  intro e
  unfold linkReflectedConf orientAxis
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

private theorem linkReflectedConf_involutive :
    Function.Involutive (linkReflectedConf (g := g) (l := l)) := by
  intro U
  funext e
  have hs : (reflLink e).2 = e.2 := by unfold reflLink; split_ifs with h <;> simp [h]
  simp only [linkReflectedConf, hs, reflLink_reflLink, orientAxis]
  split_ifs <;> simp

private theorem linkReflectedConf_eq (U : Configuration g l) :
    linkReflectedConf U = reflConf (shiftConf (-(Pi.single timeAxis 1) : Site l) U) := by
  have eq (x : Site l) : reflS x - Pi.single timeAxis 1 = reflSite x := by
    funext j
    by_cases hj : j = timeAxis
    · subst j
      simp [reflS, reflSite, sub_eq_add_neg]
      abel
    · simp [reflS, reflSite, hj]
  funext ⟨x, i⟩
  simp only [linkReflectedConf, reflConf, shiftConf, ← sub_eq_add_neg]
  by_cases hi : i = timeAxis
  · subst i
    simp only [reflLink, reflLinkS]
    rw [← eq]
    simp
  · simp only [reflLink, reflLinkS, if_neg hi, eq]

include hl hh in
private theorem linkReflectedConf_preserves {β : ℝ} :
    MeasurePreserving (linkReflectedConf (g := g) (l := l))
      (wilsonLaw g l β haar) (wilsonLaw g l β haar) := by
  have reflection : MeasurePreserving (reflConf (g := g) (l := l))
      (wilsonLaw g l β haar) (wilsonLaw g l β haar) :=
    ⟨reflConf_continuous.measurable, wilsonLaw_map_reflConf hl (by omega) haar⟩
  let y : Site l := -(Pi.single timeAxis 1)
  have shift : MeasurePreserving (shiftConf (g := g) y)
      (wilsonLaw g l β haar) (wilsonLaw g l β haar) :=
    ⟨(shiftConf_continuous y).measurable, wilsonLaw_map_shiftConf y β haar⟩
  exact (show linkReflectedConf = reflConf ∘ shiftConf y from funext linkReflectedConf_eq).symm ▸
    reflection.comp shift

include hl hh in
/-- Exchanging the two half lattices preserves the full Wilson law. -/
theorem wilson_reflForm_symm {β : ℝ}
    {F G : (PosLink (l := l) h → g.image) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    reflForm (wilsonLaw g l β haar) F G = reflForm (wilsonLaw g l β haar) G F := by
  let μ := wilsonLaw g l β haar
  let f (U : Configuration g l) := F (posPart U) * G (mirPart U)
  have hp := linkReflectedConf_preserves (β := β) hl hh haar
  have cont : Continuous f := (hF.comp posPart_continuous).mul (hG.comp mirPart_continuous)
  have eq (U : Configuration g l) : f (linkReflectedConf U) = G (posPart U) * F (mirPart U) := by
    have e : mirPart (h := h) (linkReflectedConf U) = posPart U :=
      congrArg (posPart (h := h)) (linkReflectedConf_involutive U)
    unfold f
    rw [e, mul_comm]
    rfl
  calc
    _ = ∫ U, f U ∂(μ.map linkReflectedConf) := by rw [show μ.map linkReflectedConf = μ from hp.map_eq]; rfl
    _ = ∫ U, f (linkReflectedConf U) ∂μ := integral_map hp.measurable.aemeasurable cont.aestronglyMeasurable
    _ = _ := integral_congr_ae (Eventually.of_forall eq)

/-- Choose the reflection through the boundary of a plaquette interval.
Normal plaquettes use site reflection, and tangential plaquettes use link
reflection. Both send an occupied base index to `-1-i`. -/
private def plaquetteRowReflect (d : Directions) : Configuration g l → Configuration g l :=
  if d.val.2 = timeAxis then reflConf else linkReflectedConf

private def plaquetteRowHalf (d : Directions) (h : ℕ) (e : Site l × Axis) : Prop :=
  if d.val.2 = timeAxis then PZ h e else linkPos h e

include hl hh in
private theorem plaquetteRow_rp (d : Directions) {β : ℝ} (hβ : 0 ≤ β)
    {F : Configuration g l → ℝ} (hF : Continuous F)
    (loc : ∀ U V, (∀ e, plaquetteRowHalf d h e → U e = V e) → F U = F V) :
    0 ≤ ∫ U, F U * F (plaquetteRowReflect d U) ∂wilsonLaw g l β haar := by
  by_cases hd : d.val.2 = timeAxis
  · have pos := wilson_site_rp_conf (g := g) hl (by omega) hβ haar
      (G := fun U => (F U : ℂ)) (Complex.continuous_ofReal.comp hF)
      (fun U V h => congrArg Complex.ofReal (loc U V (by simpa [plaquetteRowHalf, hd] using h)))
    have e (U : Configuration g l) : (F U : ℂ) * starRingEnd ℂ (F (reflConf U) : ℂ) =
        ((F U * F (reflConf U) : ℝ) : ℂ) := by simp
    simp_rw [e, integral_complex_ofReal] at pos
    simpa only [Complex.ofReal_re, plaquetteRowReflect, hd, if_true] using pos
  · let f (X : PosLink (l := l) h → g.image) := F (recon X 1 1)
    have hf : Continuous f := hF.comp (recon_continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const))
    have e₁ (U : Configuration g l) : f (posPart U) = F U :=
      loc _ _ fun e he => recon_posLink (by simpa [plaquetteRowHalf, hd] using he)
    have e₂ (U : Configuration g l) : f (mirPart U) = F (linkReflectedConf U) := by
      apply loc
      intro e he
      have he' : linkPos h e := by simpa [plaquetteRowHalf, hd] using he
      rw [recon_posLink he']
      rfl
    have pos := reflForm_self_nonneg hl hh hβ haar hf
    unfold reflForm at pos
    simp_rw [e₁, e₂] at pos
    simpa only [plaquetteRowReflect, hd, if_false] using pos

private def clockTranslation (t : ℤ) : Site l := Pi.single timeAxis (t : ZMod l.val)

private theorem clockTranslation_add (t u : ℤ) :
    clockTranslation (l := l) (t + u) = clockTranslation t + clockTranslation u := by
  simp [clockTranslation, Int.cast_add, Pi.single_add]

private theorem siteTime_clock {x : Site l} (hx : x timeAxis = 0) {i : ℤ}
    (hi : 0 ≤ i) (hil : i < (l.val : ℤ)) :
    siteTime (x + clockTranslation i) = i.toNat := by
  unfold siteTime clockTranslation
  simp only [Pi.add_apply, Pi.single_eq_same, hx, zero_add]
  have he : (i.toNat : ZMod l.val) = (i : ZMod l.val) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
  rw [← he, ZMod.val_natCast_of_lt]
  have hc := Int.toNat_of_nonneg hi
  omega

private theorem reflClock_site {x : Site l} (hx : x timeAxis = 0) (i : ℤ) :
    reflS (x + clockTranslation i) - Pi.single timeAxis 1 =
      x + clockTranslation (-1 - i) := by
  funext j
  by_cases hj : j = timeAxis
  · subst j
    simp [reflS, clockTranslation, hx]
    ring
  · simp [reflS, clockTranslation, hj]

private theorem reflClock_link {x : Site l} (hx : x timeAxis = 0) (i : ℤ) :
    reflSite (x + clockTranslation i) = x + clockTranslation (-1 - i) := by
  funext j
  by_cases hj : j = timeAxis
  · subst j
    simp [reflSite, clockTranslation, hx]
  · simp [reflSite, clockTranslation, hj]

include hl hh in
private theorem plaqEnergy_reflect_row (d : Directions) {x : Site l}
    (hx : x timeAxis = 0) {i : ℤ} (hi : 0 ≤ i) (hih : i < h) (U : Configuration g l) :
    plaqEnergy (x + clockTranslation i) d (plaquetteRowReflect d U) =
      plaqEnergy (x + clockTranslation (-1 - i)) d U := by
  let y := x + clockTranslation i
  have hL : (l.val : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hl
  have hil : i < (l.val : ℤ) := by omega
  have hy : siteTime y < h := by
    rw [siteTime_clock hx hi hil]
    omega
  by_cases hd : d.val.2 = timeAxis
  · have hp : plaqPosS h (y, d) := .inr ⟨hd, hy⟩
    have reflEq := plaqEnergyS_refl hl (by omega) (posPartS U) (mirPartS U) (planePart U) hp
    rw [reconS_coords hl (by omega) U] at reflEq
    have e : (reflPlaqS (y, d)).1 = x + clockTranslation (-1 - i) := by
      simp only [reflPlaqS, hd, if_true]
      exact reflClock_site hx i
    have ed : (reflPlaqS (y, d)).2 = d := by simp [reflPlaqS, hd]
    rw [e, ed] at reflEq
    change plaqEnergy y d (plaquetteRowReflect d U) = _
    rw [show plaquetteRowReflect d U = reflConf U by simp [plaquetteRowReflect, hd],
      reflConf_eq_reconS hl (by omega), plaqEnergyS_pos hl _ _ _ hp, ← reflEq]
  · have hp : plaqPos h (y, d) := .inl ⟨hd, hy⟩
    have e := plaqEnergy_refl hl (by omega) (posPart U) (mirPart U) (crossPart U) hp
    rw [recon_coords hl (by omega) U] at e
    have e' : (reflPlaq (y, d)).1 = x + clockTranslation (-1 - i) := by
      simp only [reflPlaq, hd, if_false]
      exact reflClock_link hx i
    have ed : (reflPlaq (y, d)).2 = d := by simp [reflPlaq, hd]
    rw [e', ed] at e
    change plaqEnergy y d (plaquetteRowReflect d U) = _
    rw [show plaquetteRowReflect d U = linkReflectedConf U by simp [plaquetteRowReflect, hd], e]
    obtain ⟨p1, p2, p3, p4⟩ := plaqPos_links hl hp
    apply plaqEnergy_congr
    simp only [plaquette, recon_posLink p1, recon_posLink p2, recon_posLink p3, recon_posLink p4]
    rfl

private def plaquetteRowSource (B : Finset (Site l)) (d : Directions) (s : ℝ) (i : ℤ)
    (U : Configuration g l) : ℝ :=
  s * ∑ x ∈ B, plaqEnergy (x + clockTranslation i) d U

include hl hh in
/-- Disseminate a plaquette source along its exact time positions. The set
of other coordinates is arbitrary and must lie in the time-zero column
cross-section. -/
theorem wilson_plaquette_row_chessboard {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (Site l)) (hB : ∀ x ∈ B, x timeAxis = 0) (d : Directions) (s : ℝ) :
    (∫ U, Real.exp (s * ∑ x ∈ B, plaqEnergy x d U) ∂wilsonLaw g l β haar) ^ l.val ≤
      ∫ U, Real.exp (∑ j ∈ Finset.range l.val,
        s * ∑ x ∈ B, plaqEnergy (x + clockTranslation j) d U) ∂wilsonLaw g l β haar := by
  let μ := wilsonLaw g l β haar
  let f := plaquetteRowSource (g := g) B d s
  let R := plaquetteRowReflect (g := g) (l := l) d
  have fcont (i : ℤ) : Continuous (f i) :=
    (continuous_finsetSum _ fun _ _ => plaqEnergy_continuous _ _).const_mul _
  have hRcont : Continuous R := by
    by_cases hd : d.val.2 = timeAxis
    · simpa [R, plaquetteRowReflect, hd] using (reflConf_continuous (g := g) (l := l))
    · simpa [R, plaquetteRowReflect, hd] using (linkReflectedConf_continuous (g := g) (l := l))
  have hRR : Function.Involutive R := by
    by_cases hd : d.val.2 = timeAxis
    · have e : R = (reflConf (g := g) (l := l)) := by simp [R, plaquetteRowReflect, hd]
      rw [e]
      exact reflConf_reflConf
    · simpa [R, plaquetteRowReflect, hd] using (linkReflectedConf_involutive (g := g) (l := l))
  have hpres : MeasurePreserving R μ μ := by
    by_cases hd : d.val.2 = timeAxis
    · exact ⟨hRcont.measurable, by simpa [R, plaquetteRowReflect, hd, μ] using
        (wilsonLaw_map_reflConf (β := β) hl (by omega : 0 < h) haar)⟩
    · simpa [R, plaquetteRowReflect, hd, μ] using linkReflectedConf_preserves hl hh haar (β := β)
  have hrefl (i : ℤ) (hi : 0 ≤ i) (hih : i < (h : ℤ)) (U : Configuration g l) :
      f i (R U) = f (-1 - i) U := by
    dsimp only [f, plaquetteRowSource, R]
    congr 1
    exact Finset.sum_congr rfl fun x hx => plaqEnergy_reflect_row hl hh d (hB x hx) hi hih U
  have period (i : ℤ) (U : Configuration g l) :
      f (i + 2 * (h : ℤ)) U = f i U := by
    have e : ((2 * (h : ℤ) : ℤ) : ZMod l.val) = 0 := by
      rw [show (2 : ℤ) * h = (l.val : ℤ) by exact_mod_cast hl.symm,
        Int.cast_natCast, ZMod.natCast_self]
    have eq : clockTranslation (l := l) (i + 2 * (h : ℤ)) = clockTranslation i := by
      unfold clockTranslation
      rw [Int.cast_add, e, add_zero]
    change s * ∑ x ∈ B, plaqEnergy (x + clockTranslation (i + 2 * (h : ℤ))) d U =
      s * ∑ x ∈ B, plaqEnergy (x + clockTranslation i) d U
    rw [eq]
  have shift (a : ℤ) (k : ℕ) :
      ∫ U, rowWeight f a k U ∂μ = ∫ U, rowWeight f 0 k U ∂μ := by
    have e (U : Configuration g l) :
        rowWeight f 0 k (shiftConf (clockTranslation a) U) = rowWeight f a k U := by
      unfold rowWeight
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f, plaquetteRowSource]
      rw [zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      unfold plaqEnergy
      rw [plaquette_shift, add_assoc, ← clockTranslation_add, add_comm (j : ℤ) a]
    simpa only [e, μ] using wilsonLaw_integral_shift (clockTranslation a) β haar (rowWeight f 0 k)
  have localRow (a : ℤ) (k : ℕ) (ha : 0 ≤ a) (hk : a + k ≤ h) (U V : Configuration g l)
      (same : ∀ e, plaquetteRowHalf d h e → U e = V e) :
      rowWeight f a k U = rowWeight f a k V := by
    unfold rowWeight
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : (j : ℤ) < k := by exact_mod_cast Finset.mem_range.mp hj
    dsimp only [f, plaquetteRowSource]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    let y := x + clockTranslation (a + j)
    have hyl : a + (j : ℤ) < (l.val : ℤ) := by omega
    have hy : siteTime y < h := by
      rw [siteTime_clock (hB x hx) (by positivity) hyl]
      omega
    change plaqEnergy y d U = plaqEnergy y d V
    by_cases hd : d.val.2 = timeAxis
    · have hp : plaqPosS h (y, d) := .inr ⟨hd, hy⟩
      obtain ⟨e1, e2, e3, e4⟩ := plaqPosS_links hl hp
      have all (e : Site l × Axis) (he : PZ h e) : U e = V e :=
        same e (by simpa [plaquetteRowHalf, hd] using he)
      dsimp only at e1 e2 e3 e4
      apply plaqEnergy_congr
      simp only [plaquette, all _ e1, all _ e2, all _ e3, all _ e4]
    · have hp : plaqPos h (y, d) := .inl ⟨hd, hy⟩
      obtain ⟨e1, e2, e3, e4⟩ := plaqPos_links hl hp
      have all (e : Site l × Axis) (he : linkPos h e) : U e = V e :=
        same e (by simpa [plaquetteRowHalf, hd] using he)
      dsimp only at e1 e2 e3 e4
      apply plaqEnergy_congr
      simp only [plaquette, all _ e1, all _ e2, all _ e3, all _ e4]
  have H := reflection_row_chessboard μ f (by omega : 0 < h) fcont R hRcont hRR hpres hrefl period shift
    (fun a b k m ha hk hb hm t => plaquetteRow_rp hl hh haar d hβ
      ((rowWeight_continuous fcont a k).add ((rowWeight_continuous fcont b m).const_mul t))
      (fun U V same => by rw [localRow a k ha hk U V same, localRow b m hb hm U V same]))
  rw [← hl] at H
  simpa [rowWeight, f, plaquetteRowSource, clockTranslation, μ] using H

private theorem permuteSite_clockTranslation (σ : Equiv.Perm Axis) (x : Site l) (i : ℤ) :
    permuteSite σ (x + clockTranslation i) = permuteSite σ x +
      Pi.single (σ timeAxis) (i : ZMod l.val) := by
  funext j
  simp only [permuteSite_apply, clockTranslation, Pi.add_apply, Pi.single_apply]
  by_cases e : j = σ timeAxis
  · simp [e]
  · have e' : σ.symm j ≠ timeAxis := fun he => e (σ.symm_apply_eq.mp he)
    simp [e, e']

include hl hh in
/-- Dissemination along any coordinate direction of the original Wilson
lattice, keeping every exact translate of the source set. -/
theorem wilson_plaquette_axis_chessboard {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (Site l)) (a : Axis) (hB : ∀ x ∈ B, x a = 0)
    (d : Directions) (s : ℝ) :
    (∫ U, Real.exp (s * ∑ x ∈ B, plaqEnergy x d U) ∂wilsonLaw g l β haar) ^ l.val ≤
      ∫ U, Real.exp (∑ j ∈ Finset.range l.val,
        s * ∑ x ∈ B, plaqEnergy (x + Pi.single a (j : ZMod l.val)) d U) ∂wilsonLaw g l β haar := by
  classical
  let σ : Equiv.Perm Axis := Equiv.swap timeAxis a
  have hσ : σ timeAxis = a := Equiv.swap_apply_left _ _
  let E := permuteSite (l := l) σ
  let B' := B.image E.symm
  let d' := (permuteDirections σ).symm d
  have hd : permuteDirections σ d' = d := (permuteDirections σ).apply_symm_apply d
  have hB' (x : Site l) (hx : x ∈ B') : x timeAxis = 0 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    change y (σ timeAxis) = 0
    rw [hσ]
    exact hB y hy
  have H := wilson_plaquette_row_chessboard (g := g) hl hh haar hβ B' hB' d' s
  have eqinit (U : Configuration g l) :
      (∑ x ∈ B', plaqEnergy x d' (permuteConf σ U)) = ∑ x ∈ B, plaqEnergy x d U := by
    dsimp only [B']
    rw [Finset.sum_image (fun _ _ _ _ e => E.symm.injective e)]
    have he (y : Site l) : permuteSite σ (E.symm y) = y := E.apply_symm_apply y
    simp_rw [plaqEnergy_permute, hd, he]
  have eqend (U : Configuration g l) (j : ℕ) :
      (∑ x ∈ B', plaqEnergy (x + clockTranslation (j : ℤ)) d' (permuteConf σ U)) =
        ∑ x ∈ B, plaqEnergy (x + Pi.single a (j : ZMod l.val)) d U := by
    dsimp only [B']
    rw [Finset.sum_image (fun _ _ _ _ e => E.symm.injective e)]
    have he (y : Site l) : permuteSite σ (E.symm y) = y := E.apply_symm_apply y
    simp_rw [plaqEnergy_permute, hd, permuteSite_clockTranslation, hσ, Int.cast_natCast, he]
  have hleft :
      (∫ U, Real.exp (s * ∑ x ∈ B', plaqEnergy x d' U) ∂wilsonLaw g l β haar) =
        ∫ U, Real.exp (s * ∑ x ∈ B, plaqEnergy x d U) ∂wilsonLaw g l β haar := by
    have he := (wilsonLaw_integral_permute σ β haar (fun U =>
      Real.exp (s * ∑ x ∈ B', plaqEnergy x d' U))).symm
    simp only [eqinit] at he
    exact he
  have hright :
      (∫ U, Real.exp (∑ j ∈ Finset.range l.val,
        s * ∑ x ∈ B', plaqEnergy (x + clockTranslation j) d' U) ∂wilsonLaw g l β haar) =
      ∫ U, Real.exp (∑ j ∈ Finset.range l.val,
        s * ∑ x ∈ B, plaqEnergy (x + Pi.single a (j : ZMod l.val)) d U) ∂wilsonLaw g l β haar := by
    have he := (wilsonLaw_integral_permute σ β haar (fun U =>
      Real.exp (∑ j ∈ Finset.range l.val, s * ∑ x ∈ B', plaqEnergy (x + clockTranslation j) d' U))).symm
    simp only [eqend] at he
    exact he
  rwa [hleft, hright] at H

private def axisGrid (l : ℕ+) (J : Finset Axis) : Finset (Site l) :=
  Finset.univ.filter fun x => ∀ i, i ∉ J → x i = 0

private theorem axisGrid_mem {J : Finset Axis} {x : Site l} :
    x ∈ axisGrid l J ↔ ∀ i, i ∉ J → x i = 0 := by
  simp [axisGrid]

private theorem axisGrid_empty : axisGrid l ∅ = {0} := by
  ext x
  rw [axisGrid_mem, Finset.mem_singleton]
  constructor
  · intro h
    exact funext fun i => h i (by simp)
  · rintro rfl i _
    rfl

private theorem axisGrid_univ : axisGrid l Finset.univ = Finset.univ := by simp [axisGrid]

private theorem axisGrid_insert_sum {J : Finset Axis} {a : Axis} (ha : a ∉ J) (F : Site l → ℝ) :
    (∑ j ∈ Finset.range l.val, ∑ x ∈ axisGrid l J, F (x + Pi.single a (j : ZMod l.val))) =
      ∑ x ∈ axisGrid l (insert a J), F x := by
  let w (p : ℕ × Site l) := F (p.2 + Pi.single a (p.1 : ZMod l.val))
  have h :
      (∑ p ∈ (Finset.range l.val) ×ˢ axisGrid l J, w p) =
        ∑ j ∈ Finset.range l.val, ∑ x ∈ axisGrid l J, F (x + Pi.single a (j : ZMod l.val)) :=
    Finset.sum_product (Finset.range l.val) (axisGrid l J) w
  rw [← h]
  apply Finset.sum_bij (fun p _ => p.2 + Pi.single a (p.1 : ZMod l.val))
  · intro p hp
    obtain ⟨_, hx⟩ := Finset.mem_product.mp hp
    apply axisGrid_mem.mpr
    intro i hi
    simp only [Finset.mem_insert, not_or] at hi
    simp [hi.1, axisGrid_mem.mp hx i hi.2]
  · intro p hp q hq e
    obtain ⟨hpj, hpx⟩ := Finset.mem_product.mp hp
    obtain ⟨hqj, hqx⟩ := Finset.mem_product.mp hq
    have hx := axisGrid_mem.mp hpx a ha
    have hy := axisGrid_mem.mp hqx a ha
    have hj := congrFun e a
    simp only [Pi.add_apply, Pi.single_eq_same, hx, hy, zero_add] at hj
    have hj' := congrArg ZMod.val hj
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hpj),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hqj)] at hj'
    exact Prod.ext hj' (add_right_cancel (by simpa only [hj'] using e))
  · intro y hy
    let j := (y a).val
    let x := Function.update y a 0
    have hj : j < l.val := ZMod.val_lt _
    have hx : x ∈ axisGrid l J := by
      apply axisGrid_mem.mpr
      intro i hi
      by_cases he : i = a
      · subst i; simp [x]
      · have hw : i ∉ insert a J := by simp [he, hi]
        exact (Function.update_of_ne he _ _).trans (axisGrid_mem.mp hy i hw)
    refine ⟨(j, x), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, hx⟩, ?_⟩
    funext i
    by_cases he : i = a
    · subst i
      simp [x, j]
    · simp [x, he]
  · intro p hp
    rfl

include hl hh in
/-- Full Wilson chessboard estimate for a plaquette energy. The reflected
copies occupy each torus site exactly once. -/
theorem wilson_plaquette_chessboard {β : ℝ} (hβ : 0 ≤ β) (d : Directions) (s : ℝ) :
    (∫ U, Real.exp (s * plaqEnergy 0 d U) ∂wilsonLaw g l β haar) ^ (l.val ^ 4) ≤
      ∫ U, Real.exp (s * ∑ x : Site l, plaqEnergy x d U) ∂wilsonLaw g l β haar := by
  classical
  let A (J : Finset Axis) := ∫ U, Real.exp (s * ∑ x ∈ axisGrid l J, plaqEnergy x d U)
    ∂wilsonLaw g l β haar
  have ha0 (J : Finset Axis) : 0 ≤ A J := integral_nonneg fun U => Real.exp_nonneg _
  have spread (J : Finset Axis) (a : Axis) (ha : a ∉ J) : A J ^ l.val ≤ A (insert a J) := by
    have h := wilson_plaquette_axis_chessboard hl hh haar hβ (axisGrid l J) a
      (fun x hx => axisGrid_mem.mp hx a ha) d s
    have eq (U : Configuration g l) : (∑ j ∈ Finset.range l.val,
        s * ∑ x ∈ axisGrid l J, plaqEnergy (x + Pi.single a (j : ZMod l.val)) d U) =
        s * ∑ x ∈ axisGrid l (insert a J), plaqEnergy x d U := by
      rw [← Finset.mul_sum, axisGrid_insert_sum ha (fun x => plaqEnergy x d U)]
    simpa only [eq, A] using h
  have many (J : Finset Axis) : A ∅ ^ (l.val ^ J.card) ≤ A J := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (ha0 _) _) ih _).trans (spread J a ha)
  simpa [A, axisGrid_empty, axisGrid_univ] using many (Finset.univ : Finset Axis)


/-- Uniform one-plaquette exponential moment for the Wilson law at running
coupling. The constant is independent of the site, torus, and coupling. -/
theorem wilson_plaquette_exponential_moment (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2 * h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) → ∀ (x : Site l) (d : Directions),
        ∫ U, Real.exp ((β / 2) * plaqEnergy x d U) ∂wilsonLaw g l β haar ≤ Real.exp D := by
  obtain ⟨D, hD, hMoment⟩ := wilson_action_exponential_moment haar
  refine ⟨D, hD, fun l h hl hh β hβ hβl x d => ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  have hexact := wilson_plaquette_chessboard hl hh haar hβ0 d (β / 2)
  have hshift :
      (∫ U, Real.exp ((β / 2) * plaqEnergy x d U) ∂wilsonLaw g l β haar) =
        ∫ U, Real.exp ((β / 2) * plaqEnergy 0 d U) ∂wilsonLaw g l β haar := by
    have shift (U : Configuration g l) : plaqEnergy 0 d (shiftConf x U) = plaqEnergy x d U := by
      unfold plaqEnergy
      rw [plaquette_shift, zero_add]
    have hh := wilsonLaw_integral_shift x β haar (fun U => Real.exp ((β / 2) * plaqEnergy 0 d U))
    simpa only [shift] using hh
  let μ := wilsonLaw g l β haar
  have hc1 : Continuous (fun U : Configuration g l =>
      Real.exp ((β / 2) * ∑ x : Site l, plaqEnergy x d U)) :=
    Real.continuous_exp.comp ((continuous_finsetSum _ fun x _ => plaqEnergy_continuous x d).const_mul _)
  have hc2 : Continuous (fun U : Configuration g l => Real.exp ((β / 2) * wilsonEnergy U)) :=
    Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)
  have integrated : (∫ U, Real.exp ((β / 2) * ∑ x : Site l, plaqEnergy x d U) ∂μ) ≤
      ∫ U, Real.exp ((β / 2) * wilsonEnergy U) ∂μ := by
    apply integral_mono (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro U
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [wilsonEnergy_eq_sum, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (f := fun j => plaqEnergy x j U) (fun j _ => plaqEnergy_nonneg x j U) (Finset.mem_univ d)
  rw [hshift]
  apply le_of_pow_le_pow_left₀ (show l.val ^ 4 ≠ 0 by positivity) (Real.exp_nonneg _)
  have hn := hexact.trans (integrated.trans (hMoment l β hβ hβl))
  refine hn.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- All local plaquette-energy moments have their inverse-coupling scale,
uniformly in volume. -/
theorem wilson_plaquette_inverse_coupling_moments (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2 * h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) → ∀ (x : Site l) (d : Directions) (k : ℕ),
        ∫ U, ((β / 2) * plaqEnergy x d U) ^ k ∂wilsonLaw g l β haar ≤
          (k.factorial : ℝ) * Real.exp D := by
  obtain ⟨D, hD, hExp⟩ := wilson_plaquette_exponential_moment g haar
  refine ⟨D, hD, fun l h hl hh β hβ hβl x d k => ?_⟩
  let μ := wilsonLaw g l β haar
  let f (U : Configuration g l) := (β / 2) * plaqEnergy x d U
  have hc : Continuous f := (plaqEnergy_continuous x d).const_mul _
  have h1 := (hc.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := μ)
  have h2 := ((Real.continuous_exp.comp hc).const_mul (k.factorial : ℝ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := μ)
  calc
    _ ≤ ∫ U, (k.factorial : ℝ) * Real.exp (f U) ∂μ := by
      apply integral_mono h1 h2
      intro U
      have hpos : 0 ≤ f U := mul_nonneg (by linarith) (plaqEnergy_nonneg x d U)
      have hf' : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hpow := (div_le_iff₀ hf').mp (Real.pow_div_factorial_le_exp (f U) hpos k)
      change (f U) ^ k ≤ (k.factorial : ℝ) * Real.exp (f U)
      exact hpow.trans_eq (mul_comm _ _)
    _ = (k.factorial : ℝ) * ∫ U, Real.exp (f U) ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hExp l h hl hh β hβ hβl x d) (Nat.cast_nonneg _)


/-- The large-energy probability on a specified finite plaquette set is
paid for by its exact cardinality. The estimate retains the Wilson law
on the full torus. -/
theorem wilson_plaquette_set_tail (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2 * h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) → ∀ (P : Finset (Site l × Directions)) (u : ℝ),
        wilsonLaw g l β haar {U | ∃ p ∈ P, u ≤ β * plaqEnergy p.1 p.2 U} ≤
          (P.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (D - u / 2)) := by
  obtain ⟨D, hD, hExp⟩ := wilson_plaquette_exponential_moment g haar
  refine ⟨D, hD, fun l h hl hh β hβ hβl P u => ?_⟩
  let μ := wilsonLaw g l β haar
  let event (p : Site l × Directions) := {U : Configuration g l | u ≤ β * plaqEnergy p.1 p.2 U}
  have single (p : Site l × Directions) : μ (event p) ≤ ENNReal.ofReal (Real.exp (D - u / 2)) := by
    let f (U : Configuration g l) := Real.exp ((β / 2) * plaqEnergy p.1 p.2 U)
    have hf : Continuous f := Real.continuous_exp.comp ((plaqEnergy_continuous p.1 p.2).const_mul _)
    let c := ENNReal.ofReal (Real.exp (u / 2))
    have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
    have ev : {U | c ≤ ENNReal.ofReal (f U)} = event p := by
      ext U
      change ENNReal.ofReal (Real.exp (u / 2)) ≤ ENNReal.ofReal (Real.exp ((β / 2) * plaqEnergy p.1 p.2 U)) ↔
        u ≤ β * plaqEnergy p.1 p.2 U
      rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), Real.exp_le_exp]
      rw [show (β / 2) * plaqEnergy p.1 p.2 U = (β * plaqEnergy p.1 p.2 U) / 2 by ring]
      exact div_le_div_iff_of_pos_right (by norm_num)
    have hMarkov := mul_meas_ge_le_lintegral (μ := μ)
      (ENNReal.measurable_ofReal.comp hf.measurable) c
    change c * μ {U | c ≤ ENNReal.ofReal (f U)} ≤ ∫⁻ U, ENNReal.ofReal (f U) ∂μ at hMarkov
    rw [ev, ← ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ => Real.exp_nonneg _)] at hMarkov
    have eq : c * ENNReal.ofReal (Real.exp (D - u / 2)) = ENNReal.ofReal (Real.exp D) := by
      unfold c
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    have hb := hMarkov.trans (ENNReal.ofReal_le_ofReal (hExp l h hl hh β hβ hβl p.1 p.2))
    apply (ENNReal.mul_le_mul_iff_left hc hctop).mp
    rw [mul_comm (μ (event p)) c, mul_comm (ENNReal.ofReal (Real.exp (D - u / 2))) c, eq]
    exact hb
  have eq : {U : Configuration g l | ∃ p ∈ P, u ≤ β * plaqEnergy p.1 p.2 U} =
      ⋃ p ∈ P, event p := by ext U; simp [event]
  change μ _ ≤ _
  rw [eq]
  calc
    _ ≤ ∑ p ∈ P, μ (event p) := measure_biUnion_finset_le P event
    _ ≤ ∑ _p ∈ P, ENNReal.ofReal (Real.exp (D - u / 2)) := Finset.sum_le_sum fun p _ => single p
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


include hl hh in
/-- The common reflection for arbitrary functions of the positive plaquette
rows of a fixed orientation. No interval or occupancy restriction is needed. -/
theorem wilson_energy_cut {β : ℝ} (hβ : 0 ≤ β) (d : Directions) :
    let μ := wilsonLaw g l β haar
    let localRead := fun F : Configuration g l → ℝ =>
      ∀ U V, (∀ x, siteTime x < h → plaqEnergy x d U = plaqEnergy x d V) → F U = F V
    ∃ R : Configuration g l → Configuration g l,
      (∀ x, siteTime x < h → ∀ U, plaqEnergy x d (R U) = plaqEnergy (reflSite x) d U) ∧
      ∀ F G : Configuration g l → ℝ, Continuous F → Continuous G → localRead F → localRead G →
        (∫ U, F U * G (R U) ∂μ)^2 ≤
          (∫ U, F U * F (R U) ∂μ) * (∫ U, G U * G (R U) ∂μ) := by
  intro μ localRead
  let R := plaquetteRowReflect (g := g) (l := l) d
  have hRcont : Continuous R := by
    by_cases hd : d.val.2 = timeAxis
    · simpa [R, plaquetteRowReflect, hd] using (reflConf_continuous (g := g) (l := l))
    · simpa [R, plaquetteRowReflect, hd] using (linkReflectedConf_continuous (g := g) (l := l))
  have hRR : Function.Involutive R := by
    by_cases hd : d.val.2 = timeAxis
    · have e : R = (reflConf (g := g) (l := l)) := by simp [R, plaquetteRowReflect, hd]
      rw [e]
      exact reflConf_reflConf
    · simpa [R, plaquetteRowReflect, hd] using (linkReflectedConf_involutive (g := g) (l := l))
  have hpres : MeasurePreserving R μ μ := by
    by_cases hd : d.val.2 = timeAxis
    · exact ⟨hRcont.measurable, by simpa [R, plaquetteRowReflect, hd, μ] using
        (wilsonLaw_map_reflConf (β := β) hl (by omega : 0 < h) haar)⟩
    · simpa [R, plaquetteRowReflect, hd, μ] using linkReflectedConf_preserves hl hh haar (β := β)
  refine ⟨R,?_,?_⟩
  · intro y hy U
    let x := Function.update y timeAxis (0 : ZMod l.val)
    let i := (siteTime y : ℤ)
    have hx : x timeAxis = 0 := Function.update_self ..
    have e : x + clockTranslation i = y := by
      funext j
      by_cases hj : j = timeAxis
      · subst j
        simp only [Pi.add_apply,hx,clockTranslation,Pi.single_eq_same,i,siteTime,
          Int.cast_natCast,ZMod.natCast_zmod_val,zero_add]
      · simp [x,clockTranslation,hj]
    have eq := plaqEnergy_reflect_row hl hh d hx
      (by unfold i; positivity : 0 ≤ i) (by unfold i; exact_mod_cast hy) U
    rw [← reflClock_link hx i,e] at eq
    exact eq
  · intro F G cf cg f g'
    apply reflection_cauchy_schwarz μ hRcont hRR hpres cf cg
    intro t
    apply plaquetteRow_rp hl hh haar d hβ (cf.add (cg.const_mul t))
    intro U V same
    have agree : ∀ y, siteTime y < h → plaqEnergy y d U = plaqEnergy y d V := by
      intro y hy
      by_cases hd : d.val.2 = timeAxis
      · have hp : plaqPosS h (y, d) := .inr ⟨hd, hy⟩
        obtain ⟨e1, e2, e3, e4⟩ := plaqPosS_links hl hp
        have all (e : Site l × Axis) (he : PZ h e) : U e = V e :=
          same e (by simpa [plaquetteRowHalf, hd] using he)
        dsimp only at e1 e2 e3 e4
        apply plaqEnergy_congr
        simp only [plaquette, all _ e1, all _ e2, all _ e3, all _ e4]
      · have hp : plaqPos h (y, d) := .inl ⟨hd, hy⟩
        obtain ⟨e1, e2, e3, e4⟩ := plaqPos_links hl hp
        have all (e : Site l × Axis) (he : linkPos h e) : U e = V e :=
          same e (by simpa [plaquetteRowHalf, hd] using he)
        dsimp only at e1 e2 e3 e4
        apply plaqEnergy_congr
        simp only [plaquette, all _ e1, all _ e2, all _ e3, all _ e4]
    simp only [Pi.add_apply,f U V agree,g' U V agree]

end WilsonRow

end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_plaquette_row_chessboard
#print axioms Foundations.Substitutions.WilsonTick.wilson_plaquette_chessboard
#print axioms Foundations.Substitutions.WilsonTick.wilson_plaquette_inverse_coupling_moments
#print axioms Foundations.Substitutions.WilsonTick.wilson_plaquette_set_tail
