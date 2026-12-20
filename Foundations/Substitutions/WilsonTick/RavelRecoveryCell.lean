import Foundations.Substitutions.WilsonTick.RavelRecoveryPrice

/-! # Recovery of the centered trace pair under the same Wilson law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def recoveredCell (n : ℕ) (x : Site l) (U : Configuration g l) :=
  ∑ d : Directions, (∑ b : Corner, recoveredPrice n (x + cellOffset d b) d U) / 16

theorem recoveredCell_continuous (n : ℕ) (x : Site l) :
    Continuous (recoveredCell (g := g) n x) :=
  continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun b _ =>
    recoveredPrice_continuous n (x + cellOffset d b) d).div_const _

private theorem corner_bound (f : Corner → ℝ) {B : ℝ} (h : ∀ b, |f b| ≤ B) :
    |(∑ b, f b) / 16| ≤ B := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16),div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun b _ => h b).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    show Fintype.card Axis = 4 from Fintype.card_fin _,nsmul_eq_mul]
  push_cast
  ring

private theorem uniform_cell (f : Directions → Corner → ℝ) {B : ℝ} (h : ∀ d b, |f d b| ≤ B) :
    |∑ d, (∑ b, f d b) / 16| ≤ 6 * B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun d _ => corner_bound _ (h d)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,nsmul_eq_mul]
  norm_num

theorem cell_limits (n : ℕ) (x : Site l) (U : Configuration g l) :
    |cellEnergy x U| ≤ 12 ∧ |recoveredCell n x U| ≤ 24 := by
  constructor
  · exact (uniform_cell (fun d b => plaqEnergy (x+cellOffset d b) d U)
      (fun d b => (price_bounds n _ _ U).1)).trans_eq (by norm_num)
  · exact (uniform_cell (fun d b => recoveredPrice n (x+cellOffset d b) d U)
      (fun d b => (price_bounds n _ _ U).2)).trans_eq (by norm_num)

private theorem cell_error (n : ℕ) (x : Site l) (U : Configuration g l) {δ : ℝ} (hd : 0 < δ) :
    δ * |cellEnergy x U - recoveredCell n x U| ≤
      ∑ d : Directions, (recoveryLoss d.val.1 d.val.2 n U + δ^2) := by
  rw [cellEnergy,recoveredCell,← Finset.sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hd.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [← sub_div,← Finset.sum_sub_distrib,← abs_of_pos hd,← abs_mul,← mul_div_assoc,Finset.mul_sum]
  apply corner_bound
  intro b
  let z := x + cellOffset d b
  have h := price_error n z d U
  rw [abs_of_pos hd,abs_mul,abs_of_pos hd]
  nlinarith [sq_nonneg (|plaqEnergy z d U - recoveredPrice n z d U| - 2*δ)]

private theorem intC {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_cell_error (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (n : ℕ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ i j, (∫ U, recoveryLoss i j n U ∂μ) ≤ 8 * δ^2) (x : Site l) :
    (∫ U, |cellEnergy x U - recoveredCell n x U| ∂μ) ≤ 54*δ := by
  let f (d : Directions) (U : Configuration g l) := recoveryLoss d.val.1 d.val.2 n U + δ^2
  have hi (d) : Integrable (f d) μ :=
    (intC (recoveryLoss_continuous _ _ n)).add (integrable_const _)
  apply le_of_mul_le_mul_left _ hd
  rw [← integral_const_mul]
  apply (integral_mono (intC (continuous_const.mul
    (((cellEnergy_continuous x).sub (recoveredCell_continuous n x)).abs)))
    (integrable_finsetSum _ fun d _ => hi d) (fun U => cell_error n x U hd)).trans
  rw [integral_finsetSum _ fun d _ => hi d]
  have per (d : Directions) : (∫ U, f d U ∂μ) ≤ 9*δ^2 := by
    unfold f
    rw [integral_add (intC (recoveryLoss_continuous _ _ _)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    linarith [h d.val.1 d.val.2]
  apply (Finset.sum_le_sum fun d _ => per d).trans_eq
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,nsmul_eq_mul]
  push_cast
  ring

section Stability
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

private def ctr (f : X → ℝ) (x : X) := f x - ∫ y, f y ∂μ

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
private theorem ctr_bound {f : X → ℝ} {b : ℝ} (h : ∀ x, |f x| ≤ b) (x : X) :
    |ctr μ f x| ≤ 2*b := by
  have e : |∫ y, f y ∂μ| ≤ b := by
    rw [← Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := b)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h y)
    simpa using hh
  exact (abs_sub _ _).trans ((add_le_add (h x) e).trans_eq (two_mul _).symm)

private theorem ctr_error {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (h : (∫ y, |f y - g y| ∂μ) ≤ r) :
    (∫ y, |ctr μ f y - ctr μ g y| ∂μ) ≤ 2*r := by
  have b : |(∫ y, f y ∂μ) - ∫ y, g y ∂μ| ≤ r := by
    rw [← integral_sub (intC hf) (intC hg),← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using h)
  have a : Continuous (ctr μ f) := hf.sub continuous_const
  have c : Continuous (ctr μ g) := hg.sub continuous_const
  have q : Integrable (fun y => |f y - g y|) μ := intC (hf.sub hg).abs
  have pt (y : X) : |ctr μ f y - ctr μ g y| ≤ |f y - g y| + r := by
    rw [ctr,ctr,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl b)
  apply (integral_mono (intC (a.sub c).abs) (q.add (integrable_const r)) pt).trans
  simp only [Pi.add_apply]
  rw [integral_add q (integrable_const r),integral_const,probReal_univ,one_smul,two_mul]
  exact add_le_add h le_rfl

private theorem pair_error {f g F G : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hF : Continuous F) (hG : Continuous G)
    (bg : ∀ y, |g y| ≤ 12) (bF : ∀ y, |F y| ≤ 24)
    {r : ℝ} (ef : (∫ y, |f y - F y| ∂μ) ≤ r) (eg : (∫ y, |g y - G y| ∂μ) ≤ r) :
    |(∫ y, ctr μ f y * ctr μ g y ∂μ) - ∫ y, ctr μ F y * ctr μ G y ∂μ| ≤ 144*r := by
  have c {u : X → ℝ} (hu : Continuous u) : Continuous (ctr μ u) := hu.sub continuous_const
  have l : Integrable (fun y => ctr μ f y * ctr μ g y) μ := intC ((c hf).mul (c hg))
  have u : Integrable (fun y => ctr μ F y * ctr μ G y) μ := intC ((c hF).mul (c hG))
  rw [← integral_sub l u,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have a : Integrable (fun y => 24 * |ctr μ f y - ctr μ F y|) μ :=
    (intC ((c hf).sub (c hF)).abs).const_mul _
  have b : Integrable (fun y => 48 * |ctr μ g y - ctr μ G y|) μ :=
    (intC ((c hg).sub (c hG)).abs).const_mul _
  have pt (y : X) : ‖ctr μ f y * ctr μ g y - ctr μ F y * ctr μ G y‖ ≤
      24 * |ctr μ f y - ctr μ F y| + 48 * |ctr μ g y - ctr μ G y| := by
    rw [Real.norm_eq_abs,show ctr μ f y * ctr μ g y - ctr μ F y * ctr μ G y =
      ctr μ g y * (ctr μ f y - ctr μ F y) + ctr μ F y * (ctr μ g y - ctr μ G y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((ctr_bound μ bg y).trans_eq (by norm_num)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((ctr_bound μ bF y).trans_eq (by norm_num)) (abs_nonneg _))
  apply (integral_mono (intC (((c hf).mul (c hg)).sub ((c hF).mul (c hG))).norm)
    (a.add b) pt).trans
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_const_mul,integral_const_mul]
  linarith [ctr_error μ hf hF ef,ctr_error μ hg hG eg]
end Stability

def recoveredPair (μ : Measure (Configuration g l)) (n : ℕ) (x y : Site l) :=
  ∫ U, ctr μ (recoveredCell n x) U * ctr μ (recoveredCell n y) U ∂μ

theorem recoveredPair_mesh {C : WilsonFamily g} (hg : g.IsSimple) (reg : WilsonRegularity C)
    (n k q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, (C.period p).val ≤ (C.denominator N).val ^ q →
      let L := C.period p * C.denominator N
      let μ := wilsonLaw g L (C.beta N p) C.haar
      ∀ t : ℝ, 1 ≤ t → (C.mesh N)⁻¹ ≤ t^n → ∀ x y : Site L,
        |cellPair μ x y - recoveredPair μ
          (recoveryDepth (C.mesh N)⁻¹ t (8*(q+1)+k*2)) x y| ≤ 7776 * C.mesh N^k := by
  have : IsProbabilityMeasure C.haar := C.probability
  filter_upwards [recovery_mesh_mean hg reg n (k*2) q] with N h
  intro p hp L μ t ht hD x y
  let m := recoveryDepth (C.mesh N)⁻¹ t (8*(q+1)+k*2)
  have he (z : Site L) :
      (∫ U, |cellEnergy z U - recoveredCell m z U| ∂μ) ≤ 54*C.mesh N^k := by
    apply mean_cell_error μ m (by unfold WilsonFamily.mesh; positivity)
    intro i j
    rw [← pow_mul]
    exact h p hp t ht hD i j
  exact (pair_error μ (cellEnergy_continuous x) (cellEnergy_continuous y)
    (recoveredCell_continuous m x) (recoveredCell_continuous m y)
    (fun U => (cell_limits m y U).1) (fun U => (cell_limits m x U).2)
    (he x) (he y)).trans_eq (by ring)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.recoveredPair_mesh
