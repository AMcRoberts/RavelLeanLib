import Foundations.Substitutions.WilsonTick.RavelCurvatureSweep

/-! # Mean-square recovery in the original interacting measure -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem compose_pair {X K V : Type} [TopologicalSpace X] [TopologicalSpace K]
    [TopologicalSpace V] (f : K × V → V) (hf : Continuous f) {u : X → K} {v : X → V}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => f (u x,v x)) :=
  hf.comp (hu.prodMk hv)

private theorem adjoint_cont {X : Type} [TopologicalSpace X] (G : YM.Gauge)
    {u : X → G.El} {v : X → G.Color} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => G.adjoint (u x) (v x)) :=
  compose_pair _ (colorAction_continuous G) hu hv

theorem sweep_residual_continuous (i j : Axis) (n : ℕ) (x : Site l) :
    Continuous (fun U : Configuration g l => (actualFace U i j - recoverFace U i j n) x) := by
  simp_rw [recoverFace_residual]
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,Module.End.one_apply]
    exact (gaugeCore g).continuous_curvature.comp (plaquette_continuous x i j)
  | succ n ih =>
    let F := fun U : Configuration g l => (heatStep U ^ n) (actualFace U i j)
    have cf (z : Site l) : Continuous (fun U => F U z) := ih z
    have df (k : Axis) (z : Site l) :
        Continuous (fun U => covForward U k (F U).ofLp z) :=
      (adjoint_cont (gaugeCore g) (continuous_apply (z,k)) (cf (z+Pi.single k 1))).sub (cf z)
    have db (k : Axis) : Continuous (fun U => covBack U k (covForward U k (F U).ofLp) x) :=
      (df k x).sub (adjoint_cont (gaugeCore g) (continuous_apply (x-Pi.single k 1,k)).inv
        (df k (x-Pi.single k 1)))
    have lap : Continuous (fun U => colorLaplace U (F U).ofLp x) := by
      simp only [colorLaplace,Finset.sum_apply]
      exact continuous_finsetSum _ fun k _ => db k
    have eq (U : Configuration g l) :
        (heatStep U ^ (n+1)) (actualFace U i j) x =
          F U x - (1/16:ℝ) • (-colorLaplace U (F U).ofLp x) := by
      rw [pow_succ' (heatStep U),Module.End.mul_apply]
      change (F U - (1/16:ℝ) • ((colorGradient U).adjoint (colorGradient U (F U)))) x = _
      rw [colorLaplace_factor]
      rfl
    simp_rw [eq]
    exact (cf x).sub ((continuous_const (y := (1/16:ℝ))).smul lap.neg)

def recoveryLoss (i j : Axis) (n : ℕ) (U : Configuration g l) :=
  ‖actualFace U i j - recoverFace U i j n‖^2

theorem recoveryLoss_continuous (i j : Axis) (n : ℕ) :
    Continuous (recoveryLoss (g := g) (l := l) i j n) := by
  unfold recoveryLoss
  simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Site l => WilsonColor g)]
  exact continuous_finsetSum _ fun x _ => (sweep_residual_continuous i j n x).norm.pow 2

theorem loss_bound (i j : Axis) (n : ℕ) (U : Configuration g l) :
    recoveryLoss i j n U ≤ (l.val:ℝ)^4 * 4 := by
  unfold recoveryLoss
  rw [recoverFace_residual]
  induction n with
  | zero => simpa using face_norm_bound U i j
  | succ n ih =>
    rw [pow_succ' (heatStep U),Module.End.mul_apply]
    exact (heat_dissipation U _).trans ((sub_le_self _ (by positivity)).trans ih)

theorem mean_recovery (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    {R : ℝ} (hr : 0 < R) (i j : Axis) (n : ℕ) :
    (∫ U, recoveryLoss i j n U ∂μ) ≤
      (Real.exp (-(n:ℝ)/(16*R)) + μ.real (weakGradient g l R)) * ((l.val:ℝ)^4 * 4) := by
  let A := weakGradient g l R
  let B := toMeasurable μ A
  let M := (l.val:ℝ)^4 * 4
  let r := Real.exp (-(n:ℝ)/(16*R))
  have hm : MeasurableSet B := measurableSet_toMeasurable μ A
  have hi : Integrable (recoveryLoss (g := g) (l := l) i j n) μ :=
    (recoveryLoss_continuous i j n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (B.indicator (fun _ => M)) μ := (integrable_const _).indicator hm
  have pt (U : Configuration g l) : recoveryLoss i j n U ≤ r*M + B.indicator (fun _ => M) U := by
    by_cases h : U ∈ B
    · rw [Set.indicator_of_mem h]
      exact (loss_bound i j n U).trans (le_add_of_nonneg_left (by unfold r M; positivity))
    · rw [Set.indicator_of_notMem h,add_zero]
      exact recoverFace_decay U hr (fun hu => h (subset_toMeasurable μ A hu)) i j n
  apply (integral_mono hi ((integrable_const (r*M)).add hb) pt).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hb,integral_const,probReal_univ,one_smul,
    integral_indicator hm,setIntegral_const,smul_eq_mul,add_mul]
  have e : μ.real B = μ.real A := congrArg ENNReal.toReal (measure_toMeasurable A)
  rw [e]

def recoveryDepth (D t : ℝ) (a : ℕ) : ℕ := ⌈Real.log (D^a) * (16*t^4)⌉₊

private theorem depth_price {D t : ℝ} (hd : 0 < D) (ht : 1 ≤ t) (a : ℕ) :
    Real.exp (-(recoveryDepth D t a : ℝ) / (16*t^4)) ≤ D⁻¹ ^ a := by
  have ht' : 0 < t := by linarith
  rw [neg_div,Real.exp_neg,inv_pow]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < D^a)).mpr
  have h := (le_div_iff₀ (by positivity : 0 < 16*t^4)).mpr
    (Nat.le_ceil (Real.log (D^a) * (16*t^4)))
  exact (Real.log_le_iff_le_exp (by positivity)).mp h

private theorem pay_volume {D L : ℝ} (hd : 0 < D) (hl : 1 ≤ L)
    (k q : ℕ) (h : L ≤ D^(q+1)) :
    (D⁻¹^(8*(q+1)+k) + L^4 * D⁻¹^(8*(q+1)+k)) * (L^4 * 4) ≤ 8*D⁻¹^k := by
  let a := D⁻¹^(8*(q+1)+k)
  have ha : 0 < a := by unfold a; positivity
  have b : a ≤ L^4 * a := le_mul_of_one_le_left ha.le (one_le_pow₀ hl)
  have h8 : L^8 * a ≤ D⁻¹^k := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h 8) ha.le).trans_eq
    unfold a
    rw [← pow_mul,Nat.mul_comm (q+1) 8,pow_add,← mul_assoc,inv_pow,mul_inv_cancel₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (add_le_add b (le_refl (L^4*a))) (by positivity : 0 ≤ L^4 * 4)).trans
  change (L^4*a + L^4*a) * (L^4*4) ≤ _
  linarith

theorem recovery_mesh_mean {C : WilsonFamily g} (hg : g.IsSimple) (reg : WilsonRegularity C)
    (n k q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, (C.period p).val ≤ (C.denominator N).val ^ q →
      let L := C.period p * C.denominator N
      ∀ t : ℝ, 1 ≤ t → (C.mesh N)⁻¹ ≤ t^n → ∀ i j,
        (∫ U, recoveryLoss i j (recoveryDepth (C.mesh N)⁻¹ t (8*(q+1)+k)) U
          ∂wilsonLaw g L (C.beta N p) C.haar) ≤ 8 * C.mesh N ^ k := by
  have : IsProbabilityMeasure C.haar := C.probability
  let a := 8*(q+1)+k
  filter_upwards [gradient_mesh_tail hg reg n a] with N h
  intro p hp L t ht hD i j
  let D := (C.mesh N)⁻¹
  have md : 0 < D := by unfold D WilsonFamily.mesh; positivity
  have hl : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  have le : (L.val:ℝ) ≤ D^(q+1) := by
    unfold D WilsonFamily.mesh
    rw [inv_inv,pow_succ]
    exact_mod_cast (show L.val ≤ (C.denominator N).val^q * (C.denominator N).val from
      Nat.mul_le_mul_right _ hp)
  have tp : 0 < t := by linarith
  have e : D⁻¹ = C.mesh N := inv_inv _
  have b := depth_price md ht a
  have v := pay_volume md hl k q le
  rw [e] at b v
  exact (mean_recovery _ (by positivity : 0 < t^4) i j _).trans
    ((mul_le_mul_of_nonneg_right (add_le_add b (h p t ht hD)) (by positivity)).trans v)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.recovery_mesh_mean
