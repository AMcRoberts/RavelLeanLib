import Foundations.Substitutions.WilsonTick.RavelContactCells
import Foundations.Substitutions.WilsonTick.RavelForceInformation

/-! # Joint Wilson force characteristic functions with no cardinality loss -/
namespace Foundations.Substitutions.WilsonTick.Force
open MeasureTheory YangMills Filter Topology Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}


abbrev Link (l : ℕ+) := Site l × Axis

def phase (β : ℝ) (v : Link l → WilsonColor g) (S : Finset (Link l)) (U : Configuration g l) :=
  ∑ e ∈ S, score β e.1 e.2 (v e) U

theorem phase_cont (β : ℝ) (v : Link l → WilsonColor g) (S : Finset (Link l)) :
    Continuous (phase β v S) :=
  continuous_finsetSum _ fun _ _ => score_cont _ _ _ _

def discount (v : WilsonColor g) := Real.exp (-3*‖v‖^2)

theorem discount_range (v : WilsonColor g) : 0 < discount v ∧ discount v ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))⟩

def Separate (S : Finset (Link l)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (incidentFaces e) (incidentFaces f)

def Outside (S : Finset (Link l)) (F : Configuration g l → ℝ) : Prop :=
  ∀ e ∈ S, ∀ u U, F (editLink e u U) = F U

set_option maxHeartbeats 500000 in
theorem joint (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
    ∀ β : ℝ, 2 ≤ β → β ≤ l.val → ∀ v : Link l → WilsonColor g,
    ∀ F : Configuration g l → ℝ, Continuous F → (∀ U, |F U| ≤ 1) →
    ∀ a : ℝ, ∀ S : Finset (Link l), Separate S → Outside S F →
      let μ := wilsonLaw g l β haar
      let q := ∏ e ∈ S, discount (v e)
      |(∫ U, Real.cos (phase β v S U + a) * F U ∂μ) -
        q * (Real.cos a * ∫ U, F U ∂μ)| ≤ (1-q)*(K/β) := by
  obtain ⟨B,hB,one⟩ := gaussian haar
  refine ⟨2*B,by positivity,fun l h hl hh β hb fit v F cf small a S => ?_⟩
  let μ := wilsonLaw g l β haar
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp [phase,integral_const_mul]
  | @insert e S he ih =>
    intro sep out
    let A := fun U => phase β v S U + a
    have ca : Continuous A := (phase_cont β v S).add continuous_const
    let C := fun U => Real.cos (A U) * F U
    let D := fun U => Real.sin (A U) * F U
    have cc : Continuous C := (Real.continuous_cos.comp ca).mul cf
    have cd : Continuous D := (Real.continuous_sin.comp ca).mul cf
    have sc (U) : |C U| ≤ 1 := by
      unfold C
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (small U)
    have sd (U) : |D U| ≤ 1 := by
      unfold D
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (small U)
    have prev (f) (hf : f ∈ S) : f ∈ insert e S := Finset.mem_insert_of_mem hf
    have fixed (u U) : A (editLink e u U) = A U := by
      unfold A phase
      refine congrArg (· + a) (Finset.sum_congr rfl ?_)
      intro f hf
      have dis := sep e (Finset.mem_insert_self ..) f (prev f hf)
        (by intro eq; subst f; exact he hf)
      unfold score
      exact congrArg (Real.sqrt β * ·) (force_away dis u (v f) U)
    have ff := out e (Finset.mem_insert_self ..)
    have L := one l h hl hh β hb fit e.1 e.2 (v e) _ _ cos_wave C cc sc
      (fun u U => by change C (editLink e u U) = _; unfold C; rw [fixed,ff])
    have R := one l h hl hh β hb fit e.1 e.2 (v e) _ _ sin_wave D cd sd
      (fun u U => by change D (editLink e u U) = _; unfold D; rw [fixed,ff])
    have p := ih (fun x hx y hy => sep x (prev x hx) y (prev y hy))
      (fun f hf => out f (prev f hf))
    let X := score β e.1 e.2 (v e)
    let q := discount (v e)
    let Q := ∏ f ∈ S, discount (v f)
    let Z := Real.cos a * ∫ U, F U ∂μ
    let T := ∫ U, C U ∂μ
    let Y : ℝ := ∫ U, Real.cos (X U) * C U ∂μ
    let V : ℝ := ∫ U, Real.sin (X U) * D U ∂μ
    simp only [Real.cos_zero,one_mul] at L
    simp only [Real.sin_zero,zero_mul,mul_zero,sub_zero] at R
    change |Y - q*T| ≤ (1-q)*(B/β) at L
    change |V| ≤ (1-q)*(B/β) at R
    change |T - Q*Z| ≤ (1-Q)*(2*B/β) at p
    have split : (∫ U, Real.cos (phase β v (insert e S) U + a)*F U ∂μ) = Y-V := by
      have cx : Continuous X := score_cont _ _ _ _
      have h1 : Integrable (fun U => Real.cos (X U) * C U) μ := wilsonRealInt ((Real.continuous_cos.comp cx).mul cc)
      have h2 : Integrable (fun U => Real.sin (X U) * D U) μ := wilsonRealInt ((Real.continuous_sin.comp cx).mul cd)
      unfold Y V
      rw [← integral_sub h1 h2]
      apply integral_congr_ae
      filter_upwards with U
      have eq : phase β v (insert e S) U + a = X U + A U := by
        unfold phase A X
        rw [Finset.sum_insert he,add_assoc]
        rfl
      rw [eq,Real.cos_add]
      unfold C D
      ring
    dsimp only
    rw [Finset.prod_insert he,split]
    change |Y-V-q*Q*Z| ≤ (1-q*Q)*(2*B/β)
    have qp : 0 ≤ q := (discount_range _).1.le
    simp only [div_eq_mul_inv] at L R p ⊢
    have err := (abs_le.mp p)
    rw [abs_le] at L R ⊢
    constructor <;> linarith only [L.1,L.2,R.1,R.2,
      mul_le_mul_of_nonneg_left err.1 qp,mul_le_mul_of_nonneg_left err.2 qp]

end
end Foundations.Substitutions.WilsonTick.Force
#print axioms Foundations.Substitutions.WilsonTick.Force.joint
