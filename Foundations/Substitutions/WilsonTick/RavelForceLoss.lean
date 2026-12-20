import Foundations.Substitutions.WilsonTick.RavelForceHessian

/-! # Uniform loss for a Wilson link against arbitrary bounded probes -/
namespace Foundations.Substitutions.WilsonTick.Force
open MeasureTheory YangMills Filter Topology Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}


theorem incident_cont (x : Site l) (i : Axis) : Continuous (incident (g := g) x i) :=
  continuous_finsetSum _ fun _ _ => (raw_cont _ _ _).add (raw_cont _ _ _)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem incident_bound :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h → ∀ β : ℝ, 2 ≤ β →
      β ≤ l.val → ∀ (x : Site l) (i : Axis),
        β * (∫ U, incident x i U ∂wilsonLaw g l β haar) ≤ K := by
  obtain ⟨D,_,mom⟩ := wilson_plaquette_inverse_coupling_moments g haar
  refine ⟨12 * Real.exp D,by positivity,fun l h hl hh β hb fit x i => ?_⟩
  let μ := wilsonLaw g l β haar
  have bound (z : Site l) (a b : Axis) (ne : a ≠ b) :
      β * (∫ U, rawPrice z a b U ∂μ) ≤ 2 * Real.exp D := by
    have ordered (u v : Axis) (lt : u < v) :
        β * (∫ U, rawPrice z u v U ∂μ) ≤ 2 * Real.exp D := by
      let d : Directions := ⟨(u,v),lt⟩
      have e := mom l h hl hh β hb fit z d 1
      simp only [pow_one,integral_const_mul,Nat.factorial_one,Nat.cast_one,one_mul] at e
      change β * (∫ U, plaqEnergy z d U ∂wilsonLaw g l β haar) ≤ _
      linarith
    rcases ne.lt_or_gt with lt|gt
    · exact ordered a b lt
    · simp_rw [raw_flip z b a]; exact ordered b a gt
  have hi (z : Site l) (j : Axis) : Integrable (rawPrice z i j) μ := wilsonRealInt (raw_cont _ _ _)
  let S := Finset.univ.erase i
  have card : S.card = 3 := by
    rw [show S = Finset.univ.erase i from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,show Fintype.card Axis = 4 from Fintype.card_fin _]
  have hj (j : Axis) : Integrable (fun U => rawPrice x i j U + rawPrice (x-Pi.single j 1) i j U) μ :=
    (hi x j).add (hi _ _)
  unfold incident
  rw [integral_finsetSum _ (fun j _ => hj j),
    Finset.mul_sum]
  refine le_trans (b := ∑ _ ∈ S, 4 * Real.exp D) (Finset.sum_le_sum fun j hj => ?_) ?_
  · have ne := (Finset.mem_erase.mp hj).1.symm
    rw [integral_add (hi x j) (hi (x-Pi.single j 1) j),mul_add]
    exact (add_le_add (bound x i j ne) (bound _ i j ne)).trans_eq (by ring)
  · rw [Finset.sum_const,card,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem defect_budget :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h → ∀ β : ℝ, 2 ≤ β →
      β ≤ l.val → ∀ (x : Site l) (i : Axis) (v : WilsonColor g),
      ∀ F : Configuration g l → ℝ, Continuous F → (∀ U, |F U| ≤ 1) →
      |∫ U, (6*‖v‖^2 - hessian x i v U)*F U ∂wilsonLaw g l β haar| ≤ K*‖v‖^2/β := by
  obtain ⟨B,hB,inc⟩ := incident_bound haar
  let m := ((g.n+1:ℕ):ℝ)
  have mp : 0 < m := by unfold m; positivity
  refine ⟨m*B,by positivity,fun l h hl hh β hb fit x i v F cf small => ?_⟩
  let μ := wilsonLaw g l β haar
  have hd := (hessian_derivative (by omega) x i v).rate
  have hi : Integrable (fun U => (6*‖v‖^2 - hessian x i v U)*F U) μ :=
    wilsonRealInt ((continuous_const.sub hd).mul cf)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have cost : Integrable (fun U => m*‖v‖^2 * incident x i U) μ :=
    wilsonRealInt ((incident_cont _ _).const_mul _)
  refine (integral_mono hi.norm cost ?_).trans ?_
  · intro U
    obtain ⟨lo,up⟩ := loss_bound x i v U
    dsimp only
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg lo]
    exact (mul_le_of_le_one_right lo (small U)).trans up
  rw [integral_const_mul,le_div_iff₀ (by linarith : 0 < β)]
  have a := inc l h hl hh β hb fit x i
  exact le_trans (le_of_eq (by ring :
    m*‖v‖^2 * (∫ U, incident x i U ∂μ) * β =
      m*‖v‖^2 * (β * ∫ U, incident x i U ∂μ)))
    ((mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ m*‖v‖^2)).trans_eq (by ring))

end
end Foundations.Substitutions.WilsonTick.Force
