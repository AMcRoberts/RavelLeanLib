import Foundations.Substitutions.WilsonTick.RavelLogDilation
import Foundations.Substitutions.WilsonTick.RavelSpectralTrace

/-! # Simultaneous scale coefficients of the two Wilson sectors
A common subsequence is chosen before the time argument. Only the
logarithmic means are asserted to converge along it.
-/
namespace Foundations.Substitutions.WilsonTick.LogTrace
open MeasureTheory Filter Set Topology
noncomputable section
variable {ρ τ : Measure ℝ} {a L : ℕ → ℝ}

/-- The seventh power and its normalization arise from the dilation law. -/
theorem density_read (A : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ E in Ioi (0:ℝ), Real.exp (-t*E) * (A/5040 * E^7)) = A/t^8 := by
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => Real.exp (-s)*s^7) 0 ht
  rw [mul_zero,integral_exp_neg_mul_pow_seven,smul_eq_mul] at h
  have eq (E : ℝ) : Real.exp (-t*E) * (A/5040 * E^7) =
      A/(5040*t^7) * (Real.exp (-(t*E))*(t*E)^7) := by
    rw [neg_mul]
    field_simp
  simp_rw [eq]
  rw [integral_const_mul,h]
  field_simp

def Coefficient (ρ : Measure ℝ) (a L : ℕ → ℝ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ t : ℝ, 0 < t →
    Tendsto (fun n => mean (profile ρ t) (a n) (L n)) atTop
      (𝓝 (∫ E in Ioi (0:ℝ), Real.exp (-t*E) * (A/5040 * E^7)))

theorem extract (cap : TraceControlled ρ)
    (ha : Tendsto a atTop atTop) (hl : Tendsto L atTop atTop) :
    ∃ A ∈ Icc (0:ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => mean (read ρ) (a (φ i)) (L (φ i))) atTop (𝓝 A) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((ha.eventually_ge_atTop 1).and (hl.eventually_gt_atTop 0))
  have b (i : ℕ) := mean_range cap (hk (i+k) (Nat.le_add_left ..)).1
    (hk (i+k) (Nat.le_add_left ..)).2
  obtain ⟨A,hA,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq b
  exact ⟨A,hA,fun i => φ i+k,fun _ _ lt => Nat.add_lt_add_right (hφ lt) _,h⟩

theorem paired (hr : ρ (Iio 0) = 0) (cr : HasEnergyCutoffs ρ) (br : TraceControlled ρ)
    (ht : τ (Iio 0) = 0) (ct : HasEnergyCutoffs τ) (bt : TraceControlled τ)
    (cap : TraceControlled (ρ+τ))
    (ha : Tendsto a atTop atTop) (hl : Tendsto L atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A B : ℝ, A+B ≤ 1 ∧
      Coefficient ρ (a ∘ φ) (L ∘ φ) A ∧ Coefficient τ (a ∘ φ) (L ∘ φ) B ∧
      Coefficient (ρ+τ) (a ∘ φ) (L ∘ φ) (A+B) := by
  obtain ⟨A,hA,u,hu,lim⟩ := extract br ha hl
  obtain ⟨B,hB,v,hv,lim'⟩ := extract bt (ha.comp hu.tendsto_atTop) (hl.comp hu.tendsto_atTop)
  let φ := u ∘ v
  have hφ : StrictMono φ := hu.comp hv
  have sa := ha.comp hφ.tendsto_atTop
  have sl := hl.comp hφ.tendsto_atTop
  have r : Tendsto (fun n => mean (read ρ) ((a ∘ φ) n) ((L ∘ φ) n)) atTop (𝓝 A) :=
    lim.comp hv.tendsto_atTop
  have s : Tendsto (fun n => mean (read τ) ((a ∘ φ) n) ((L ∘ φ) n)) atTop (𝓝 B) := lim'
  have add (x : ℝ) : read (ρ+τ) x = read ρ x + read τ x := by
    unfold read energyRead
    rw [integral_add_measure (energyRead_integrable cr (Real.exp_pos _))
        (energyRead_integrable ct (Real.exp_pos _)),mul_add]
  have both : Tendsto (fun n => mean (read (ρ+τ)) ((a ∘ φ) n) ((L ∘ φ) n)) atTop (𝓝 (A+B)) := by
    apply (r.add s).congr
    intro n
    simp only [mean,add,intervalIntegral.integral_add ((cont hr cr).intervalIntegrable ..)
      ((cont ht ct).intervalIntegrable ..),add_div]
  have c : HasEnergyCutoffs (ρ+τ) := by
    intro t hp
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨cr t hp,ct t hp⟩
  refine ⟨φ,hφ,A,B,?_,⟨hA.1,?_⟩,⟨hB.1,?_⟩,add_nonneg hA.1 hB.1,?_⟩
  · apply le_of_tendsto both
    filter_upwards [sa.eventually_ge_atTop 1,sl.eventually_gt_atTop 0] with n n1 n2
    exact (mean_range cap n1 n2).2
  · intro t hp
    rw [density_read _ hp]
    exact dilation hr cr br sa sl r hp
  · intro t hp
    rw [density_read _ hp]
    exact dilation ht ct bt sa sl s hp
  · intro t hp
    rw [density_read _ hp]
    exact dilation (by simp [Measure.add_apply,hr,ht]) c cap sa sl both hp

end
end Foundations.Substitutions.WilsonTick.LogTrace
#print axioms Foundations.Substitutions.WilsonTick.LogTrace.paired
