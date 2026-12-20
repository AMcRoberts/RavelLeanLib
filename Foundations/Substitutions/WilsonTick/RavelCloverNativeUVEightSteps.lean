import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSourceLimit

/-! # An exact eight-step comparison for the Wilson two-point trace -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

variable {d : ℝ}

theorem single_step (hd : 0 ≤ d) (E : ℝ) :
    cooled d E * (d*(1+|E|)) ≤ 1 - cooled d E ∧
    1 - cooled d E ≤ d*(1+|E|) := by
  have lo := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*(1+|E|)))
    (cooled_bounds hd E).1.le
  have e : cooled d E * Real.exp (d*(1+|E|)) = 1 := by
    rw [cooled,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  rw [e] at lo
  exact ⟨by linarith only [lo],by unfold cooled; linarith only [Real.add_one_le_exp (-d*(1+|E|))]⟩

theorem block_sandwich (hd : 0 ≤ d) (t E : ℝ) :
    d^8 * cooled (t+8*d) E ≤ block d 8 t E ∧ block d 8 t E ≤ d^8 * cooled t E := by
  obtain ⟨lo,hi⟩ := single_step hd E
  have cp : 0 < cooled t E := Real.exp_pos _
  have dp := (cooled_bounds hd E).1
  have q : 0 ≤ 1-cooled d E := sub_nonneg.mpr (cooled_bounds hd E).2
  have e : cooled (t+8*d) E = cooled t E * (cooled d E)^8 := by
    unfold cooled
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  rw [e,block,inverseMass,← div_eq_mul_inv,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 8) cp.le)
    exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q hi 8) cp.le)
  exact le_of_eq (by ring)

theorem shifted_laplace (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (ht : 0 < t) (d : ℝ) :
    Integrable (fun E => d^8 * cooled t E) ρ ∧
    (∫ E, d^8 * cooled t E ∂ρ) = d^8 * (Real.exp (-t)*energyRead ρ t) := by
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  have e : (fun E => d^8 * cooled t E) =ᵐ[ρ]
      fun E => d^8 * (Real.exp (-t)*Real.exp (-t*E)) := by
    filter_upwards [pos] with E ep
    rw [cooled,abs_of_nonneg ep,← Real.exp_add]
    ring_nf
  refine ⟨(((energyRead_integrable cut ht).const_mul _).const_mul _).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_const_mul,integral_const_mul,energyRead]

theorem eight_steps (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (ht : 0 < t) (hd : 0 ≤ d) :
    d^8 * (Real.exp (-(t+8*d))*G (t+8*d)) ≤ difference (sourceRead ρ) d 8 t ∧
    difference (sourceRead ρ) d 8 t ≤ d^8 * (Real.exp (-t)*G t) := by
  have h := critical_energy hg hs L R
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  have tp : 0 < t+8*d := by positivity
  obtain ⟨a,ea⟩ := shifted_laplace cut hn tp d
  obtain ⟨b,eb⟩ := shifted_laplace cut hn ht d
  have c := block_integrable h ht.le hd 8
  rw [read _ tp,read _ ht,← ea,← eb,source_differences h hd 8 ht.le]
  exact ⟨integral_mono a c (fun E => (block_sandwich hd t E).1),
    integral_mono c b (fun E => (block_sandwich hd t E).2)⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.eight_steps
