import Foundations.Substitutions.WilsonTick.RavelSpectralRetention

/-! # One positive spectral law for both orientations of the Wilson trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
open scoped ENNReal NNReal
noncomputable section

/-- Keep the entire zero-energy contribution, even before a volume limit.
The relative error is independent of energy, coupling and normalization. -/
theorem unwrap_mode {T t E : ℝ} (ht : 0 ≤ t) (fit : 2*t ≤ T) (hp : 0 < T) (he : 0 ≤ E) :
    let forward := (1 + Real.exp (-T*E)) * Real.exp (-t*E)
    let periodic := Real.exp (-t*E) + Real.exp (-(T-t)*E)
    forward ≤ periodic ∧ periodic ≤ (1+2*t/T) * forward := by
  intro forward periodic
  let q := 2*t/T
  have hq : 0 ≤ q := by unfold q; positivity
  have h1 : q ≤ 1 := (div_le_one hp).mpr fit
  have h := convexOn_exp.2 (Set.mem_univ (T*E)) (Set.mem_univ (0:ℝ)) hq
    (sub_nonneg.mpr h1) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    Real.exp_zero,mul_one,show q*(T*E) = 2*t*E by unfold q; field_simp] at h
  have e := mul_le_mul_of_nonneg_left h (Real.exp_pos (-T*E + -t*E)).le
  rw [← Real.exp_add,show -T*E + -t*E + 2*t*E = -(T-t)*E by ring,
    mul_add,← mul_assoc,mul_right_comm,← Real.exp_add,
    show -T*E + -t*E + T*E = -t*E by ring,Real.exp_add] at e
  have b : Real.exp (-T*E) * Real.exp (-t*E) ≤ Real.exp (-(T-t)*E) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith
  change (1+Real.exp (-T*E))*Real.exp (-t*E) ≤ _ ∧ _ ≤ (1+q)*forward
  unfold forward periodic
  constructor
  · linarith
  · linarith [mul_nonneg hq (mul_nonneg (Real.exp_pos (-T*E)).le (Real.exp_pos (-t*E)).le)]

def cooled (μ : FiniteMeasure TraceEnergyCoordinate) (t : ℝ) : ℝ :=
  ((traceTilt μ (le_max_left 0 t)).mass : ℝ)

theorem cooled_nonneg (μ : FiniteMeasure TraceEnergyCoordinate) (t : ℝ) :
    0 ≤ cooled μ t := NNReal.coe_nonneg _

theorem cooled_eq (μ : FiniteMeasure TraceEnergyCoordinate) {t : ℝ} (ht : 0 ≤ t) :
    cooled μ t = ((traceTilt μ ht).mass : ℝ) := by
  unfold cooled
  simp only [max_eq_right ht]

def Unwrapped (C : ℕ → ℝ) (L : ℕ) (a : ℝ) (μ : FiniteMeasure TraceEnergyCoordinate) : Prop :=
  ∀ n : ℕ, 3 ≤ n → 2*n ≤ L →
    cooled μ (n*a) ≤ C n ∧ C n ≤ (1+2*(n*a)/(L*a))*cooled μ (n*a)

theorem unwrap_spectrum {C : ℕ → ℝ} {L d : ℕ} {a : ℝ} (ha : 0 < a) (hL : 0 < L)
    (E b : Fin d → ℝ) (he : ∀ i, 0 ≤ E i) (hb : ∀ i, 0 ≤ b i)
    (eq : ∀ n : ℕ, 3 ≤ n → n+3 ≤ L → C n = ∑ i, b i * periodMode L a (E i) n) :
    ∃ μ : FiniteMeasure TraceEnergyCoordinate, Unwrapped C L a μ := by
  let T := (L:ℝ)*a
  let w := fun i => b i * (1+Real.exp (-T*E i))
  have hw (i) : 0 ≤ w i := mul_nonneg (hb i) (by positivity)
  refine ⟨atomLaw E w he,fun n hn fit => ?_⟩
  have ht : 0 ≤ (n:ℝ)*a := by positivity
  have hf : 2*((n:ℝ)*a) ≤ T := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fit) ha.le
  have u (i) := unwrap_mode ht hf (by unfold T; positivity) (he i)
  rw [cooled_eq _ ht,atomLaw_mass E w he hw,eq n hn (by omega),Finset.mul_sum]
  simp only [periodMode,Nat.cast_sub (by omega : n ≤ L),sub_mul]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    unfold w
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (u i).1 (hb i)
  · refine Finset.sum_le_sum fun i _ => ?_
    unfold w
    rw [mul_assoc (b i),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (u i).2 (hb i)

variable {g : GaugeGroup}

theorem ravel_unwrap {slope : ℝ} (hs : 0 ≤ slope) (Z : ℕ → ℝ) (N p : ℕ) (hn : 1 ≤ N) :
    ∃ μ : FiniteMeasure TraceEnergyCoordinate,
      Unwrapped (fun n => Z N^2 * ravelTwoPoint g slope N p n)
        (ravelLattice g slope N p).val ((N:ℝ)+2)⁻¹ μ := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨d,E,b,he,hb,h⟩ := periodic_trace_spectrum W.haar
    (ravel_lattice_even slope N p) (by nlinarith) (ravel_beta_nonneg hs N p)
    (by positivity : 0 < ((N:ℝ)+2)⁻¹) (Z N)
  exact unwrap_spectrum (by positivity) (ravelLattice g slope N p).pos E b he hb h

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravel_unwrap
