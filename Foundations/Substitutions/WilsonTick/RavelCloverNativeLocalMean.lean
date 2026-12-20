import Foundations.Substitutions.WilsonTick.PhaseWilsonLocalize
import Foundations.Substitutions.WilsonTick.RavelCloverNativeOscillation

/-! # Recovering point values from positive localized lattice averages -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open PhaseDifference (LocalTest local_test_exists)
variable {hm : StrictMono m} {H : Points 2 → ℂ} {z : Points 2} {r : ℝ}

def coefficient (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (w : LocalTest z r)
    (x : Pairs g slope N p) :=
  (family g slope).mesh N ^ (4*2) * w.density (whereAt g slope N p x)

def mass (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (w : LocalTest z r) :=
  ∑ x, coefficient g slope N p w x

theorem mass_limit (P : PairLimit g slope m hm o H) (w : LocalTest z r) :
    Tendsto (fun a : ℕ × ℕ => mass g slope (m a.2) (o a.1) w) nested (𝓝 1) := by
  let C := family g slope
  obtain ⟨_,ok,_⟩ := P.2 w.test
  apply CloverSplit.nested_limit (Y := fun _ => 1)
    (X := fun i j => mass g slope (m j) (o i) w) _ tendsto_const_nhds
  filter_upwards [ok] with i h
  let p := o i
  let Q := C.period p
  have support : ∀ x, ((w.density x : ℝ) : ℂ) ≠ 0 → ∀ j d,
      -((Q : ℝ) / 2) < x j d ∧ x j d < (Q : ℝ) / 2 := by
    intro x hx
    exact h (subset_tsupport w.test hx)
  have a := (riemann_tendsto Q (fun x => (w.density x : ℂ))
    (Complex.continuous_ofReal.comp w.smooth.continuous) support).comp (tendsto_add_atTop_nat 1)
  rw [integral_complex_ofReal,w.mass] at a
  have c : Tendsto (fun N => (mass g slope N p w : ℂ)) atTop (𝓝 ((1:ℝ):ℂ)) := by
    simp only [mass,coefficient,← Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_sum]
    simp only [Complex.ofReal_pow] at a
    exact a
  exact (Complex.continuous_re.tendsto _).comp (c.comp hm.tendsto_atTop)

theorem weighted (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (w : LocalTest z r) :
    (family g slope).smear N p (labels 1) w.test =
      ∑ x, (coefficient g slope N p w x : ℂ) * obs g slope N p x := by
  unfold WilsonFamily.smear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [coefficient,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
  rfl

theorem weighted_bound (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (w : LocalTest z r)
    (x : Pairs g slope N p) {ε : ℝ}
    (close : ∀ y : Pairs g slope N p, whereAt g slope N p y ∈ Metric.ball z r →
      dist (obs g slope N p x) (obs g slope N p y) ≤ ε) :
    dist ((mass g slope N p w : ℂ) * obs g slope N p x)
      ((family g slope).smear N p (labels 1) w.test) ≤ mass g slope N p w * ε := by
  rw [dist_eq_norm,weighted,mass,Complex.ofReal_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have nn : 0 ≤ coefficient g slope N p w y :=
    mul_nonneg (by unfold WilsonFamily.mesh; positivity) (w.pos _)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg nn,← dist_eq_norm]
  by_cases h : w.density (whereAt g slope N p y) = 0
  · simp [coefficient,h]
  exact mul_le_mul_of_nonneg_left (close y (w.near (subset_tsupport _ h))) nn

def average (w : LocalTest z r) (H : Points 2 → ℂ) := ∫ x, w.test x * H x

theorem local_average (P : PairLimit g slope m hm o H) (w : LocalTest z r) :
    Tendsto (fun a : ℕ × ℕ =>
      (family g slope).smear (m a.2) (o a.1) (labels 1) w.test /
        (mass g slope (m a.2) (o a.1) w : ℂ)) nested (𝓝 (average w H)) := by
  obtain ⟨_,ok,row,mesh,vol⟩ := P.2 w.test
  have num : Tendsto (fun a : ℕ × ℕ => (family g slope).smear (m a.2) (o a.1) (labels 1) w.test)
      nested (𝓝 (average w H)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    rw [eventually_curry_iff]
    filter_upwards [ok,Metric.tendsto_nhds.mp vol _ (half_pos he)] with i hi h1
    filter_upwards [Metric.tendsto_nhds.mp (mesh _ hi) _ (half_pos he)] with j h2
    exact lt_of_le_of_lt (dist_triangle _ (row (o i)) _) ((add_lt_add h2 h1).trans_eq (add_halves ε))
  have den := (Complex.continuous_ofReal.tendsto _).comp (mass_limit P w)
  rw [Complex.ofReal_one] at den
  simpa only [div_one] using! num.div den one_ne_zero

theorem mass_witness (P : PairLimit g slope m hm o H) (w : LocalTest z r) :
    ∀ᶠ a in nested, ∃ x : Pairs g slope (m a.2) (o a.1),
      whereAt g slope (m a.2) (o a.1) x ∈ Metric.ball z r := by
  filter_upwards [(mass_limit P w).eventually (lt_mem_nhds zero_lt_one)] with a hp
  by_contra! miss
  apply hp.ne'
  apply Finset.sum_eq_zero
  intro x _
  unfold coefficient
  rw [image_eq_zero_of_notMem_tsupport (fun hx => miss x (w.near hx)),mul_zero]


end
end Foundations.Substitutions.WilsonTick.CloverNative
