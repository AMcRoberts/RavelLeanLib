import Foundations.Substitutions.WilsonTick.RavelCloverNativeProbe

/-! # Wilson moments as the exact reflected products of arbitrary clover words -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n k : ℕ}

abbrev Sites (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  Fin n → Site (ravelLattice g slope N p)

def Fits (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  ∀ i, 1 ≤ siteTime (x i) ∧ siteTime (x i)+2 ≤ (p+1)*(N+2)

def word (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n)
    (X : halfField g slope N p) :=
  ∏ i, scale g slope N p * placed (law g slope N p) (x i) X

theorem word_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :
    Continuous (word g slope N p x) :=
  continuous_finsetProd _ fun i _ => (placed_cont _ (x i)).const_mul _

def moment (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  (family g slope).finiteMoment N p (fun _ => Sum.inr 1) x

def join {l : ℕ+} (x : Fin n → Site l) (y : Fin k → Site l) : Fin (n+k) → Site l :=
  Fin.append x (fun j => reflSite (y j))

theorem insertion_exact (hz : 0 < traceNormalization g slope N)
    (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) :
    (family g slope).insertion N p (.inr 1) x U =
      ((scale g slope N p * (cloverEnergy x U - sliceMean (law g slope N p)) : ℝ) : ℂ) := by
  change (factor g slope N p : ℂ) * (1 * ((traceNormalization g slope N *
    (cloverEnergy x U - sliceMean (law g slope N p)) : ℝ) : ℂ)) = _
  rw [one_mul,← Complex.ofReal_mul,← mul_assoc,factor,div_mul_cancel₀ _ hz.ne']

theorem joined_moment (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p k}
    (hx : Fits g slope N p x) (hy : Fits g slope N p y) :
    moment g slope N p (join x y) =
      (pairing g slope N p (word g slope N p x) (word g slope N p y) : ℂ) := by
  unfold moment WilsonFamily.finiteMoment pairing reflForm
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  rw [Fin.prod_univ_add]
  simp only [join,Fin.append_left,Fin.append_right,word,placed,Complex.ofReal_mul,
    Complex.ofReal_prod]
  have hl := ravel_lattice_even (g := g) slope N p
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    refine (insertion_exact (p := p) hz (x i) U).trans ?_
    rw [Complex.ofReal_mul]
    exact congrArg (fun z : ℝ => (scale g slope N p : ℂ) *
      ((z - sliceMean (law g slope N p) : ℝ) : ℂ))
      (clover_pos hl (hx i).1 (hx i).2 U).symm
  · apply Finset.prod_congr rfl
    intro i _
    refine (insertion_exact (p := p) hz (reflSite (y i)) U).trans ?_
    rw [Complex.ofReal_mul]
    exact congrArg (fun z : ℝ => (scale g slope N p : ℂ) *
      ((z - sliceMean (law g slope N p) : ℝ) : ℂ))
      (clover_mir hl (hy i).1 (hy i).2 U).symm

variable {ι : Type} [Fintype ι]

def mixed (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (u : ι → ℕ) (v : ι → ℝ)
    (y : Sites g slope N p n) :=
  ∑ i, v i * (moment g slope N p
    (join (fun _ : Fin 1 => tsite (ravelLattice g slope N p) (u i)) y)).re

theorem mixed_eq (hz : 0 < traceNormalization g slope N) (u : ι → ℕ) (v : ι → ℝ)
    (lo : ∀ i, 1 ≤ u i) (hi : ∀ i, u i + 2 ≤ (p+1)*(N+2))
    {y : Sites g slope N p n} (hy : Fits g slope N p y) :
    mixed g slope N p u v y =
      pairing g slope N p (probe g slope N p u v) (word g slope N p y) := by
  let X := fun i (_ : Fin 1) => tsite (ravelLattice g slope N p) (u i)
  let A := fun i => word g slope N p (X i)
  let B := word g slope N p y
  let μ := law g slope N p
  have hμ : IsFiniteMeasure μ := by
    let W := ravelWilsonFamily g slope
    have : IsProbabilityMeasure W.haar := W.probability
    change IsFiniteMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
    infer_instance
  have fit (i) : Fits g slope N p (X i) := by
    intro j
    have h : siteTime (X i j) = u i :=
      siteTime_tsite (by have := ravel_lattice_even (g := g) slope N p
                         change u i < (ravelLattice g slope N p).val
                         rw [this]; have := hi i; omega)
    rw [h]
    exact ⟨lo i,hi i⟩
  have f : probe g slope N p u v = fun Z => ∑ i, v i * A i Z := by
    funext Z
    simp only [probe,A,word,X,Fin.prod_univ_one,placed,cloverObs,mul_assoc]
  rw [f]
  refine Eq.trans (b := ∑ i, v i * reflForm μ (A i) B) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (v i * ·) ((congrArg Complex.re (joined_moment hz (fit i) hy)).trans
      (Complex.ofReal_re _))
  · change _ = reflForm μ (fun Z => ∑ i, v i * A i Z) B
    unfold reflForm
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ =>
      (reflForm_integrable μ (word_cont g slope N p (X i)) (word_cont g slope N p y)).const_mul (v i))]
    simp_rw [integral_const_mul]
    rfl

end
end Foundations.Substitutions.WilsonTick.CloverNative
