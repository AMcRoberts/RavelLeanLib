import Foundations.Substitutions.WilsonTick.RavelTraceComponents

/-! # Trace coefficient and exact errors on the Wilson component space -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section

/-- The scalar Green kernel along an axis through the time-separated point. -/
def axisGreen (r : ℝ) (i : Axis) (s : ℝ) :=
  1 / (4 * Real.pi^2 * (r^2 + 2*r*(if i = timeAxis then 1 else 0)*s + s^2))

private theorem green_second {r : ℝ} (hr : 0 < r) (a : ℝ) :
    deriv (deriv (fun s : ℝ => 1 / (4 * Real.pi^2 * (r^2 + 2*r*a*s + s^2)))) 0 =
      (4*a^2-1)/(2 * Real.pi^2 * r^4) := by
  let D (s : ℝ) := 4 * Real.pi^2 * (r^2 + 2*r*a*s + s^2)
  let P (s : ℝ) := 4 * Real.pi^2 * (2*r*a + 2*s)
  have hd (s : ℝ) : HasDerivAt D (P s) s := by
    unfold D P
    convert ((((hasDerivAt_id' s).const_mul (2*r*a)).const_add (r^2)).add
      ((hasDerivAt_id' s).pow 2)).const_mul (4*Real.pi^2) using 1 <;> first | rfl | simp
  have hp (s : ℝ) : HasDerivAt P (4 * Real.pi^2 * 2) s := by
    unfold P
    convert (((hasDerivAt_id' s).const_mul 2).const_add (2*r*a)).const_mul
      (4*Real.pi^2) using 1 <;> first | rfl | simp
  have h0 : D 0 ≠ 0 := by simp only [D,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero]; positivity
  have eq : deriv (fun s => 1 / D s) =ᶠ[𝓝 0] fun s => -P s / (D s)^2 := by
    filter_upwards [(hd 0).continuousAt.eventually_ne h0] with s hs
    simp only [one_div]
    exact (hd s).inv hs |>.deriv
  change deriv (deriv (fun s => 1 / D s)) 0 = _
  rw [eq.deriv_eq]
  have e := ((hp 0).neg.div ((hd 0).pow 2) (pow_ne_zero 2 h0)).deriv
  refine e.trans ?_
  simp only [Pi.pow_apply,Pi.neg_apply,P,D,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  field_simp
  ring

/-- The axial field-strength covariance is minus the two diagonal
second derivatives for the oriented face. -/
def greenFace (r : ℝ) (d : Directions) :=
  -(deriv (deriv (axisGreen r d.val.1)) 0 + deriv (deriv (axisGreen r d.val.2)) 0)

theorem greenFace_eq {r : ℝ} (hr : 0 < r) (d : Directions) :
    greenFace r d = (if d.val.2 = timeAxis then -1 else 1) / (Real.pi^2 * r^4) := by
  unfold greenFace axisGreen
  rw [green_second hr,green_second hr,if_neg (directions_fst_ne d)]
  split_ifs <;> ring

variable (g : GaugeGroup)

/-- In the component convention each of the two corners has a factor 1/4. -/
def greenComponent (r : ℝ) (a b : CellIndex g) :=
  if a.1 = b.1 then greenFace r a.1 * lieProjector g a.2.2 b.2.2 / 16 else 0

theorem greenComponent_sq {r : ℝ} (hr : 0 < r) :
    (∑ a, ∑ b, greenComponent g r a b ^ 2) =
      6 * (Module.finrank ℝ g.lieAlgebra : ℝ) / (Real.pi^4 * r^8) := by
  have row (d : Directions) (i : EntryIndex g) (c : Corner) :
      (∑ b, greenComponent g r (d,c,i) b ^ 2) =
        (∑ j, lieProjector g i j ^ 2) / (16 * (Real.pi^4 * r^8)) := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
    · simp only [Fintype.sum_prod_type (α₁ := Corner),greenComponent,if_true,greenFace_eq hr,
        Finset.sum_const,Finset.card_univ,show Fintype.card Corner = 16 by decide,nsmul_eq_mul]
      rw [Finset.mul_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> push_cast <;> ring
    · intro e _ h
      simp [greenComponent,Ne.symm h]
  have face (d : Directions) :
      (∑ a : Corner × EntryIndex g, ∑ b, greenComponent g r (d,a) b ^ 2) =
        (Module.finrank ℝ g.lieAlgebra : ℝ) / (Real.pi^4 * r^8) := by
    rw [Fintype.sum_prod_type]
    simp_rw [row,← Finset.sum_div,lieProjector_sq]
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card Corner = 16 by decide,nsmul_eq_mul]
    push_cast
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [face]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,nsmul_eq_mul]
  push_cast
  ring


variable {g : GaugeGroup} {l : ℕ+}

/-- Error in the scaled second moments relative to the unit-radius
Green tensor. The normalization includes the logarithm and the field scale. -/
def componentDeviation (μ : Measure (Configuration g l)) (x y : Site l)
    (scale : ℝ) (a b : CellIndex g) :=
  scale * cellSecond μ x y a b - greenComponent g 1 a b

def traceQuadraticError (μ : Measure (Configuration g l)) (x y : Site l) (scale : ℝ) :=
  ∑ a, ∑ b, (greenComponent g 1 a b * componentDeviation μ x y scale a b +
    (componentDeviation μ x y scale a b)^2 / 2)

def traceFourthError (μ : Measure (Configuration g l)) (x y : Site l) (scale : ℝ) :=
  scale^2 / 4 * ∑ a, ∑ b, cellFourthRemainder μ x y a b

theorem cellPair_coefficient (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (x y : Site l) (scale : ℝ) :
    scale^2 * cellPair μ x y =
      3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 +
        traceQuadraticError μ x y scale + traceFourthError μ x y scale := by
  have e (a b : CellIndex g) :
      greenComponent g 1 a b * componentDeviation μ x y scale a b +
        (componentDeviation μ x y scale a b)^2 / 2 =
      scale^2 / 2 * (cellSecond μ x y a b)^2 - 1/2 * (greenComponent g 1 a b)^2 := by
    unfold componentDeviation
    ring
  have green := greenComponent_sq g (r := 1) zero_lt_one
  rw [one_pow,mul_one] at green
  unfold traceQuadraticError traceFourthError
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,green]
  linear_combination scale^2 / 4 * cellPair_components μ x y

/-- Identity for the original Wilson integral. All corrections use moments
of the same law at the same pair of sites. -/
theorem cellMoment_coefficient (C : WilsonFamily g) (Z : ℕ → ℝ)
    (N p n : ℕ) (r : ℝ) :
    let L := C.period p * C.denominator N
    let μ := wilsonLaw g L (C.beta N p) C.haar
    let scale := r^4 * Real.log r⁻¹ * Z N
    zoomWeight r * cellMomentProfile C Z N p n =
      3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 +
        traceQuadraticError μ (tsite L n) 0 scale + traceFourthError μ (tsite L n) 0 scale := by
  have : IsProbabilityMeasure C.haar := C.probability
  let L := C.period p * C.denominator N
  let μ := wilsonLaw g L (C.beta N p) C.haar
  have m : cellMomentProfile C Z N p n = Z N ^ 2 * cellPair μ (tsite L n) 0 :=
    congrArg Complex.re (cellMoment_pair C Z N p (tsite L n) 0)
  refine Eq.trans ?_ (cellPair_coefficient μ (tsite L n) 0 (r^4 * Real.log r⁻¹ * Z N))
  rw [m,zoomWeight]
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.greenComponent_sq

#print axioms Foundations.Substitutions.WilsonTick.cellMoment_coefficient
