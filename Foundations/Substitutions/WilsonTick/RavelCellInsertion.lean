import Foundations.Substitutions.WilsonTick.RavelCellVariance

/-! # Local cell insertions under the original Wilson measure -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

def cellEnergy (x : Site l) (U : Configuration g l) : ℝ :=
  ∑ d : Directions, (∑ b : Corner, plaqEnergy (x + cellOffset d b) d U) / 16

theorem cellEnergy_continuous (x : Site l) : Continuous (cellEnergy (g := g) x) :=
  continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun b _ =>
    plaqEnergy_continuous (x + cellOffset d b) d).div_const _

theorem cellSource_local (f : Site l → ℝ) (U : Configuration g l) :
    cellSource f U = ∑ x, f x * cellEnergy x U := by
  unfold cellSource cellEnergy cellCoeff
  simp only [Finset.mul_sum,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight (cellOffset (l := l) d b)) _ _ fun x => ?_
  simp

def centeredCell (μ : Measure (Configuration g l)) (x : Site l) (U : Configuration g l) : ℝ :=
  cellEnergy x U - ∫ V, cellEnergy x V ∂μ

theorem centeredCell_continuous (μ : Measure (Configuration g l)) (x : Site l) :
    Continuous (centeredCell μ x) := (cellEnergy_continuous x).sub continuous_const

theorem cellVariance_local (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (f : Site l → ℝ) :
    cellVariance μ f = ∫ U, (∑ x, f x * centeredCell μ x U)^2 ∂μ := by
  have hi (x : Site l) : Integrable (cellEnergy x) μ :=
    (cellEnergy_continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold cellVariance
  simp_rw [cellSource_local,integral_finsetSum _ fun x _ => (hi x).const_mul (f x),
    integral_const_mul,centeredCell,mul_sub,Finset.sum_sub_distrib]

private def offsetInt (d : Directions) (b : Corner) : Axis → ℤ :=
  fun i => if i = d.val.1 ∨ i = d.val.2 then 0 else if b i then 1 else 0

private def cellStencil : Finset (Axis → ℤ) :=
  Finset.univ.biUnion fun d : Directions => Finset.univ.biUnion fun b : Corner =>
    (plaqStencil d).image (fun z => z + offsetInt d b)

private theorem cellEnergy_local (x : Site l) (U V : Configuration g l)
    (h : ∀ e : Site l × Axis,
      e.1 ∈ cellStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      e.1 + Pi.single e.2 1 ∈ cellStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      U e = V e) : cellEnergy x U = cellEnergy x V := by
  refine Finset.sum_congr rfl fun d _ => congrArg (· / 16) (Finset.sum_congr rfl fun b _ => ?_)
  have sub : (plaqStencil d).image
      (fun z => (fun k => (z k : ZMod l.val)) + (x + cellOffset d b)) ⊆
      cellStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨z + offsetInt d b, Finset.mem_biUnion.mpr
      ⟨d,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨b,Finset.mem_univ _,Finset.mem_image_of_mem _ hz⟩⟩,?_⟩
    funext i
    simp only [Pi.add_apply,Int.cast_add,offsetInt,cellOffset]
    split_ifs <;> push_cast <;> abel
  have e := plaqTrace_local d (x + cellOffset d b) U V fun a h₁ h₂ => h a (sub h₁) (sub h₂)
  change 1 - (plaqTrace d _ U).re / _ = 1 - (plaqTrace d _ V).re / _
  rw [e]

theorem cellEnergy_invariant (x : Site l) (U : Configuration g l) (t : Site l → g.image) :
    cellEnergy x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = cellEnergy x U := by
  refine Finset.sum_congr rfl fun d _ => congrArg (· / 16) (Finset.sum_congr rfl fun b _ => ?_)
  change 1 - (plaqTrace d _ _).re / _ = 1 - (plaqTrace d _ U).re / _
  rw [plaqTrace_invariant]

def cellFamily (C : WilsonFamily g) (Z : ℕ → ℝ) : WilsonFamily g :=
  { C with
    Token := C.Token ⊕ ℂ
    insertion := fun N p v x U => match v with
      | .inl a => C.insertion N p a x U
      | .inr c => c * Complex.ofReal (Z N * centeredCell
          (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) x U) }

theorem cellFamily_regular {C : WilsonFamily g} (h : WilsonRegularity C) (Z : ℕ → ℝ) :
    WilsonRegularity (cellFamily C Z) where
  running := h.running
  continuous N p v x := by
    cases v with
    | inl a => exact h.continuous N p a x
    | inr c => exact (Complex.continuous_ofReal.comp
        ((centeredCell_continuous _ x).const_mul (Z N))).const_mul c
  invariant N p v x t U := by
    cases v with
    | inl a => exact h.invariant N p a x t U
    | inr c =>
      change Site (C.period p * C.denominator N) at x
      change Configuration g (C.period p * C.denominator N) at U
      change Site (C.period p * C.denominator N) → g.image at t
      simp only [cellFamily,centeredCell]
      exact congrArg (fun a : ℝ => c * Complex.ofReal (Z N * (a -
        ∫ V, cellEnergy x V ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar)))
        (cellEnergy_invariant x U t)
  localSupport v := by
    cases v with
    | inl a => exact h.localSupport a
    | inr c =>
      refine ⟨cellStencil, fun N p x U V he => ?_⟩
      change Site (C.period p * C.denominator N) at x
      change Configuration g (C.period p * C.denominator N) at U V
      simp only [cellFamily,centeredCell]
      rw [cellEnergy_local x U V he]


def cellPair (μ : Measure (Configuration g l)) (x y : Site l) :=
  ∫ U, centeredCell μ x U * centeredCell μ y U ∂μ

def cellBilinear (μ : Measure (Configuration g l)) (f r : Site l → ℝ) :=
  ∑ x, ∑ y, f x * r y * cellPair μ x y

theorem cellBilinear_self (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (f : Site l → ℝ) : cellBilinear μ f f = cellVariance μ f := by
  let A (x : Site l) (U : Configuration g l) := f x * centeredCell μ x U
  have hc (x) : Continuous (A x) := (centeredCell_continuous μ x).const_mul _
  have hi (x y) : Integrable (fun U => A x U * A y U) μ :=
    ((hc x).mul (hc y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [cellVariance_local]
  change _ = ∫ U, (∑ x, A x U)^2 ∂μ
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  simp_rw [integral_finsetSum _ fun y _ => hi _ y]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [cellPair,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  unfold A
  ring

theorem cellBilinear_polarize (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (f r : Site l → ℝ) :
    4 * cellBilinear μ f r = cellVariance μ (f+r) - cellVariance μ (f-r) := by
  have e : cellBilinear μ f r = cellBilinear μ r f := by
    unfold cellBilinear
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm (f y)]
    unfold cellPair
    simp_rw [mul_comm (centeredCell μ y _)]
  rw [← cellBilinear_self,← cellBilinear_self]
  calc
    _ = 2 * cellBilinear μ f r + 2 * cellBilinear μ r f := by rw [e]; ring
    _ = _ := by
      unfold cellBilinear
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Pi.add_apply,Pi.sub_apply]
      ring

theorem cellMoment_pair (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (x y : Site (C.period p * C.denominator N)) :
    (cellFamily C Z).finiteMoment N p (fun _ : Fin 2 => Sum.inr 1) ![x,y] =
    Complex.ofReal (Z N ^ 2 * cellPair
      (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) x y) := by
  let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  change (∫ U, ∏ i : Fin 2, (1 : ℂ) * Complex.ofReal
    (Z N * centeredCell μ (![x,y] i) U) ∂μ) = _
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,
    ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  congr 1
  rw [cellPair,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  unfold μ
  ring


/-- A separated product test sees the polarization of the two full
variances. No count of pairs or contact correction enters the formula. -/
theorem cellSmear_product (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest 2) (f r : Site (C.period p * C.denominator N) → ℝ)
    (ht : ∀ x y : Site (C.period p * C.denominator N),
      t (WithLp.toLp 2 fun i => C.place N p (![x,y] i)) = Complex.ofReal (f x * r y)) :
    let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
    (cellFamily C Z).smear N p (fun _ : Fin 2 => Sum.inr 1) t =
      Complex.ofReal (C.mesh N ^ 8 * Z N ^ 2 * cellBilinear μ f r) := by
  let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  let L := C.period p * C.denominator N
  let G (a : Fin 2 → Site L) :=
    t (WithLp.toLp 2 fun i => C.place N p (a i)) *
      (cellFamily C Z).finiteMoment N p (fun _ : Fin 2 => Sum.inr 1) a
  let e : Site L × Site L ≃ (Fin 2 → Site L) :=
    ⟨fun q => ![q.1,q.2], fun a => (a 0,a 1),fun _ => rfl,fun a => by funext i; fin_cases i <;> simp⟩
  change (C.mesh N : ℂ) ^ 8 * (∑ a, G a) =
    Complex.ofReal (C.mesh N ^ 8 * Z N ^ 2 * cellBilinear μ f r)
  rw [← e.sum_comp G,Fintype.sum_prod_type, mul_assoc,Complex.ofReal_mul,Complex.ofReal_pow]
  congr 1
  unfold cellBilinear
  simp only [Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have a := congrArg₂ (· * ·) (ht x y) (cellMoment_pair C Z N p x y)
  refine a.trans ?_
  rw [← Complex.ofReal_mul]
  unfold μ
  congr 1
  ring

theorem cellBilinear_bound (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    {b K : ℝ} (hb : 0 ≤ b) (bound : ∀ f : Site l → ℝ, b * cellVariance μ f ≤ K * ∑ x, f x ^ 2)
    (f r : Site l → ℝ) :
    2 * b * |cellBilinear μ f r| ≤ K * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
  have p := cellBilinear_polarize μ f r
  have pos (u : Site l → ℝ) : 0 ≤ cellVariance μ u := integral_nonneg fun _ => sq_nonneg _
  have a := abs_sub_le_iff.mpr (show cellVariance μ (f+r) - cellVariance μ (f-r) ≤
      cellVariance μ (f+r) + cellVariance μ (f-r) ∧
      cellVariance μ (f-r) - cellVariance μ (f+r) ≤ cellVariance μ (f+r) + cellVariance μ (f-r)
      by constructor <;> linarith [pos (f+r),pos (f-r)])
  rw [← p,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at a
  have e : (∑ x, (f+r) x ^ 2) + ∑ x, (f-r) x ^ 2 =
      2 * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  have h := add_le_add (bound (f+r)) (bound (f-r))
  rw [← mul_add,← mul_add,e] at h
  linarith [mul_le_mul_of_nonneg_left a hb]


/-- Separation removes all diagonal products before either variance is bounded. -/
theorem separated_cell_bound (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest 2) (f r : Site (C.period p * C.denominator N) → ℝ)
    (ht : ∀ x y : Site (C.period p * C.denominator N),
      t (WithLp.toLp 2 fun i => C.place N p (![x,y] i)) = Complex.ofReal (f x * r y))
    {b K : ℝ} (hb : 0 ≤ b)
    (bound : ∀ u : Site (C.period p * C.denominator N) → ℝ,
      b * cellVariance (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) u ≤
        K * ∑ x, u x ^ 2) :
    4 * b * ‖(cellFamily C Z).smear N p (fun _ : Fin 2 => Sum.inr 1) t‖ ≤
      C.mesh N ^ 8 * Z N ^ 2 * K * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
  let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  have : IsProbabilityMeasure C.haar := C.probability
  have dis (x) : f x * r x = 0 := by
    by_contra hx
    have ne := (ht x x).trans_ne (Complex.ofReal_ne_zero.mpr hx)
    have inj := t.tsupport_subset (subset_tsupport _ ne)
    exact absurd (inj (a₁ := (0 : Fin 2)) (a₂ := 1) (by simp)) (by decide)
  have plus : (∑ x, (f+r) x ^ 2) = (∑ x, f x ^ 2) + ∑ x, r x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Pi.add_apply,add_sq, mul_assoc,dis,mul_zero,add_zero]
  have minus : (∑ x, (f-r) x ^ 2) = (∑ x, f x ^ 2) + ∑ x, r x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Pi.sub_apply,sub_sq, mul_assoc,dis,mul_zero,sub_zero]
  have bp := bound (f+r)
  have bm := bound (f-r)
  rw [plus] at bp
  rw [minus] at bm
  have pos (u) : 0 ≤ b * cellVariance μ u :=
    mul_nonneg hb (integral_nonneg fun _ => sq_nonneg _)
  have e : 4 * b * |cellBilinear μ f r| ≤ K * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
    rw [mul_comm 4, mul_assoc, ← abs_of_pos (by norm_num : (0:ℝ) < 4), ← abs_mul,
      cellBilinear_polarize, ← abs_of_nonneg hb, ← abs_mul,mul_sub]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (pos (f-r))).trans bp,
      (sub_le_self _ (pos (f+r))).trans bm⟩
  rw [cellSmear_product C Z N p t f r ht, Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ C.mesh N ^ 8 * Z N ^ 2)]
  change 4 * b * (_ * |cellBilinear μ f r|) ≤ _
  rw [mul_left_comm, mul_assoc (C.mesh N ^ 8 * Z N ^ 2)]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem exists_regular_cell_bound (g : GaugeGroup) (hg : g.IsSimple)
    {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) :
    ∃ schedule : ℕ → ℕ → ℝ, let C := responseFamily g slope Z schedule
    WilsonRegularity (cellFamily C Z) ∧ ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      ∀ (t : WilsonFamily.SeparatedTest 2) (f r : Site (C.period p * C.denominator N) → ℝ),
      (∀ x y, t (WithLp.toLp 2 fun i => C.place N p (![x,y] i)) = Complex.ofReal (f x * r y)) →
      4 * (slope * Real.log ((N : ℝ)+2)) *
        ‖(cellFamily C Z).smear N p (fun _ : Fin 2 => Sum.inr 1) t‖ ≤
          C.mesh N ^ 8 * Z N ^ 2 * K * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
  obtain ⟨schedule,reg,_,K,hK,h⟩ := regular_cell_variance g hg hs Z
  refine ⟨schedule,cellFamily_regular reg Z,K,hK,?_⟩
  filter_upwards [h] with N hN p t f r ht
  exact separated_cell_bound _ Z N p t f r ht
    (mul_nonneg hs.le (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))) (hN p)

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.cellFamily_regular
#print axioms Foundations.Substitutions.WilsonTick.cellBilinear_polarize

#print axioms Foundations.Substitutions.WilsonTick.cellSmear_product
#print axioms Foundations.Substitutions.WilsonTick.cellBilinear_bound

#print axioms Foundations.Substitutions.WilsonTick.exists_regular_cell_bound
