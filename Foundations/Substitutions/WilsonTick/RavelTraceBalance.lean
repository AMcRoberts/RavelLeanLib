import Foundations.Substitutions.WilsonTick.RavelAllAxisWeight

/-! # A common normalization for all four axes

The relative squared normalization is exactly the reciprocal of the
least simultaneous bound, clipped below at one. It is fixed at each
mesh before selecting any volume schedule.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ}

def boxPair (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) : PairKernel g slope :=
  fun N p x => let C := ravelTraceWilsonFamily g slope Z
               (boxWeight p (pairPlace C N p x) : ℂ) * C.finiteMoment N p traceLabels x

theorem boxPair_norm (Z : ℕ → ℝ) (x : Fin 2 → Site (ravelLattice g slope N p)) :
    ‖boxPair g slope Z N p x‖ =
    boxWeight p (pairPlace (criticalFamily g slope) N p x) *
      |traceDisplacement g slope Z N p (x 1-x 0)| := by
  have f := ravelTraceMoment_at_pair (g := g) slope Z N p (x 0) (x 1)
  have eq : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  have ef : (ravelTraceWilsonFamily g slope Z).finiteMoment N p traceLabels x =
      (traceDisplacement g slope Z N p (x 1-x 0) : ℂ) :=
    (congrArg ((ravelTraceWilsonFamily g slope Z).finiteMoment N p traceLabels) eq.symm).trans f
  change ‖(boxWeight p (pairPlace (criticalFamily g slope) N p x) : ℂ) *
    ((ravelTraceWilsonFamily g slope Z).finiteMoment N p traceLabels x)‖ = _
  rw [ef,norm_mul,Complex.norm_real,Real.norm_of_nonneg (boxWeight_bounds _ _).1,
    Complex.norm_real,Real.norm_eq_abs]

def boxLevels (g : GaugeGroup) (slope : ℝ) (N : ℕ) : Set ℝ :=
  insert 1 {z | ∃ p x, z = ‖boxPair g slope (traceNormalization g slope) N p x‖}

def boxCost (g : GaugeGroup) (slope : ℝ) (N : ℕ) := sSup (boxLevels g slope N)

theorem boxLevels_bounded (g : GaugeGroup) (slope : ℝ) (N : ℕ) :
    BddAbove (boxLevels g slope N) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  let Z := traceNormalization g slope
  refine ⟨max 1 (4 * (Z N ^ 2 * 24^2)),?_⟩
  rintro y (rfl|⟨p,x,rfl⟩)
  · exact le_max_left _ _
  rw [boxPair_norm]
  refine le_trans ?_ (le_max_right _ _)
  apply mul_le_mul (boxWeight_bounds _ _).2 _ (abs_nonneg _) (by norm_num)
  unfold traceDisplacement
  dsimp only
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (uniform_slice_abs _ _ _) (sq_nonneg _)

theorem boxCost_one (g : GaugeGroup) (slope : ℝ) (N : ℕ) : 1 ≤ boxCost g slope N :=
  le_csSup (boxLevels_bounded _ _ _) (.inl rfl)

theorem boxCost_pos (g : GaugeGroup) (slope : ℝ) (N : ℕ) : 0 < boxCost g slope N :=
  one_pos.trans_le (boxCost_one g slope N)

def balancedZ (g : GaugeGroup) (slope : ℝ) (N : ℕ) :=
  traceNormalization g slope N / Real.sqrt (boxCost g slope N)

abbrev balancedFamily (g : GaugeGroup) (slope : ℝ) :=
  ravelTraceWilsonFamily g slope (balancedZ g slope)

theorem balancedZ_sq (g : GaugeGroup) (slope : ℝ) (N : ℕ) :
    balancedZ g slope N ^ 2 = traceNormalization g slope N ^ 2 / boxCost g slope N := by
  rw [balancedZ,div_pow,Real.sq_sqrt (boxCost_pos _ _ _).le]

theorem balancedZ_le (g : GaugeGroup) (slope : ℝ) (N : ℕ) :
    balancedZ g slope N ^ 2 ≤ traceNormalization g slope N ^ 2 := by
  rw [balancedZ_sq]
  exact div_le_self (sq_nonneg _) (boxCost_one _ _ _)

theorem balancedPair_norm (x : Fin 2 → Site (ravelLattice g slope N p)) :
    ‖boxPair g slope (balancedZ g slope) N p x‖ =
      ‖boxPair g slope (traceNormalization g slope) N p x‖ / boxCost g slope N := by
  rw [boxPair_norm,boxPair_norm]
  unfold traceDisplacement
  dsimp only
  rw [balancedZ_sq,div_mul_eq_mul_div,abs_div,abs_of_pos (boxCost_pos _ _ _),mul_div_assoc]

theorem balancedPair_bound (g : GaugeGroup) (slope : ℝ) :
    PairBound (boxPair g slope (balancedZ g slope)) := by
  refine ⟨1,one_pos,Eventually.of_forall fun N p x => ?_⟩
  rw [balancedPair_norm,div_le_one (boxCost_pos _ _ _)]
  exact le_csSup (boxLevels_bounded _ _ _) (.inr ⟨p,x,rfl⟩)

theorem balancedPair_saturation (large : 1 < boxCost g slope N) {b : ℝ} (hb : b < 1) :
    ∃ p x, b < ‖boxPair g slope (balancedZ g slope) N p x‖ := by
  have pos := boxCost_pos g slope N
  obtain ⟨z,mem,hz⟩ := exists_lt_of_lt_csSup (s := boxLevels g slope N)
    ⟨1,.inl rfl⟩ (show max 1 (b*boxCost g slope N) < boxCost g slope N from
      max_lt large (mul_lt_of_lt_one_left pos hb))
  rcases mem with rfl | ⟨p,x,rfl⟩
  · exact False.elim ((not_lt_of_ge (le_max_left _ _)) hz)
  refine ⟨p,x,?_⟩
  rw [balancedPair_norm,lt_div_iff₀ pos]
  exact (le_max_right _ _).trans_lt hz

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.balancedPair_bound
#print axioms Foundations.Substitutions.WilsonTick.balancedPair_saturation
