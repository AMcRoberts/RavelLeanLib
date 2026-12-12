import Foundations.Substitutions.WilsonTick.Force
import Foundations.Substitutions.WilsonTick.ExactStep

/-! The tick on the Wilson lattice of the definition, and the law it keeps. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills
open scoped Matrix.Norms.Frobenius

noncomputable section

set_option linter.unusedSectionVars false

variable {g : GaugeGroup} {l : ℕ+}

/-- Links with momenta. -/
abbrev Phase (g : GaugeGroup) (l : ℕ+) := Configuration g l × Momentum g l

def kick (c : ℝ) (z : Phase g l) : Phase g l := (z.1,z.2 + c • force z.1)

def drift (c : ℝ) (z : Phase g l) : Phase g l := (moveAll (c • z.2) z.1,z.2)

def flip (z : Phase g l) : Phase g l := (z.1,-z.2)

/-- Half a kick, a drift, half a kick, then turn the momenta around. -/
def leap (c d : ℝ) (z : Phase g l) : Phase g l := flip (kick c (drift d (kick c z)))

theorem moveAll_back (X : Momentum g l) (U : Configuration g l) : moveAll (-X) (moveAll X U) = U := by
  funext e
  simp [moveAll,move_neg]

theorem leap_twice (c d : ℝ) (z : Phase g l) : leap c d (leap c d z) = z := by
  obtain ⟨U,E⟩ := z
  simp only [leap,kick,drift,flip]
  have h : -(E + c • force U + c • force (moveAll (d • (E + c • force U)) U)) + c • force (moveAll (d • (E + c • force U)) U) =
      -(E + c • force U) := by abel
  rw [h,smul_neg,moveAll_back]
  refine Prod.ext rfl ?_
  simp only
  abel

instance : MeasurableSpace g.lieAlgebra := borel _

instance : BorelSpace g.lieAlgebra := ⟨rfl⟩

instance : SecondCountableTopology (Mat g) := inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))

instance : SecondCountableTopology g.image := mat_inducing.secondCountableTopology

instance : SecondCountableTopology g.lieAlgebra := Topology.IsInducing.subtypeVal.secondCountableTopology

instance : ContinuousMul g.image where
  continuous_mul := by
    rw [mat_inducing.continuous_iff]
    exact (mat_continuous.comp continuous_fst).mul (mat_continuous.comp continuous_snd)

instance : ContinuousInv g.image where
  continuous_inv := by
    rw [mat_inducing.continuous_iff]
    exact continuous_star.comp mat_continuous

instance : IsTopologicalGroup g.image where

theorem term_continuous {T : Type*} [TopologicalSpace T] (e : Link l) {A B : T → g.image} (hA : Continuous A) (hB : Continuous B)
    (X : Momentum g l) : Continuous fun t => term e (A t) (B t) X := by
  simp only [term_apply]
  exact Complex.continuous_re.comp (((mat_continuous.comp hA).mul (continuous_const.mul (mat_continuous.comp hB))).matrix_trace)

theorem slope_continuous (X : Momentum g l) : Continuous fun U : Configuration g l => slope U X := by
  simp only [slope,LinearMap.neg_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  refine (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)).neg
  simp only [faceSlope,LinearMap.sub_apply,LinearMap.add_apply]
  have a : ∀ e : Link l, Continuous fun U : Configuration g l => U e := continuous_apply
  refine (((term_continuous _ ?_ ?_ X).add (term_continuous _ ?_ ?_ X)).sub (term_continuous _ ?_ ?_ X)).sub (term_continuous _ ?_ ?_ X)
  all_goals fun_prop

theorem force_continuous : Continuous (force (g := g) (l := l)) := by
  refine continuous_pi fun e => ?_
  let b := Module.finBasis ℝ g.lieAlgebra
  have h : ∀ U : Configuration g l, force U e =
      ∑ k, (-slope U (Pi.single e (b k))) • (pair.toDual pair_nondegenerate).symm (b.coord k) := by
    intro U
    rw [force,← b.sum_dual_apply_smul_coord (-(slope U ∘ₗ LinearMap.single ℝ (fun _ : Link l => g.lieAlgebra) e)),map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
  simp only [h]
  exact continuous_finsetSum _ fun k _ => (slope_continuous _).neg.smul continuous_const

theorem energy_continuous : Continuous (wilsonEnergy (g := g) (l := l)) := by
  refine continuous_finsetSum _ fun p _ => ?_
  refine continuous_const.sub (Continuous.div_const (Complex.continuous_re.comp (Continuous.matrix_trace ?_)) _)
  have a : ∀ e : Link l, Continuous fun U : Configuration g l => U e := continuous_apply
  have h : Continuous fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2 := by
    unfold plaquette
    fun_prop
  exact mat_continuous.comp h

/-- Energy of motion. -/
def motion (E : Momentum g l) : ℝ := (1/2) * ∑ e, pair (E e) (E e)

theorem pair_continuous : Continuous fun X : g.lieAlgebra => pair X X := by
  simp only [pair_apply]
  exact Complex.continuous_re.comp (((continuous_star.comp continuous_subtype_val).mul continuous_subtype_val).matrix_trace)

theorem motion_continuous : Continuous (motion (g := g) (l := l)) :=
  continuous_const.mul (continuous_finsetSum _ fun e _ => pair_continuous.comp (continuous_apply e))

/-- The energy of the definition times the coupling, plus the energy of motion. -/
def total (β : ℝ) (z : Phase g l) : ℝ := β * wilsonEnergy z.1 + motion z.2

theorem total_measurable (β : ℝ) : Measurable (total (g := g) (l := l) β) :=
  ((energy_continuous.measurable.comp measurable_fst).const_mul β).add (motion_continuous.measurable.comp measurable_snd)

section Law

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
  (ν : Measure g.lieAlgebra) [SigmaFinite ν] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]

/-- The flat measure on links and momenta. -/
def flat : Measure (Phase g l) :=
  (Measure.pi fun _ : Link l => haar).prod (Measure.pi fun _ : Link l => ν)

instance : SFinite (flat (l := l) haar ν) := by unfold flat; infer_instance

theorem kick_flat (c : ℝ) : MeasurePreserving (kick c) (flat (l := l) haar ν) (flat haar ν) := by
  refine (MeasurePreserving.id _).skew_product (g := fun U E => E + c • force U) ?_ ?_
  · have f : Measurable fun p : Configuration g l × Momentum g l => force p.1 := force_continuous.measurable.comp measurable_fst
    exact measurable_snd.add (f.const_smul c)
  · exact Filter.Eventually.of_forall fun U => (measurePreserving_add_right (Measure.pi fun _ : Link l => ν) (c • force U)).map_eq

theorem moveAll_measurable (c : ℝ) : Measurable fun p : Momentum g l × Configuration g l => moveAll (c • p.1) p.2 := by
  refine measurable_pi_lambda _ fun e => ?_
  have s : Continuous fun X : g.lieAlgebra => move (c • X) := move_continuous.comp (continuous_const_smul c)
  have a : Measurable fun p : Momentum g l × Configuration g l => move (c • p.1 e) :=
    s.measurable.comp ((measurable_pi_apply e).comp measurable_fst)
  have b : Measurable fun p : Momentum g l × Configuration g l => p.2 e := (measurable_pi_apply e).comp measurable_snd
  exact a.mul b

theorem moveAll_map (X : Momentum g l) : Measure.map (moveAll X) (Measure.pi fun _ : Link l => haar) = Measure.pi fun _ : Link l => haar := by
  have h : MeasurePreserving (fun U : Configuration g l => fun e => move (X e) * U e) (Measure.pi fun _ : Link l => haar)
      (Measure.pi fun _ : Link l => haar) :=
    measurePreserving_pi (fun _ => haar) (fun _ => haar) fun e => measurePreserving_mul_left haar (move (X e))
  exact h.map_eq

theorem drift_flat (c : ℝ) : MeasurePreserving (drift c) (flat (l := l) haar ν) (flat haar ν) := by
  let a := Measure.pi fun _ : Link l => ν
  let b := Measure.pi fun _ : Link l => haar
  have h : MeasurePreserving (fun p : Momentum g l × Configuration g l => (id p.1,moveAll (c • p.1) p.2)) (a.prod b) (a.prod b) :=
    (MeasurePreserving.id a).skew_product (g := fun E U => moveAll (c • E) U) (moveAll_measurable c)
      (Filter.Eventually.of_forall fun E => moveAll_map haar (c • E))
  exact (Measure.measurePreserving_swap (μ := a) (ν := b)).comp (h.comp (Measure.measurePreserving_swap (μ := b) (ν := a)))

theorem flip_flat : MeasurePreserving flip (flat (l := l) haar ν) (flat haar ν) := by
  refine (MeasurePreserving.id _).prod ?_
  exact measurePreserving_pi (fun _ : Link l => ν) (fun _ : Link l => ν) fun _ => Measure.measurePreserving_neg ν

theorem leap_flat (c d : ℝ) : MeasurePreserving (leap c d) (flat (l := l) haar ν) (flat haar ν) :=
  (flip_flat haar ν).comp ((kick_flat haar ν c).comp ((drift_flat haar ν d).comp (kick_flat haar ν c)))

/-- The tick: a leap settled against one extra number. -/
def tick (β τ : ℝ) : Phase g l × ℝ → Phase g l × ℝ := exactStep (leap (τ*β/2) τ) (total β)

/-- Every state has exactly one past and one future. -/
theorem tick_twice (β τ : ℝ) (p : Phase g l × ℝ) : tick β τ (tick β τ p) = p := exactStep_twice (leap_twice _ _) p

/-- The tick keeps the law exactly. -/
theorem tick_law (β τ : ℝ) : MeasurePreserving (tick β τ) (extendedLaw (flat (l := l) haar ν) (total β)) (extendedLaw (flat haar ν) (total β)) :=
  exactStep_law (leap_twice _ _) (leap_flat haar ν _ _) (total_measurable β)

/-- The total weight of the momenta. -/
def momentumWeight (l : ℕ+) : ENNReal :=
  ∫⁻ E : Momentum g l, ENNReal.ofReal (Real.exp (-motion E)) ∂(Measure.pi fun _ : Link l => ν)

/-- The weight of the links. -/
def partition (l : ℕ+) (β : ℝ) : ℝ := ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ => haar)

theorem trace_bound (u : g.image) : |((mat u).trace).re| ≤ ((g.n+1 : ℕ) : ℝ) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have h : ∀ a ∈ (Finset.univ : Finset (Fin (g.n+1))), ‖(mat u).diag a‖ ≤ 1 := fun a _ => entry_norm_bound_of_unitary u.1.2 a a
  refine (Finset.sum_le_sum h).trans ?_
  simp

theorem energy_bound (U : Configuration g l) : |wilsonEnergy U| ≤ ∑ _p : Site l × Directions, (2:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have n : (0:ℝ) < ((g.n+1 : ℕ) : ℝ) := by positivity
  have t := trace_bound (plaquette U p.1 p.2.val.1 p.2.val.2)
  have q : |((mat (plaquette U p.1 p.2.val.1 p.2.val.2)).trace).re / ((g.n+1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos n,div_le_one n]
    exact t
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  have : |((mat (plaquette U p.1 p.2.val.1 p.2.val.2)).trace).re / ((g.n+1 : ℕ) : ℝ)| + 1 ≤ 2 := by linarith
  refine le_trans (le_of_eq ?_) this
  rw [add_comm]
  rfl

theorem weight_integrable (β : ℝ) : Integrable (fun V : Configuration g l => Real.exp (-β * wilsonEnergy V)) (Measure.pi fun _ : Link l => haar) := by
  refine Integrable.of_bound ((energy_continuous.measurable.const_mul (-β)).exp.aestronglyMeasurable)
    (Real.exp (|β| * ∑ _p : Site l × Directions, (2:ℝ))) (Filter.Eventually.of_forall fun V => ?_)
  rw [Real.norm_eq_abs,Real.abs_exp]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left (energy_bound V) (abs_nonneg _)

theorem partition_pos (β : ℝ) : 0 < partition haar l β := integral_exp_pos (weight_integrable haar β)

/-- The law of the links alone is the Wilson law of the definition. -/
theorem law_links (β : ℝ) :
    ((extendedLaw (flat (l := l) haar ν) (total β)).map Prod.fst).map Prod.fst =
      (momentumWeight ν l * ENNReal.ofReal (partition haar l β)) • wilsonLaw g l β haar := by
  rw [extendedLaw_fst (total_measurable β)]
  refine Measure.ext fun s hs => ?_
  have mE : Measurable fun E : Momentum g l => ENNReal.ofReal (Real.exp (-motion E)) :=
    (motion_continuous.measurable.neg.exp).ennreal_ofReal
  have mU : Measurable fun U : Configuration g l => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) :=
    ((energy_continuous.measurable.const_mul (-β)).exp).ennreal_ofReal
  have mT : Measurable fun z : Phase g l => ENNReal.ofReal (Real.exp (-total β z)) := ((total_measurable β).neg.exp).ennreal_ofReal
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),Measure.smul_apply,smul_eq_mul]
  have r : (Prod.fst ⁻¹' s : Set (Phase g l)) = s ×ˢ (univ : Set (Momentum g l)) := by ext; simp
  rw [r,flat,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ mT.aemeasurable]
  have inner : ∀ U : Configuration g l, ∫⁻ E : Momentum g l, ENNReal.ofReal (Real.exp (-total β (U,E))) ∂(Measure.pi fun _ : Link l => ν) =
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) * momentumWeight ν l := by
    intro U
    rw [momentumWeight,← lintegral_const_mul _ mE]
    refine lintegral_congr fun E => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    simp only [total]
    ring
  simp only [inner]
  rw [lintegral_mul_const _ mU]
  have Z := partition_pos (l := l) haar β
  have w : wilsonLaw g l β haar s = ∫⁻ U in s, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / partition haar l β) ∂(Measure.pi fun _ : Link l => haar) :=
    withDensity_apply _ hs
  have e : ∀ U : Configuration g l, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) =
      ENNReal.ofReal (partition haar l β) * ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / partition haar l β) := by
    intro U
    rw [← ENNReal.ofReal_mul Z.le,mul_div_cancel₀ _ Z.ne']
  have mD : Measurable fun U : Configuration g l => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / partition haar l β) :=
    (((energy_continuous.measurable.const_mul (-β)).exp).div_const _).ennreal_ofReal
  simp only [e]
  rw [lintegral_const_mul _ mD,w,mul_comm,mul_assoc]

end Law

end

end Foundations.Substitutions.WilsonTick
