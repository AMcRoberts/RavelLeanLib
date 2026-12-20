import Foundations.Substitutions.WilsonTick.OAIMassGapEquivalence

/-! # The connected read tends to zero without any rate hypothesis -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set
noncomputable section
variable {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
  (T : YangMills.WightmanTheory H Labels)

def vacuumPart (v : H.carrier) := ‖inner ℂ T.fields.vacuum.1 v‖ ^ 2

def connected (v : H.carrier) (t : ℝ) :=
  ‖oaiSpectralLaplace T v (Complex.I * (t:ℂ)) - (vacuumPart T v : ℂ)‖

def centered (v : H.carrier) :=
  v - inner ℂ T.fields.vacuum.1 v • T.fields.vacuum.1

theorem connected_eq (h : T.Axioms) (v : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    connected T v t =
      ∫ p, Real.exp (-t * YangMills.time p) ∂T.energyMomentum.diagonal (centered T v) := by
  unfold connected vacuumPart centered
  rw [Complex.ofReal_pow,oaiSpectralLaplace_imag T h.w0 v ht, ← oai_euclideanSemigroup_connected_inner T h.w0 h.w1 h.w2 v ht,
    oai_euclideanSemigroup_inner_eq_integral T h.w0 _ ht,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => Real.exp_nonneg _)]

theorem strictly_positive_time (h : T.Axioms) (v : H.carrier) :
    ∀ᵐ p ∂T.energyMomentum.diagonal (centered T v), 0 < YangMills.time p := by
  have ho : inner ℂ T.fields.vacuum.1 (centered T v) = 0 := by
    simp [centered,inner_self_eq_norm_sq_to_K,
      h.w1.domain.normalizedVacuum]
  have z := oai_orthogonal_zero_atom T h.w0 h.w2 _ ho
  have c := oai_diagonal_forwardCone_compl_zero T h.w0 (centered T v)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp z,measure_eq_zero_iff_ae_notMem.mp c]
    with p hp cp
  have cone : ‖YangMills.spatial p‖ ≤ YangMills.time p := not_not.mp cp
  by_contra! le
  have tz := le_antisymm le ((norm_nonneg _).trans cone)
  have sz := norm_eq_zero.mp (le_antisymm (cone.trans le) (norm_nonneg _))
  apply hp
  change p = 0
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact tz
  · exact congrArg (fun q : YangMills.Space => q j) sz

theorem connected_bound (h : T.Axioms) (v : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    connected T v t ≤ (T.energyMomentum.diagonal (centered T v)).real univ := by
  have := T.energyMomentum.finite (centered T v)
  rw [connected_eq T h v ht]
  have int := oai_exp_integrable T h.w0 (centered T v) (div_nonneg ht zero_le_two)
  rw [show -2*(t/2) = -t by ring] at int
  have e := integral_mono_ae int (integrable_const (1:ℝ))
    ((strictly_positive_time T h v).mono fun _ p =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) p.le))
  simpa using e

theorem connected_tendsto (h : T.Axioms) (v : H.carrier) :
    Tendsto (connected T v) atTop (𝓝 0) := by
  let μ := T.energyMomentum.diagonal (centered T v)
  have : IsFiniteMeasure μ := T.energyMomentum.finite _
  let f := fun t p => Real.exp (-t * YangMills.time p)
  have pos := strictly_positive_time T h v
  have limit : Tendsto (fun t => ∫ p, f t p ∂μ) atTop (𝓝 (∫ _p, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · apply Eventually.of_forall
      intro t
      have c : Continuous YangMills.time :=
        (continuous_apply YangMills.timeAxis).comp (PiLp.continuous_ofLp 2 _)
      exact (Real.continuous_exp.comp (c.const_mul _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      filter_upwards [pos] with p hp
      unfold f
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hp.le)
    · exact integrable_const _
    · filter_upwards [pos] with p hp
      simp only [f,neg_mul]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).atTop_mul_const hp))
  rw [integral_zero] at limit
  exact limit.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (connected_eq T h v ht).symm)

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.connected_tendsto
