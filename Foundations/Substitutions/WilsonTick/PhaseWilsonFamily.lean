import Foundations.Substitutions.WilsonTick.PhaseWilsonPoint

/-! # Finite signed comparisons of localized reads, including arbitrary spectators -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {n : ℕ}


open CloverSplit (nested)
variable (T : Hierarchy C) {ι : Type} [Fintype ι]

theorem phase_eval (h : T.Reconstructed) (p : Point T) :
    Continuous (fun i => p.eval T (some i)) ∧
    (∫ i, p.eval T (some i) ∂T.phaseMeasure) = p.eval T none := by
  unfold Point.eval
  refine ⟨(h.characterContinuity _ _ p.distinct).const_mul _,?_⟩
  rw [integral_const_mul,h.mixture _ _ p.distinct]

def actual (p : ι → Point T) (i : Option T.Character) :=
  (∑ k, (p k).eval T i).re

theorem mean_actual (h : T.Reconstructed) (p : ι → Point T) :
    (∫ i, actual T p (some i) ∂T.phaseMeasure) = actual T p none := by
  have : IsProbabilityMeasure T.phaseMeasure := h.normalized
  have hi (k : ι) : Integrable (fun i => (p k).eval T (some i)) T.phaseMeasure :=
    (phase_eval T h (p k)).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold actual
  refine (integral_re (integrable_finsetSum Finset.univ fun k _ => hi k)).trans ?_
  rw [integral_finsetSum Finset.univ fun k _ => hi k]
  exact congrArg Complex.re (Finset.sum_congr rfl fun k _ => (phase_eval T h (p k)).2)

def localized {p : ι → Point T} {r : ℝ}
    (v : ∀ k, Placement T (p k) r) (o : ℕ → ℕ) (z : ℕ × ℕ) :=
  (∑ k, (v k).eval T o z).re

theorem family_recovered (h : T.Properties o) (p : ι → Point T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ v : ∀ k, Placement T (p k) r,
      ∀ᶠ z in nested, |localized T v o z - actual T p none| < ε := by
  let d := ε / ((Fintype.card ι:ℝ)+1)
  have dp : 0 < d := by unfold d; positivity
  have each (k : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ v : Placement T (p k) r,
      ∀ᶠ z in nested, dist (v.eval T o z) ((p k).eval T none) < d := by
    obtain ⟨δ,hd,est⟩ := point_recovered T h (p k) dp
    filter_upwards [Ioc_mem_nhdsGT hd] with r hr
    exact est r hr.1 hr.2
  filter_upwards [eventually_all.mpr each] with r hr v
  filter_upwards [eventually_all.mpr (fun k => hr k (v k))] with z hz
  unfold localized actual
  rw [← Complex.sub_re,← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans_lt ((norm_sum_le _ _).trans_lt ?_)
  have b (k : ι) : ‖(v k).eval T o z - (p k).eval T none‖ ≤ d := by
    rw [← dist_eq_norm]
    exact (hz k).le
  refine lt_of_le_of_lt (Finset.sum_le_sum (s := Finset.univ) fun k _ => b k) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_lt_mul_of_pos_right (lt_add_one _) dp).trans_eq (by unfold d; field_simp)

/-- It suffices to exhibit arbitrarily narrow finite tests along which the
one-sided bound holds frequently in the ordered filter. -/
def Upper (o : ℕ → ℕ) (p : ι → Point T) (b : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ), ∃ v : ∀ k, Placement T (p k) r,
    ∃ᶠ z in nested, localized T v o z ≤ b+ε

theorem mean_le_of_upper (h : T.Properties o) (p : ι → Point T) {b : ℝ}
    (bound : Upper T o p b) :
    (∫ i, actual T p (some i) ∂T.phaseMeasure) ≤ b := by
  rw [mean_actual T h.reconstruction]
  by_contra! bad
  let ε := (actual T p none-b)/3
  have hp : 0 < ε := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨r,⟨v,freq⟩,est⟩ := ((bound ε hp).and_eventually (family_recovered T h p hp)).exists
  obtain ⟨z,le,close⟩ := (freq.and_eventually (est v)).exists
  unfold ε at le close
  linarith only [bad,le,(abs_lt.mp close).1]

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.mean_le_of_upper
