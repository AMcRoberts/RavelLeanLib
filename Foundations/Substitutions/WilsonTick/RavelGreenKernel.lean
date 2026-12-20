import Foundations.Substitutions.WilsonTick.RavelLoopEnergy

/-! # Finite Wilson Green kernel and volume-independent tails -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def pointColor (y : Site l) (v : WilsonColor g) : ColorL2 g l :=
  WithLp.toLp 2 (Pi.single y v)

def greenKernel (U : Configuration g l) (x y : Site l) (v : WilsonColor g) : WilsonColor g :=
  colorGreen U (pointColor y v) x

private theorem pair_single {ι V : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : PiLp 2 (fun _ : ι => V)) (y : ι) (v : V) :
    inner ℝ F (WithLp.toLp 2 (Pi.single y v)) = inner ℝ (F y) v := by
  rw [PiLp.inner_apply]
  change ∑ z, inner ℝ (F z) ((Pi.single y v : ι → V) z) = _
  rw [Finset.sum_eq_single y]
  · rw [Pi.single_eq_same]
  · intro z _ hz
    rw [Pi.single_eq_of_ne hz,inner_zero_right]
  · simp

theorem pointColor_pair (F : ColorL2 g l) (y : Site l) (v : WilsonColor g) :
    inner ℝ F (pointColor y v) = inner ℝ (F y) v :=
  pair_single F y v

theorem kernel_control (U : Configuration g l) (x y : Site l) (I : Finset (Fin l.val))
    {ε : ℝ} (he : 0 < ε) (hx : shiftConf x U ∉ nearParallel g l I ε)
    (hy : shiftConf y U ∉ nearParallel g l I ε) (v : WilsonColor g) :
    ε^2 * ‖greenKernel U x y v‖ ≤ spineCost (l := l) I * ‖v‖ := by
  let F := colorGreen U (pointColor y v)
  let B := spineCost (l := l) I * ‖v‖
  have hc : 0 ≤ spineCost (l := l) I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ B := mul_nonneg hc (norm_nonneg _)
  have est (z : Site l) (hz : shiftConf z U ∉ nearParallel g l I ε) :
      ε^2 * ‖F z‖^2 ≤ B * ‖F y‖ := by
    have h := local_coercivity U F I he {z} (by simpa using hz)
    rw [Finset.sum_singleton] at h
    apply h.trans
    unfold F B
    rw [colorGreen_energy,pointColor_pair,mul_assoc, mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hc
  change ε^2 * ‖F x‖ ≤ B
  have bd (z : Site l) (hz : shiftConf z U ∉ nearParallel g l I ε)
      (h : ‖F y‖ ≤ ‖F z‖) : ε^2 * ‖F z‖ ≤ B := by
    rcases (norm_nonneg (F z)).eq_or_lt with e|p
    · rw [← e,mul_zero]; exact hb
    apply le_of_mul_le_mul_right _ p
    rw [mul_assoc,← sq]
    exact (est z hz).trans (mul_le_mul_of_nonneg_left h hb)
  rcases le_total ‖F y‖ ‖F x‖ with h|h
  · exact bd x hx h
  · exact (mul_le_mul_of_nonneg_left h (sq_nonneg ε)).trans (bd y hy le_rfl)

/-- This event tests every input direction at once. -/
def largeKernel (g : GaugeGroup) (l : ℕ+) (x y : Site l) (t : ℝ) :=
  {U : Configuration g l | ∃ v : WilsonColor g, t * ‖v‖ < ‖greenKernel U x y v‖}

theorem kernel_tail (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      ∀ ε > 0, ε ≤ 1 → ∀ I : Finset (Fin l.val), finrank ℝ g.lieAlgebra ≤ I.card →
      ∀ x y : Site l, (wilsonLaw g l β haar).real
        (largeKernel g l x y (spineCost (l := l) I / ε^2)) ≤
          2 * (3 ^ finrank ℝ g.lieAlgebra * (C * β ^ finrank ℝ g.lieAlgebra) ^ I.card *
            ε ^ (I.card - finrank ℝ g.lieAlgebra)) := by
  obtain ⟨C,hc,h⟩ := nearParallel_decay hg haar
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with β hb
  intro l hl ε he h1 I hi x y
  let μ := wilsonLaw g l β haar
  let A := nearParallel g l I ε
  let E (z : Site l) := shiftConf z ⁻¹' A
  have sub : largeKernel g l x y (spineCost (l := l) I / ε^2) ⊆ E x ∪ E y := by
    rintro U ⟨v,hv⟩
    by_contra hn
    have b := kernel_control U x y I he (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) v
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm _ (ε^2)] at hv
    exact (not_lt_of_ge b) hv
  have each (z : Site l) : μ.real (E z) ≤ μ.real A := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have m := Measure.le_map_apply (μ := μ) (shiftConf_continuous z).measurable.aemeasurable A
    rw [show μ.map (shiftConf z) = μ from wilsonLaw_map_shiftConf z β haar] at m
    exact m
  rw [two_mul]
  exact (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ((each x).trans (hb hl ε he h1 I hi))
      ((each y).trans (hb hl ε he h1 I hi))))

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.kernel_tail
