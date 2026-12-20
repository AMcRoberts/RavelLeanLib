import Foundations.Substitutions.WilsonTick.RavelSpineProbability
import Foundations.Substitutions.WilsonTick.RavelBallCounting

/-! # Uniform near-parallel color bounds with configuration-dependent direction -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Module
noncomputable section

private theorem direction_union {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (A : E → ℝ → Set X) {ε b : ℝ} (he : 0 < ε) (hb : 0 ≤ b)
    (move : ∀ v w : E, ‖v - w‖ < 2*ε → A v ε ⊆ A w (5*ε))
    (test : ∀ w : E, ‖w‖ = 1 → μ.real (A w (5*ε)) ≤ b) :
    μ.real {x | ∃ v : E, ‖v‖ = 1 ∧ x ∈ A v ε} ≤ ((2+ε)/ε)^finrank ℝ E * b := by
  obtain ⟨S,_,_,cover,_,bound⟩ := exists_finiteDimensional_counted_net (E := E) he zero_le_one
  let D (s : E) := {x | ∃ v : E, ‖v‖ = 1 ∧ ‖v - s‖ < ε ∧ x ∈ A v ε}
  have each (s : E) : μ.real (D s) ≤ b := by
    by_cases h : (D s).Nonempty
    · obtain ⟨_,w,hw,hs,_⟩ := h
      apply le_trans _ (test w hw)
      refine measureReal_mono ?_
      rintro x ⟨v,_,hv,hx⟩
      apply move v w _ hx
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub v s w).trans_lt
        (add_lt_add hv ((norm_sub_rev s w).trans_lt hs))
    · rw [Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty]
      exact hb
  have sub : {x | ∃ v : E, ‖v‖ = 1 ∧ x ∈ A v ε} ⊆ ⋃ s ∈ S, D s := by
    rintro x ⟨v,hv,hx⟩
    obtain ⟨s,hs,h⟩ := cover v hv.le
    exact Set.mem_iUnion₂.mpr ⟨s,hs,v,hv,h,hx⟩
  refine (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S D).trans ?_)
  apply (Finset.sum_le_sum (fun s _ => each s)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  simp only [mul_one] at bound
  exact mul_le_mul_of_nonneg_right bound hb

open YangMills

variable {g : GaugeGroup} {l : ℕ+}

def nearParallel (g : GaugeGroup) (l : ℕ+) (I : Finset (Fin l.val)) (ε : ℝ) :
    Set (Configuration g l) :=
  {U | ∃ v : (gaugeCore g).Color, ‖v‖ = 1 ∧ U ∈ spineEvent (l := l) (spineNear (g := g) v ε) I}

private theorem move_direction (G : YM.Gauge) (a : G.El) (v w : G.Color) (ε : ℝ)
    (h : ‖v-w‖ < 2*ε) (hm : dist (G.adjoint a v) v < ε) :
    dist (G.adjoint a w) w < 5*ε := by
  have e : dist (G.adjoint a w) (G.adjoint a v) = ‖v-w‖ := by
    rw [dist_eq_norm,← map_sub,G.norm_adjoint,norm_sub_rev]
  have t := dist_triangle (G.adjoint a w) (G.adjoint a v) w
  have q := dist_triangle (G.adjoint a v) v w
  rw [dist_eq_norm v w] at q
  linarith

theorem nearParallel_probability (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      ∀ ε > 0, ∀ I : Finset (Fin l.val),
        (wilsonLaw g l β haar).real (nearParallel g l I ε) ≤
          ((2+ε)/ε)^finrank ℝ g.lieAlgebra *
            (C * β ^ finrank ℝ g.lieAlgebra * (5*ε)) ^ I.card := by
  obtain ⟨C,hc,h⟩ := spine_color_probability haar hg
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with β hb hp
  intro l hl ε he I
  let G := gaugeCore g
  have d : finrank ℝ G.Color = finrank ℝ g.lieAlgebra := by
    have e : finrank ℝ G.Color = finrank ℝ G.lie := G.colorIso.finrank_eq
    rw [e,show G.lie = g.lieAlgebra from gaugeCore_lie g]
    rfl
  let A (v : G.Color) (r : ℝ) := spineEvent (l := l) (spineNear (g := g) v r) I
  have mv : ∀ v w : G.Color, ‖v-w‖ < 2*ε → A v ε ⊆ A w (5*ε) :=
    fun v w hv U hu j hj => move_direction G (spineHolonomies U j) v w ε hv (hu j hj)
  have est := direction_union (wilsonLaw g l β haar) A he
    (by positivity : 0 ≤ (C * β ^ finrank ℝ g.lieAlgebra * (5*ε)) ^ I.card) mv
    (fun w hw => hb hl w hw _ (by positivity) I)
  rw [d] at est
  exact est

/-- Every loop beyond the color dimension contributes one further power of
the tolerance. The bound holds for any choice of the tested slices. -/
theorem nearParallel_decay (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      ∀ ε > 0, ε ≤ 1 → ∀ I : Finset (Fin l.val), finrank ℝ g.lieAlgebra ≤ I.card →
        (wilsonLaw g l β haar).real (nearParallel g l I ε) ≤
          3 ^ finrank ℝ g.lieAlgebra * (C * β ^ finrank ℝ g.lieAlgebra) ^ I.card *
            ε ^ (I.card - finrank ℝ g.lieAlgebra) := by
  obtain ⟨C,hc,h⟩ := nearParallel_probability hg haar
  refine ⟨5*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with β hb hp
  intro l hl ε he h1 I hi
  apply (hb hl ε he I).trans
  let d := finrank ℝ g.lieAlgebra
  have pow : ε ^ I.card = ε ^ d * ε ^ (I.card - d) := by rw [← pow_add,Nat.add_sub_of_le hi]
  have h3 : (2+ε)^d ≤ (3:ℝ)^d := pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [div_pow,show C * β ^ finrank ℝ g.lieAlgebra * (5*ε) =
    (5*C * β ^ finrank ℝ g.lieAlgebra)*ε by ring, mul_pow _ ε I.card,pow]
  refine le_trans (b := (3^d / ε^d) *
    ((5*C * β^d)^I.card * (ε^d * ε^(I.card-d)))) ?_ ?_
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
  · unfold d
    field_simp
    exact le_rfl

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.nearParallel_decay
