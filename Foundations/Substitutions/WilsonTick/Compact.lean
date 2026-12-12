import Foundations.Substitutions.WilsonTick.Tick

/-! The gauge group of the definition is compact, and its probability Haar measure is unchanged by
right multiplication and by inversion. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills Topology

variable {g : GaugeGroup}

theorem unitary_closed (m : ℕ) : IsClosed {A : Matrix (Fin m) (Fin m) ℂ | A ∈ unitary (Matrix (Fin m) (Fin m) ℂ)} := by
  have e : {A : Matrix (Fin m) (Fin m) ℂ | A ∈ unitary (Matrix (Fin m) (Fin m) ℂ)} =
      {A | star A * A = 1} ∩ {A | A * star A = 1} := by
    ext A
    exact Iff.rfl
  rw [e]
  exact (isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const)

theorem mat_closedEmbedding : IsClosedEmbedding (mat (g := g)) := by
  have a : IsClosedEmbedding (fun u : g.image => (u : UnitaryRepresentation g.n)) := g.imageClosed.isClosedEmbedding_subtypeVal
  have b : IsClosedEmbedding (fun u : UnitaryRepresentation g.n => (u : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)) :=
    (unitary_closed (g.n+1)).isClosedEmbedding_subtypeVal
  exact b.comp a

instance image_compact : CompactSpace g.image := by
  rw [← isCompact_univ_iff,mat_closedEmbedding.isCompact_iff,image_univ]
  let K : Set (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := Set.pi univ fun _ => Set.pi univ fun _ => Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset mat_closedEmbedding.isClosed_range ?_
  rintro _ ⟨u,rfl⟩
  intro i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entry_norm_bound_of_unitary u.1.2 i j

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem haar_right (h : g.image) : haar.map (· * h) = haar := by
  have c : Continuous fun x : g.image => x * h := continuous_id.mul continuous_const
  have : IsProbabilityMeasure (haar.map (· * h)) := Measure.isProbabilityMeasure_map c.aemeasurable
  have : (haar.map (· * h)).IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (continuous_const_mul a).measurable c.measurable]
    have e : (fun x => a * x) ∘ (fun x => x * h) = (fun x => x * h) ∘ (fun x => a * x) := by
      funext x
      simp [mul_assoc]
    rw [e,← Measure.map_map c.measurable (continuous_const_mul a).measurable,map_mul_left_eq_self]
  have : (haar.map (· * h)).IsOpenPosMeasure := c.isOpenPosMeasure_map (fun y => ⟨y * h⁻¹,by simp⟩)
  have : (haar.map (· * h)).IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance haar_right_invariant : haar.IsMulRightInvariant := ⟨fun h => haar_right haar h⟩

instance haar_inv : haar.IsInvInvariant := by
  refine ⟨?_⟩
  have c : Continuous fun x : g.image => x⁻¹ := continuous_inv
  have : IsProbabilityMeasure haar.inv := by rw [Measure.inv]; exact Measure.isProbabilityMeasure_map c.aemeasurable
  have : haar.inv.IsMulLeftInvariant := inferInstance
  have : haar.inv.IsOpenPosMeasure := by rw [Measure.inv]; exact c.isOpenPosMeasure_map inv_surjective
  have : haar.inv.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end Foundations.Substitutions.WilsonTick
