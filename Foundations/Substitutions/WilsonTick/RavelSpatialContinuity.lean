import Foundations.Substitutions.WilsonTick.RavelSpatialEvolution

/-! # Strong continuity of the spatial Wilson transfer -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace NNReal
noncomputable section
variable {α : Type*}

private theorem continuous_gram_curve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ℝ≥0 → H)
    (c : Continuous (fun z : ℝ≥0 × ℝ≥0 => ⟪v z.1,v z.2⟫_ℂ)) : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : Continuous (fun s => ‖v s - v t‖^2) := by
    have a : Continuous fun s => ⟪v s,v s⟫_ℂ :=
      c.comp (continuous_id.prodMk continuous_id)
    have b : Continuous fun s => ⟪v s,v t⟫_ℂ :=
      c.comp (continuous_id.prodMk continuous_const)
    have e (s) : ‖v s - v t‖^2 = (⟪v s,v s⟫_ℂ).re -
        2 * (⟪v s,v t⟫_ℂ).re + ‖v t‖^2 := by
      rw [norm_sub_sq (𝕜 := ℂ),@norm_sq_eq_re_inner ℂ H _ _ _ (v s)]
      rfl
    simp_rw [e]
    exact ((Complex.continuous_re.comp a).sub
      ((Complex.continuous_re.comp b).const_mul _)).add continuous_const
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq] using (h.tendsto t).sqrt

namespace TraceGram.TimeLaw
variable {K : TraceGram α} (L : K.TimeLaw)

theorem strong (c : ∀ i, Continuous (fun t => K.state (later t i))) (x : K.Space) :
    Continuous (fun t => L.op t x) := by
  have finite (y : K.Pre) : Continuous (fun t => L.op t (K.inject y)) := by
    induction y using K.pre_induction with
    | zero => simp; exact continuous_const
    | add u v a b =>
      simp only [map_add]
      exact a.add b
    | atom i z =>
      simp only [map_smul]
      change Continuous (fun t => z • L.op t (K.state i))
      simp_rw [op_state]
      exact (c i).const_smul z
  have dist_le (t : ℝ≥0) (x y : K.Space) :
      dist (L.op t x) (L.op t y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact L.op_bound t _
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨y,hy⟩ := K.dense_inject.exists_dist_lt x (show 0 < ε/3 by positivity)
  obtain ⟨δ,hd,b⟩ := Metric.continuousAt_iff.mp (finite y).continuousAt
    (ε/3) (by positivity)
  refine ⟨δ,hd,fun s h => ?_⟩
  have a := (dist_le s x (K.inject y)).trans_lt hy
  have d := (dist_le t x (K.inject y)).trans_lt hy
  have e : dist (L.op s (K.inject y)) (L.op t (K.inject y)) < ε/3 := b h
  exact (dist_triangle (L.op s x) (L.op s (K.inject y)) (L.op t x)).trans_lt (by
    linarith [dist_triangle (L.op s (K.inject y)) (L.op t (K.inject y)) (L.op t x),
      dist_comm (L.op t x) (L.op t (K.inject y))])

end TraceGram.TimeLaw

variable {g : GaugeGroup} {slope : ℝ} {D : SiteSchedule g slope α}
  {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ} {G : α × α → ℝ → ℝ}

theorem SpatialFamily.strong (L : SpatialFamily D m o F G) (hs : 0 < slope)
    (c : ∀ a, ContinuousOn (G a) (Ioi 0)) (x : (L.gram hs).Space) :
    Continuous (fun t => (L.timeLaw hs).op t x) := by
  apply (L.timeLaw hs).strong _ x
  intro i
  apply continuous_gram_curve
  simp_rw [TraceGram.state_inner]
  let u := fun z : ℝ≥0 × ℝ≥0 => i.2.val + z.1 + (i.2.val + z.2)
  have h : Continuous u := by unfold u; fun_prop
  have pos : ∀ z, u z ∈ Ioi (0:ℝ) := fun z =>
    add_pos (add_pos_of_pos_of_nonneg i.2.property z.1.property)
      (add_pos_of_pos_of_nonneg i.2.property z.2.property)
  exact Complex.continuous_ofReal.comp ((c (i.1,i.1)).comp_continuous h pos)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.strong
