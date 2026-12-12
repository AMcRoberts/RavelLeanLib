import Foundations.Substitutions.WilsonTick.FieldContinuumVacuumPathMoments

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators

noncomputable section
variable {a : Axis} {n : Side}

/-- Spatial translation of one slice by a row vector. -/
def leafTranslation (v : Row a n) : Leaf SUtwo a n ≃ᵐ Leaf SUtwo a n :=
  MeasurableEquiv.piCongrLeft (fun _ : Tile a n => SUtwo.El)
    (((Equiv.addRight v).prodCongr (Equiv.refl (Flat a))).symm)

def threadTranslation (v : Row a n) : Thread SUtwo a n ≃ᵐ Thread SUtwo a n :=
  MeasurableEquiv.piCongrLeft (fun _ : Row a n => SUtwo.El) (Equiv.addRight v).symm

theorem leaf_translation_apply (v : Row a n) (X : Leaf SUtwo a n) (e : Tile a n) :
    leafTranslation v X e = X (e.1+v,e.2) := by
  let E := (Equiv.addRight v).prodCongr (Equiv.refl (Flat a))
  have h := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ => SUtwo.El) X (E e)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem thread_translation_apply (v : Row a n) (X : Thread SUtwo a n) (e : Row a n) :
    threadTranslation v X e = X (e+v) := by
  let E := Equiv.addRight v
  have h := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ => SUtwo.El) X (E e)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem leaf_translation_preserving (v : Row a n) :
    MeasurePreserving (leafTranslation v) (trans n SUtwo a) (trans n SUtwo a) :=
  measurePreserving_piCongrLeft (fun _ : Tile a n => SUtwo.probHaar) _

theorem thread_translation_preserving (v : Row a n) :
    MeasurePreserving (threadTranslation v) (threads n SUtwo a) (threads n SUtwo a) :=
  measurePreserving_piCongrLeft (fun _ : Row a n => SUtwo.probHaar) _

theorem slice_weight_translate (β : ℝ) (v : Row a n) (X Y : Leaf SUtwo a n)
    (T : Thread SUtwo a n) :
    Slice.weight a β (leafTranslation v X) (leafTranslation v Y) (threadTranslation v T) =
      Slice.weight a β X Y T := by
  have loop (X : Leaf SUtwo a n) (f : SmallFace a n) :
      smallLoop a (leafTranslation v X) f = smallLoop a X (f.1+v,f.2) := by
    simp [smallLoop,leaf_translation_apply,forward,add_left_comm,add_comm]
  have conn (X Y : Leaf SUtwo a n) (T : Thread SUtwo a n) (e : Tile a n) :
      connect a (leafTranslation v X) (leafTranslation v Y) (threadTranslation v T) e =
        connect a X Y T (e.1+v,e.2) := by
    have h : forward a e.1 e.2+v = forward a (e.1+v) e.2 := by unfold forward; abel
    simp only [connect,leaf_translation_apply,thread_translation_apply,h]
  have spatial (X : Leaf SUtwo a n) : Slice.potential a (leafTranslation v X) =
      Slice.potential a X := by
    unfold Slice.potential
    simp_rw [loop]
    exact Equiv.sum_comp ((Equiv.addRight v).prodCongr (Equiv.refl (Pair a)))
      (fun f : SmallFace a n => SUtwo.price (smallLoop a X f))
  have time : Slice.transition a (leafTranslation v X) (leafTranslation v Y)
      (threadTranslation v T) = Slice.transition a X Y T := by
    unfold Slice.transition
    simp_rw [conn]
    exact Equiv.sum_comp ((Equiv.addRight v).prodCongr (Equiv.refl (Flat a)))
      (fun e : Tile a n => SUtwo.price (connect a X Y T e))
  unfold Slice.weight evenPart
  rw [spatial X,spatial Y,time]

theorem heat_translate (β : ℝ) (v : Row a n) (X Y : Leaf SUtwo a n) :
    heatR a β (leafTranslation v X) (leafTranslation v Y) = heatR a β X Y := by
  unfold heatR
  rw [← (thread_translation_preserving v).integral_comp']
  simp_rw [slice_weight_translate]

theorem thread_translation_one (v : Row a n) : threadTranslation v (1 : Thread SUtwo a n) = 1 := by
  funext e
  rw [thread_translation_apply]
  rfl

theorem top_translate {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (X : Leaf SUtwo a n) :
    top (trans n SUtwo a) (heatR a β) (leafTranslation v X) = top (trans n SUtwo a) (heatR a β) X :=
  (slab_bounds (G := SUtwo) (a := a) (n := n) hβ).top_invariant (leafTranslation v)
    (leaf_translation_preserving v) (heat_translate β v) X

/-- The actual temporal row is invariant under spatial translation of
both slices. -/
theorem temporal_row_translate {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (X Y : Leaf SUtwo a n) :
    temporalRow β (leafTranslation v X) (leafTranslation v Y) = temporalRow β X Y := by
  rw [temporal_row_ground_density,temporal_row_ground_density]
  let μ := trans n SUtwo a
  let K := fun V W : Leaf SUtwo a n => Slice.weight a β V W 1
  let h := top μ (heatR (G := SUtwo) (n := n) a β)
  have Kt (V W : Leaf SUtwo a n) : K (leafTranslation v V) (leafTranslation v W) = K V W := by
    have w := slice_weight_translate β v V W 1
    rw [thread_translation_one] at w
    exact w
  have ht (V : Leaf SUtwo a n) : h (leafTranslation v V) = h V := top_translate hβ v V
  have opt : op μ K h (leafTranslation v X) = op μ K h X := by
    unfold op
    rw [← (leaf_translation_preserving v).integral_comp']
    simp_rw [Kt,ht]
    rfl
  change K (leafTranslation v X) (leafTranslation v Y) * h (leafTranslation v Y) /
      op μ K h (leafTranslation v X) = K X Y * h Y / op μ K h X
  rw [Kt,ht,opt]


/-- Spatial translation of a paired slice, both sheets. -/
def pairTranslation (v : Row a n) : WilsonSlicePair a n ≃ᵐ WilsonSlicePair a n :=
  (leafTranslation v).prodCongr (leafTranslation v)

theorem direct_pair_row_translate {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (p q : WilsonSlicePair a n) :
    wilsonDirectPairRow β (pairTranslation v p) (pairTranslation v q) = wilsonDirectPairRow β p q := by
  unfold wilsonDirectPairRow
  change temporalRow β (leafTranslation v p.1) (leafTranslation v q.1) *
    temporalRow β (leafTranslation v p.2) (leafTranslation v q.2) = _
  rw [temporal_row_translate hβ,temporal_row_translate hβ]

theorem history_density_translate {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) {N : ℕ}
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    wilsonHistoryDensity (wilsonDirectPairRow β) (pairTranslation v p) (fun i => pairTranslation v (q i)) =
      wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  have node (i : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) (pairTranslation v p) (fun i => pairTranslation v (q i)) i =
        pairTranslation v (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i) := by
    induction i using Fin.cases <;> rfl
  unfold wilsonHistoryDensity
  simp_rw [node,direct_pair_row_translate hβ]

theorem vacuum_law_translation_preserving {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    MeasurePreserving (leafTranslation v) ρ ρ := by
  intro ν ρ
  let T := leafTranslation (a := a) (n := n) v
  let Z := ∫ z, top ν (heatR a β) z ^ 2 ∂ν
  let f : Leaf SUtwo a n → ENNReal := fun p => ENNReal.ofReal (top ν (heatR a β) p ^ 2 / Z)
  have fT (x : Leaf SUtwo a n) : f (T x) = f x := by
    have t : top ν (heatR a β) (leafTranslation v x) = top ν (heatR a β) x := top_translate hβ v x
    simp only [f,T,t]
  have hb : Measurable (top ν (heatR (G := SUtwo) (n := n) a β)) :=
    (temporal_kernel_ground (a := a) (n := n) hβ).bm.1
  have fm : Measurable f := ((hb.pow_const 2).div_const Z).ennreal_ofReal
  refine ⟨T.measurable,?_⟩
  ext s hs
  change (ν.withDensity f).map T s = (ν.withDensity f) s
  rw [Measure.map_apply T.measurable hs,withDensity_apply _ (hs.preimage T.measurable),
    withDensity_apply _ hs,← lintegral_indicator (hs.preimage T.measurable),← lintegral_indicator hs]
  have ind : (T ⁻¹' s).indicator f = (s.indicator f) ∘ T := by
    funext x
    by_cases hx : T x ∈ s
    · simp [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ T ⁻¹' s from hx),fT]
    · simp [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show x ∉ T ⁻¹' s from hx)]
  rw [ind]
  exact (leaf_translation_preserving v).lintegral_comp (fm.indicator hs)

set_option maxHeartbeats 1600000 in
/-- Spatial stationarity of the actual two-sheet Wilson history:
translating every slice of both sheets by the same row vector leaves
the original stationary pair law unchanged. -/
theorem wilson_stationary_pair_path_translation {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (N : ℕ)
    {F : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) → ℝ} (Fb : BM F) :
    (∫ w, F (pairTranslation v w.1, fun i => pairTranslation v (w.2 i)) ∂wilsonStationaryPairPathLaw β N) =
      ∫ w, F w ∂wilsonStationaryPairPathLaw β N := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (temporal_kernel_ground (a := a) (n := n) hβ).wilson_vacuum_probability
  let Tp := pairTranslation (a := a) (n := n) v
  let Tq : (Fin N → WilsonSlicePair a n) ≃ᵐ (Fin N → WilsonSlicePair a n) :=
    MeasurableEquiv.piCongrRight (fun _ => Tp)
  have Tpres : MeasurePreserving Tp (ν.prod ν) (ν.prod ν) :=
    (leaf_translation_preserving v).prod (leaf_translation_preserving v)
  have Tqpres : MeasurePreserving Tq (Measure.pi fun _ : Fin N => ν.prod ν)
      (Measure.pi fun _ : Fin N => ν.prod ν) :=
    measurePreserving_pi _ _ (fun _ => Tpres)
  have ρpres : MeasurePreserving Tp (ρ.prod ρ) (ρ.prod ρ) :=
    (vacuum_law_translation_preserving hβ v).prod (vacuum_law_translation_preserving hβ v)
  have Tw : Measurable (fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      (Tp w.1, fun i => Tp (w.2 i))) :=
    (Tp.measurable.comp measurable_fst).prodMk (Tq.measurable.comp measurable_snd)
  rw [wilson_stationary_pair_path_integral hβ (Replica.bm_comp Fb Tw),
    wilson_stationary_pair_path_integral hβ Fb]
  let dens := fun (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) =>
    wilsonHistoryDensity (wilsonDirectPairRow β) p q
  let G := fun p => ∫ q, dens p q * F (p,q) ∂Measure.pi (fun _ : Fin N => ν.prod ν)
  have inner (p : WilsonSlicePair a n) :
      (∫ q, dens p q * F (Tp p, fun i => Tp (q i)) ∂Measure.pi (fun _ : Fin N => ν.prod ν)) = G (Tp p) := by
    have e (q : Fin N → WilsonSlicePair a n) : dens p q * F (Tp p, fun i => Tp (q i)) =
        (fun q' => dens (Tp p) q' * F (Tp p,q')) (Tq q) := by
      simp only [dens]
      rw [show (Tq q) = fun i => Tp (q i) from rfl,history_density_translate hβ v]
    simp_rw [e]
    exact Tqpres.integral_comp' (g := fun q' => dens (Tp p) q' * F (Tp p,q'))
  refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (ρpres.integral_comp' (g := G))
  exact inner p

end

end Foundations.Substitutions.WilsonTick
