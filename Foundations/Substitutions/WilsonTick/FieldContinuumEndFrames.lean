import Foundations.Substitutions.WilsonTick.FieldContinuumTemporalReframe
import Foundations.Substitutions.WilsonTick.FieldContinuumCollarResponse

/-! The relative exchange of two Wilson strips can align the end
frames on the original law. The frame correction is a signed
difference on the two end regions, including their temporal faces. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

local instance (E : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior E) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ E))

private def exchangeEnds (E : Finset (PinnedLink N a n)) (z : PairedHistory N a n) :
    PairedHistory N a n := (z.1, exchangePinnedHistory E z.2)

/-- Apply the same relative frame to the two strips before comparing
them, then restore the recorded frame after exchanging their ends. -/
def exchangeFramedEnds (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) : PairedHistory N a n :=
  temporalFrameRepaint u (exchangeEnds E (temporalFrameRepaint (fun j => (u j)⁻¹) z))

/-- The return from the common frame is charged by the changed
temporal plaquettes, through the signed difference of their costs. -/
def framedEndLogAction (β : ℝ) (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) : ℝ :=
  let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
  let z₁ := exchangeEnds E z₀
  pinnedContourLogAction β z₀.1 z₀.2 E +
    (temporalFrameAction β u z₁ - temporalFrameAction β u z₀)

private theorem end_safe (E : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ E) (p : WilsonSlicePair a n) :
    Disjoint E (pinnedDisagreement N p) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨s,e⟩ hs hd
  have h : s = 0 := ((Finset.mem_filter.mp hd).2).1
  exact noParent e (h ▸ hs)

theorem framed_end_density {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let d (w : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
    d (exchangeFramedEnds E u z) = Real.exp (-framedEndLogAction β E u z)*d z := by
  intro d
  let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
  let z₁ := exchangeEnds E z₀
  have restore : temporalFrameRepaint u z₀ = z := by
    simpa only [z₀, inv_inv] using temporal_frame_repaint_cancel (fun j => (u j)⁻¹) z
  have recolor : d z₁ = Real.exp (-pinnedContourLogAction β z₀.1 z₀.2 E)*d z₀ :=
    pinned_contour_log_density hβ z₀.1 z₀.2 E (end_safe E noParent z₀.1)
  have base : d z = Real.exp (-temporalFrameAction β u z₀)*d z₀ := by
    have h := temporal_frame_repaint_density hβ u z₀
    change d (temporalFrameRepaint u z₀) = _ at h
    rwa [restore] at h
  have finish : d (temporalFrameRepaint u z₁) = Real.exp (-temporalFrameAction β u z₁)*d z₁ :=
    temporal_frame_repaint_density hβ u z₁
  change d (temporalFrameRepaint u z₁) =
    Real.exp (-(pinnedContourLogAction β z₀.1 z₀.2 E +
      (temporalFrameAction β u z₁ - temporalFrameAction β u z₀)))*d z
  rw [finish,recolor,base,← mul_assoc,← Real.exp_add,← mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- The temporal faces that can see the change of ownership of the
end regions. -/
def endTemporalFaces (E : Finset (PinnedLink N a n)) : Finset (Fin N × Tile a n) := by
  classical
  exact Finset.univ.filter (fun i => (i.1.castSucc,i.2) ∈ E ∨ (i.1.succ,i.2) ∈ E)

private def frameFaceChange (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) (i : Fin N × Tile a n) : ℝ :=
  let X := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i.1.castSucc).2
  let Y := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i.1.succ).2
  SUtwo.price (connect a (repaint a X (u i.1.castSucc)) (repaint a Y (u i.1.succ)) 1 i.2) -
    SUtwo.price (connect a X Y 1 i.2)

private theorem frame_action_sum (β : ℝ) (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) :
    temporalFrameAction β u z = β*(∑ i : Fin N × Tile a n, frameFaceChange u z i) := by
  unfold temporalFrameAction
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [transition,frameFaceChange,Finset.sum_sub_distrib]

/-- Away from the end faces the two frame corrections cancel before
a norm is taken. Hence even a frame that moves through the entire
interior pays only for its restrictions to the two ends. -/
theorem framed_end_action_eq_end_faces (β : ℝ) (E : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
    let z₁ := exchangeEnds E z₀
    framedEndLogAction β E u z =
      pinnedContourLogAction β z₀.1 z₀.2 E +
        β*(∑ i ∈ endTemporalFaces E, (frameFaceChange u z₁ i - frameFaceChange u z₀ i)) := by
  intro z₀ z₁
  classical
  unfold framedEndLogAction
  change _ + (temporalFrameAction β u z₁ - temporalFrameAction β u z₀) = _
  rw [frame_action_sum,frame_action_sum,← mul_sub,← Finset.sum_sub_distrib]
  congr 2
  unfold endTemporalFaces
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i.1.castSucc,i.2) ∈ E ∨ (i.1.succ,i.2) ∈ E
  · rw [if_pos h]
  rw [if_neg h]
  symm
  have h₁ : (i.1.castSucc,i.2) ∉ E := fun p => h (Or.inl p)
  have h₂ : (i.1.succ,i.2) ∉ E := fun p => h (Or.inr p)
  have keep (v : PinnedLink N a n) (hv : v ∉ E) :
      (pinnedHistoryLink z₁.1 z₁.2 v).2 = (pinnedHistoryLink z₀.1 z₀.2 v).2 := by
    have hkeep := pinnedHistoryLink_exchange z₀.1 z₀.2 E (end_safe E noParent z₀.1) v
    rw [if_neg hv] at hkeep
    exact congrArg Prod.snd hkeep
  have x := keep (i.1.castSucc,i.2) h₁
  have y := keep (i.1.succ,i.2) h₂
  simp only [pinnedHistoryLink] at x y
  unfold frameFaceChange connect repaint
  simp only [Pi.one_apply,mul_one,inv_one]
  rw [x,y,sub_self]

/-- Squared changes of the end frames, in the native plaquette units. -/
def endFrameJumpEnergy (β : ℝ) (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) : ℝ :=
  β * ∑ i ∈ endTemporalFaces E, temporalFrameJump u i.1 i.2 ^ 2

/-- The temporal chords paired with the frame changes at the ends. -/
def endFrameNativeEnergy (β : ℝ) (E : Finset (PinnedLink N a n))
    (z : PairedHistory N a n) : ℝ :=
  β * ∑ i ∈ endTemporalFaces E,
    (returnChord
      ((Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i.1.castSucc).2 i.2)
      ((Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i.1.succ).2 i.2))^2

/-- The scalar end estimate applies to the actual Wilson correction:
one squared frame bill and two mixed bills against the physical
temporal chords. All three run over the same end faces. -/
theorem framed_end_action_correction_le {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
    let z₁ := exchangeEnds E z₀
    let jump := endFrameJumpEnergy β E u
    |framedEndLogAction β E u z - pinnedContourLogAction β z₀.1 z₀.2 E| ≤
      Real.sqrt (jump * endFrameNativeEnergy β E z₀) +
      Real.sqrt (jump * endFrameNativeEnergy β E z₁) + jump := by
  intro z₀ z₁ jump
  let C := endTemporalFaces E
  let J (i : Fin N × Tile a n) := temporalFrameJump u i.1 i.2
  let D (z' : PairedHistory N a n) (i : Fin N × Tile a n) := returnChord
    ((Fin.cons (α := fun _ => WilsonSlicePair a n) z'.1 z'.2 i.1.castSucc).2 i.2)
    ((Fin.cons (α := fun _ => WilsonSlicePair a n) z'.1 z'.2 i.1.succ).2 i.2)
  have cross (z' : PairedHistory N a n) :
      β*(∑ i ∈ C, J i*D z' i) ≤ Real.sqrt (jump*endFrameNativeEnergy β E z') := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq C J (D z')
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg β)).trans_eq (by
      change β^2 * ((∑ i ∈ C, J i^2)*(∑ i ∈ C, D z' i^2)) =
        (β*(∑ i ∈ C, J i^2))*(β*(∑ i ∈ C,D z' i^2))
      ring)
  have faceBound (z' : PairedHistory N a n) (i : Fin N × Tile a n) :
      |frameFaceChange u z' i| ≤ J i*D z' i + (J i)^2/2 :=
    temporal_plaquette_frame_jump _ _ (u i.1.castSucc) (u i.1.succ) i.2
  have cmp (i : Fin N × Tile a n) :
      |frameFaceChange u z₁ i - frameFaceChange u z₀ i| ≤
        J i*D z₀ i + J i*D z₁ i + (J i)^2 := by
    have h := (abs_sub (frameFaceChange u z₁ i) (frameFaceChange u z₀ i)).trans
      (add_le_add (faceBound z₁ i) (faceBound z₀ i))
    linarith only [h]
  rw [framed_end_action_eq_end_faces β E noParent u z]
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hβ]
  change β * |∑ i ∈ C, (frameFaceChange u z₁ i - frameFaceChange u z₀ i)| ≤ _
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => cmp i) hβ).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,mul_add,mul_add]
  exact add_le_add (add_le_add (cross z₀) (cross z₁)) le_rfl

private theorem exchange_ends_involutive (E : Finset (PinnedLink N a n)) :
    Function.Involutive (exchangeEnds E) := by
  intro z
  apply Prod.ext
  · rfl
  · funext j
    apply Prod.ext <;> funext e <;> by_cases h : (j.succ,e) ∈ E <;>
      simp [exchangeEnds,exchangePinnedHistory,Replica.exch,h]

theorem exchange_framed_ends_involutive (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) :
    Function.Involutive (exchangeFramedEnds E u) := by
  intro z
  unfold exchangeFramedEnds
  rw [temporal_frame_repaint_cancel,exchange_ends_involutive E]
  simpa only [inv_inv] using temporal_frame_repaint_cancel (fun j => (u j)⁻¹) z

theorem exchange_framed_ends_reference_preserving {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (u : Fin (N+1) → Thread SUtwo a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (exchangeFramedEnds E u) base base := by
  intro ν ρ base
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  have plain : MeasurePreserving (exchangeEnds E) base base :=
    (MeasurePreserving.id (ρ.prod ρ)).prod (exchangePinnedHistory_preserving E)
  exact (temporal_frame_repaint_reference_preserving hβ u).comp
    (plain.comp (temporal_frame_repaint_reference_preserving hβ (fun s => (u s)⁻¹)))

/-- The continuum estimate uses the tilt of the original Wilson
law by the localized end action, with the parent draw retained. -/
theorem framed_end_exchange_map {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (u : Fin (N+1) → Thread SUtwo a n) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map (exchangeFramedEnds E u) =
      μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-framedEndLogAction β E u z))) :=
  stationary_involution_exchange_map hβ _ _
    (exchange_framed_ends_reference_preserving hβ E u)
    (exchange_framed_ends_involutive E u) (framed_end_density hβ E noParent u)

private theorem temporal_frame_action_bounded {β : ℝ} (hβ : 0 ≤ β)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    |temporalFrameAction β u z| ≤ β*(2*(Fintype.card (Fin N × Tile a n):ℝ)) := by
  rw [frame_action_sum,abs_mul,abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin N × Tile a n,(2:ℝ) := Finset.sum_le_sum fun i _ => by
      let X := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i.1.castSucc).2
      let Y := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i.1.succ).2
      let p := connect a (repaint a X (u i.1.castSucc)) (repaint a Y (u i.1.succ)) 1 i.2
      let q := connect a X Y 1 i.2
      change |SUtwo.price p - SUtwo.price q| ≤ 2
      have hp := SUtwo.price_range p
      have hq := SUtwo.price_range q
      exact abs_le.mpr ⟨by linarith only [hp.1,hq.2],by linarith only [hp.2,hq.1]⟩
    _ = _ := by simp [mul_comm]

theorem framed_end_action_bounded {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) :
    ∃ B : ℝ, ∀ (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n),
      |framedEndLogAction β E u z| ≤ B := by
  let A (z : PairedHistory N a n) := pinnedContourLogAction β z.1 z.2 E
  have ac : Continuous A := pinned_contour_joint_log_action_continuous hβ E
  obtain ⟨K,cap⟩ := (isCompact_univ.image ac.abs).bddAbove
  let M := β*(2*(Fintype.card (Fin N × Tile a n):ℝ))
  refine ⟨K + (M+M),fun u z => ?_⟩
  let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
  let z₁ := exchangeEnds E z₀
  change |A z₀ + (temporalFrameAction β u z₁-temporalFrameAction β u z₀)| ≤ _
  exact (abs_add_le _ _).trans (add_le_add (cap ⟨z₀,Set.mem_univ _,rfl⟩)
    ((abs_sub _ _).trans (add_le_add (temporal_frame_action_bounded hβ u z₁)
      (temporal_frame_action_bounded hβ u z₀))))

set_option maxHeartbeats 950000 in
private theorem stationary_odd_read_square {β : ℝ} (hβ : 0 ≤ β)
    (T : PairedHistory N a n → PairedHistory N a n) (A : PairedHistory N a n → ℝ)
    (pres : let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
      MeasurePreserving T base base)
    (density : ∀ z, wilsonHistoryDensity (wilsonDirectPairRow β) (T z).1 (T z).2 =
      Real.exp (-A z)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2)
    (bounded : ∃ K : ℝ, ∀ z, |A z| ≤ K)
    {F : PairedHistory N a n → ℝ} (Fb : BM F) (odd : ∀ z, F (T z) = -F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,F z ∂μ)^2 ≤ (∫ z,A z ∂μ)*(∫ z,(F z)^2 ∂μ) := by
  intro μ
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  let q := d ∘ T
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have qb : BM q := Replica.bm_comp db pres.measurable
  have d0 (z) : 0 < d z := pinned_direct_history_density_pos hβ z.1 z.2
  have log (z) : Real.log (d z/q z) = A z := by
    have h := density z
    change q z = Real.exp (-A z)*d z at h
    rw [h,Real.exp_neg,inv_mul_eq_div,div_div_eq_mul_div,mul_div_cancel_left₀ _ (d0 z).ne',
      Real.log_exp]
  obtain ⟨K,cap⟩ := bounded
  have logb : BM (fun z => Real.log (d z/q z)) :=
    ⟨(db.1.div qb.1).log,K,fun z => (congrArg abs (log z)).trans_le (cap z)⟩
  have Ab : BM A := by rwa [← show (fun z => Real.log (d z/q z)) = A from funext log]
  have transport {g : PairedHistory N a n → ℝ} (gm : Measurable g) :
      (∫ z,g (T z) ∂base) = ∫ z,g z ∂base := by
    rw [← integral_map pres.measurable.aemeasurable gm.aestronglyMeasurable,pres.map_eq]
  have mass : (∫ z,d z ∂base) = ∫ z,q z ∂base := (transport db.1).symm
  have h := signed_collar_read_square_le_entropy (μ := base) db qb Fb logb
    d0 (fun z => d0 (T z)) mass 0
  have m : (∫ z,q z*F z ∂base) = -(∫ z,d z*F z ∂base) := by
    have e := transport (db.1.mul Fb.1)
    change (∫ z,q z*F (T z) ∂base) = ∫ z,d z*F z ∂base at e
    simp_rw [show ∀ z, F (T z) = -F z from odd,mul_neg,integral_neg] at e
    linarith only [e]
  have B2 : BM (fun z => (F z)^2) := by simpa only [pow_two] using Fb.mul Fb
  have V : (∫ z,q z*(F z)^2 ∂base) = ∫ z,d z*(F z)^2 ∂base := by
    have e := transport (db.1.mul B2.1)
    change (∫ z,q z*(F (T z))^2 ∂base) = ∫ z,d z*(F z)^2 ∂base at e
    simpa only [show ∀ z, F (T z) = -F z from odd,neg_sq] using e
  have phys {g : PairedHistory N a n → ℝ} (gb : BM g) :
      (∫ z,g z ∂μ) = ∫ z,d z*g z ∂base := by
    rw [wilson_stationary_pair_path_integral hβ gb]
    exact (integral_prod _ (db.mul gb).int).symm
  simp only [sub_zero,add_mul] at h
  rw [integral_add (db.mul B2).int (qb.mul B2).int,m,V] at h
  simp_rw [log] at h
  rw [phys Fb,phys Ab,phys B2]
  nlinarith only [h]

set_option maxHeartbeats 950000 in
/-- The signed comparison that reads the interior after aligning the
two end frames has the same whole-strip variance bound. -/
theorem framed_end_odd_read_square {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (u : Fin (N+1) → Thread SUtwo a n)
    {F : PairedHistory N a n → ℝ} (Fb : BM F)
    (odd : ∀ z, F (exchangeFramedEnds E u z) = -F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,F z ∂μ)^2 ≤
      (∫ z,framedEndLogAction β E u z ∂μ)*(∫ z,(F z)^2 ∂μ) :=
  stationary_odd_read_square hβ _ _
    (exchange_framed_ends_reference_preserving hβ E u) (framed_end_density hβ E noParent u)
    (let ⟨B,hB⟩ := framed_end_action_bounded hβ E; ⟨B,hB u⟩) Fb odd

/-- Apply the contraction accounting for the actual refined time
routes at precisely the faces of the two end regions. The coverage
requirement is on the two local return routes, rather than on every
time route through the strip. -/
theorem refined_recorded_end_frame_energy_le (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (d₀ : Flat a) {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    {nf : Side} {Nf : ℕ} {Rf : Finset (PinnedLink Nf a nf)}
    (F : HeldShellForest Rf) (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf)
    (z : PairedHistory Nf a nf) :
    let base (j : Fin N) (x : Row a n) := (refinedWilsonReadRoute sigma m t b nf (j.castSucc,(x,d₀))).1
    let root (j : Fin N) (x : Row a n) := stop (base j x) (refinedTimePrefix sigma m a j.val)
    let route := substitutionReturnPath sigma m a
    let charge (j : Fin N) (x : Row a n) :=
      ((returnReadLinks (root j x) route).map (fineHeldFrameChord F z)).sum
    (∀ i ∈ endTemporalFaces E,
      WilsonFineRouteColor Rf (root i.1 i.2.1) route true ∧
      WilsonFineRouteColor Rf (root i.1 (forward a i.2.1 i.2.2)) route true) →
    let u := F.frame ((joinStationaryShell Rf).symm z).1
    endFrameJumpEnergy β E (refinedRecordedSliceFrame (N := N) sigma m t b d₀ u z) ≤
      β*(∑ i ∈ endTemporalFaces E, (charge i.1 i.2.1+charge i.1 (forward a i.2.1 i.2.2))^2) := by
  intro base root route charge held u
  unfold endFrameJumpEnergy
  apply mul_le_mul_of_nonneg_left _ hβ
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := held i hi
  have h := refined_recorded_slice_frame_jump_le sigma m t b d₀ F noParent z i.1 i.2 h₁ h₂
  exact pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) h 2

/-- Independent frames on the two ends of a translated stencil strip.
The change of frame lies in the common interior. -/
def twoEndFrames (cut : ℕ) (left right : Thread SUtwo a n) (j : Fin (N+1)) : Thread SUtwo a n :=
  if j.val ≤ cut then left else right

private theorem stencil_ends_no_parent (S : Finset (Tile a n)) (s t w : ℕ) :
    ∀ e : Tile a n, (0,e) ∉ ((pinnedStencilStrip S s (s+w)) ∪
      (pinnedStencilStrip S t (t+w)) : Finset (PinnedLink N a n)) := by
  intro e h
  rw [Finset.mem_union,mem_pinned_stencil_strip,mem_pinned_stencil_strip] at h
  rcases h with h|h <;> exact Nat.not_lt_zero _ h.1.1

/-- Keep each end frame fixed across the one-step neighbourhood of
that end. No connecting time rail then contributes any action. -/
theorem two_end_frame_energy_zero (S : Finset (Tile a n)) {s t w : ℕ}
    (gap : s+w+2 ≤ t) (left right : Thread SUtwo a n) (β : ℝ) :
    let E := (pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w))
    endFrameJumpEnergy β E (twoEndFrames (N := N) (s+w+1) left right) = 0 := by
  intro E
  classical
  unfold endFrameJumpEnergy
  have noJump (i : Fin N × Tile a n) (hi : i ∈ endTemporalFaces E) :
      temporalFrameJump (twoEndFrames (s+w+1) left right) i.1 i.2 = 0 := by
    have faces : (i.1.castSucc,i.2) ∈ E ∨ (i.1.succ,i.2) ∈ E :=
      (Finset.mem_filter.mp hi).2
    simp only [E, Finset.mem_union,mem_pinned_stencil_strip,Fin.val_castSucc,Fin.val_succ] at faces
    have eq : (twoEndFrames (s+w+1) left right i.1.castSucc) =
        (twoEndFrames (s+w+1) left right i.1.succ) := by
      unfold twoEndFrames
      simp only [Fin.val_castSucc,Fin.val_succ]
      rcases faces with (ll|lr)|(rl|rr)
      · rw [if_pos (by omega),if_pos (by omega)]
      · rw [if_neg (by omega),if_neg (by omega)]
      · rw [if_pos (by omega),if_pos (by omega)]
      · rw [if_neg (by omega),if_neg (by omega)]
    simp only [temporalFrameJump,eq,returnChord,sub_self,norm_zero,add_zero]
  rw [Finset.sum_eq_zero (fun i hi => by rw [noJump i hi]; norm_num),mul_zero]

/-- The signed likelihood of the two independently framed ends is
exactly their action in the recorded end frames. The transition
between the frames carries zero relative likelihood charge. -/
theorem two_end_frame_action {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (gap : s+w+2 ≤ t)
    (left right : Thread SUtwo a n) (z : PairedHistory N a n) :
    let E := (pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w))
    let u := twoEndFrames (s+w+1) left right
    let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
    framedEndLogAction β E u z = pinnedContourLogAction β z₀.1 z₀.2 E := by
  intro E u z₀
  have zero : endFrameJumpEnergy β E u = 0 :=
    two_end_frame_energy_zero S gap left right β
  have h := framed_end_action_correction_le hβ E (stencil_ends_no_parent S s t w) u z
  change |framedEndLogAction β E u z - pinnedContourLogAction β z₀.1 z₀.2 E| ≤
    Real.sqrt (endFrameJumpEnergy β E u * endFrameNativeEnergy β E z₀) +
      Real.sqrt (endFrameJumpEnergy β E u * endFrameNativeEnergy β E (exchangeEnds E z₀)) +
      endFrameJumpEnergy β E u at h
  rw [zero,zero_mul,zero_mul,Real.sqrt_zero,zero_add,add_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- Data outside the exchanged ends, including the original vacuum
parents. A choice of end frames may depend on all these data. -/
abbrev EndFrameExterior (E : Finset (PinnedLink N a n)) :=
  WilsonSlicePair a n × ({v // ¬ wilsonShellInterior E v} → WilsonPairedLink)

private def exchangeFramedEndCoordinates (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (x : ShellInteriorField E) : ShellInteriorField E :=
  fun v =>
    let l := u v.1.1.succ v.1.2.1
    let r := u v.1.1.succ (forward a v.1.2.1 v.1.2.2)
    (l⁻¹*(x v).2*r,l*(x v).1*r⁻¹)

private theorem framed_end_join (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n)
    (x : ShellInteriorField E) (y : EndFrameExterior E) :
    exchangeFramedEnds E u (joinStationaryShell E (x,y)) =
      joinStationaryShell E (exchangeFramedEndCoordinates E u x,y) := by
  classical
  let z := joinStationaryShell E (x,y)
  let X := exchangeFramedEndCoordinates E u x
  let w := joinStationaryShell E (X,y)
  let c := Equiv.piEquivPiSubtypeProd (wilsonShellInterior E)
    (fun _ : WilsonFreeHistoryLink N a n => WilsonPairedLink)
  have link (I : ShellInteriorField E) (j : Fin N) (e : Tile a n) :
      (((joinStationaryShell E (I,y)).2 j).1 e,((joinStationaryShell E (I,y)).2 j).2 e) =
        c.symm (I,y.2) (j,e) := rfl
  change exchangeFramedEnds E u z = w
  apply Prod.ext
  · change pinnedStripRepaintPair (u 0) (pinnedStripRepaintPair ((u 0)⁻¹) y.1) = y.1
    rcases y.1 with ⟨p,q⟩
    simp [pinnedStripRepaintPair,repaint_split,mul_inv_cancel,repaint_one]
  · funext j
    have coord (e : Tile a n) :
        (((exchangeFramedEnds E u z).2 j).1 e,((exchangeFramedEnds E u z).2 j).2 e) =
          ((w.2 j).1 e,(w.2 j).2 e) := by
      have hx := link x j e
      have hw := link X j e
      change ((z.2 j).1 e,(z.2 j).2 e) = _ at hx
      change ((w.2 j).1 e,(w.2 j).2 e) = _ at hw
      rw [hw]
      by_cases h : wilsonShellInterior E (j,e)
      · simp only [c,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos h] at hx ⊢
        have hj : (j.succ,e) ∈ E := h
        apply Prod.ext
        · have p := congrArg Prod.snd hx
          simpa [exchangeFramedEnds,exchangeEnds,temporalFrameRepaint,pinnedStripRepaintPair,
            exchangePinnedHistory,Replica.exch,hj,Pi.inv_apply,repaint,X,exchangeFramedEndCoordinates,p]
        · have p := congrArg Prod.fst hx
          simpa [exchangeFramedEnds,exchangeEnds,temporalFrameRepaint,pinnedStripRepaintPair,
            exchangePinnedHistory,Replica.exch,hj,Pi.inv_apply,repaint,X,exchangeFramedEndCoordinates,p]
      · simp only [c,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg h] at hx ⊢
        rw [← hx]
        have hj : (j.succ,e) ∉ E := h
        apply Prod.ext
        · simp [exchangeFramedEnds,exchangeEnds,temporalFrameRepaint,pinnedStripRepaintPair,
            exchangePinnedHistory,Replica.exch,hj]
        · simp [exchangeFramedEnds,exchangeEnds,temporalFrameRepaint,pinnedStripRepaintPair,
            exchangePinnedHistory,Replica.exch,hj,Pi.inv_apply,repaint,mul_assoc]
    exact Prod.ext (funext fun e => congrArg Prod.fst (coord e))
      (funext fun e => congrArg Prod.snd (coord e))

/-- Select both end frames from the original held coordinates. These
are the same in the forward and in the exchanged history. -/
def exchangeSelectedFramedEnds (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    PairedHistory N a n :=
  exchangeFramedEnds E (U ((joinStationaryShell E).symm z).2) z

set_option maxHeartbeats 1000000 in
theorem exchange_selected_framed_ends_preserving {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (exchangeSelectedFramedEnds E U) base base := by
  intro ν ρ base
  classical
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let I := Measure.pi fun _ : {v // wilsonShellInterior E v} => θ
  let B := (ρ.prod ρ).prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior E v} => θ)
  let G (y : EndFrameExterior E) := exchangeFramedEndCoordinates E (U y)
  have gm : Measurable (fun z : EndFrameExterior E × ShellInteriorField E => G z.1 z.2) := by
    apply measurable_pi_lambda
    intro v
    have left : Measurable (fun y : EndFrameExterior E => U y v.1.1.succ v.1.2.1) :=
      (measurable_pi_apply v.1.2.1).comp ((measurable_pi_apply v.1.1.succ).comp Um)
    have right : Measurable (fun y : EndFrameExterior E => U y v.1.1.succ (forward a v.1.2.1 v.1.2.2)) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply v.1.1.succ).comp Um)
    have xl := ((measurable_pi_apply v).comp (measurable_snd :
      Measurable (Prod.snd : EndFrameExterior E × ShellInteriorField E → ShellInteriorField E))).fst
    have xr := ((measurable_pi_apply v).comp (measurable_snd :
      Measurable (Prod.snd : EndFrameExterior E × ShellInteriorField E → ShellInteriorField E))).snd
    exact (((left.comp measurable_fst).inv.mul xr).mul (right.comp measurable_fst)).prodMk
      (((left.comp measurable_fst).mul xl).mul (right.comp measurable_fst).inv)
  have one (y : EndFrameExterior E) : MeasurePreserving (G y) I I := by
    let f (v : {v // wilsonShellInterior E v}) (p : WilsonPairedLink) :=
      let l := U y v.1.1.succ v.1.2.1
      let r := U y v.1.1.succ (forward a v.1.2.1 v.1.2.2)
      (l⁻¹*p.2*r,l*p.1*r⁻¹)
    have localLaw (v : {v // wilsonShellInterior E v}) : MeasurePreserving (f v) θ θ := by
      let l := U y v.1.1.succ v.1.2.1
      let r := U y v.1.1.succ (forward a v.1.2.1 v.1.2.2)
      have first := Orient.conj_mp l⁻¹ r⁻¹
      have second := Orient.conj_mp l r
      simpa only [f,l,r,θ,Function.comp_def,inv_inv,Prod.map,Prod.fst_swap,Prod.snd_swap] using
        (first.prod second).comp
          (Measure.measurePreserving_swap (μ := SUtwo.probHaar) (ν := SUtwo.probHaar))
    exact measurePreserving_pi (fun _ => θ) (fun _ => θ) (f := f) localLaw
  have skew := (MeasurePreserving.id B).skew_product (g := G) (μc := I) (μd := I)
    gm (Eventually.of_forall fun y => (one y).map_eq)
  have s₁ := Measure.measurePreserving_swap (μ := I) (ν := B)
  have s₂ := Measure.measurePreserving_swap (μ := B) (ν := I)
  have join : MeasurePreserving (joinStationaryShell E) (I.prod B) base :=
    join_stationary_shell_preserving E (ρ.prod ρ)
  have fused := join.comp (s₂.comp (skew.comp (s₁.comp join.symm)))
  convert fused using 1
  funext z
  rcases (joinStationaryShell E).surjective z with ⟨⟨x,y⟩,rfl⟩
  simp only [Function.comp_def,exchangeSelectedFramedEnds,(joinStationaryShell E).symm_apply_apply,
    Prod.fst_swap,Prod.snd_swap,id_eq]
  exact framed_end_join E (U y) x y

theorem exchange_selected_framed_ends_involutive (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) :
    Function.Involutive (exchangeSelectedFramedEnds E U) := by
  intro z
  let y := ((joinStationaryShell E).symm z).2
  let u := U y
  have held : ((joinStationaryShell E).symm (exchangeFramedEnds E u z)).2 = y := by
    rcases (joinStationaryShell E).surjective z with ⟨⟨x,q⟩,rfl⟩
    rw [framed_end_join,(joinStationaryShell E).symm_apply_apply]
    simp only [y,(joinStationaryShell E).symm_apply_apply]
  change exchangeFramedEnds E (U ((joinStationaryShell E).symm (exchangeFramedEnds E u z)).2)
    (exchangeFramedEnds E u z) = z
  rw [held]
  exact exchange_framed_ends_involutive E u z

/-- A frame chosen from the fixed exterior has the same exact
likelihood tilt as a prescribed frame. -/
theorem selected_framed_ends_exchange_map {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A (z : PairedHistory N a n) := framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z
    μ.map (exchangeSelectedFramedEnds E U) =
      μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A z))) :=
  stationary_involution_exchange_map hβ _ _
    (exchange_selected_framed_ends_preserving hβ E U Um)
    (exchange_selected_framed_ends_involutive E U)
    (fun z => framed_end_density hβ E noParent (U ((joinStationaryShell E).symm z).2) z)

/-- The selected signed action is bounded and measurable at each
finite cutoff. This bound is for integrability; thermal estimates
control its mean uniformly on the local end geometry. -/
theorem selected_framed_end_action_bm {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U) :
    BM (fun z : PairedHistory N a n => framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z) := by
  let T := exchangeSelectedFramedEnds E U
  let A (z : PairedHistory N a n) :=
    framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  have m : Measurable T := (exchange_selected_framed_ends_preserving hβ E U Um).measurable
  have dM : Measurable d := (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1
  have log (z : PairedHistory N a n) : Real.log (d z/d (T z)) = A z := by
    have h := framed_end_density hβ E noParent (U ((joinStationaryShell E).symm z).2) z
    change d (T z) = Real.exp (-A z)*d z at h
    have hp : 0 < d z := pinned_direct_history_density_pos hβ z.1 z.2
    rw [h,Real.exp_neg,inv_mul_eq_div,div_div_eq_mul_div,mul_div_cancel_left₀ _ hp.ne',
      Real.log_exp]
  obtain ⟨K,cap⟩ := framed_end_action_bounded hβ E
  refine ⟨?_,K,fun z => cap _ z⟩
  have hm : Measurable (fun z => Real.log (d z/d (T z))) :=
    (dM.div (dM.comp m)).log
  rwa [funext log] at hm

/-- End frames selected from the fixed source and its unexchanged
coordinates act on the same original law and carry the localized
signed charge. -/
theorem selected_framed_end_odd_read_square {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ E)
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U)
    {F : PairedHistory N a n → ℝ} (Fb : BM F)
    (odd : ∀ z, F (exchangeSelectedFramedEnds E U z) = -F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := fun z => framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z
    (∫ z,F z ∂μ)^2 ≤ (∫ z,A z ∂μ)*(∫ z,(F z)^2 ∂μ) :=
  stationary_odd_read_square hβ _ _
    (exchange_selected_framed_ends_preserving hβ E U Um)
    (fun z => framed_end_density hβ E noParent (U ((joinStationaryShell E).symm z).2) z)
    (let ⟨B,hB⟩ := framed_end_action_bounded hβ E; ⟨B,fun z => hB _ z⟩)
    Fb odd

theorem interaction_times_close (i : PinnedInteraction N a n)
    {v w : PinnedLink N a n} (hv : v ∈ pinnedInteractionSupport i)
    (hw : w ∈ pinnedInteractionSupport i) : v.1.val ≤ w.1.val+1 := by
  classical
  rcases i with i|⟨j,e|f|f⟩
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hw
    exact Nat.le_succ _
  · simp only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with h|h <;>
      simp only [h,Fin.val_castSucc,Fin.val_succ] <;> omega
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hw
    exact Nat.le_succ _
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hw
    exact Nat.le_succ _

private theorem contour_action_agrees_on_support (β : ℝ) (E : Finset (PinnedLink N a n))
    (x y : PairedHistory N a n)
    (agree : ∀ i ∈ pinnedCutInteractions E, ∀ v ∈ pinnedInteractionSupport i,
      pinnedHistoryLink x.1 x.2 v = pinnedHistoryLink y.1 y.2 v) :
    pinnedContourLogAction β x.1 x.2 E = pinnedContourLogAction β y.1 y.2 E := by
  unfold pinnedContourLogAction
  apply Finset.sum_congr rfl
  intro i hi
  unfold pinnedInteractionLogCharge
  rw [pinnedPairFactor_congr_history β x.1 y.1 x.2 y.2 i _ (agree i hi),
    pinnedPairFactor_congr_history β x.1 y.1 x.2 y.2 i _ (agree i hi)]

set_option maxHeartbeats 650000 in
/-- The end actions add when no interaction straddles both masks.
This uses the original likelihood, including spatial half-weights. -/
theorem pinned_end_actions_add {β : ℝ} (hβ : 0 ≤ β)
    (L R : Finset (PinnedLink N a n)) (z : PairedHistory N a n)
    (dis : Disjoint L R) (apart : Disjoint (pinnedCutInteractions R) (pinnedCutInteractions L))
    (safeL : Disjoint L (pinnedDisagreement N z.1))
    (safeR : Disjoint R (pinnedDisagreement N z.1)) :
    pinnedContourLogAction β z.1 z.2 (L ∪ R) =
      pinnedContourLogAction β z.1 z.2 L + pinnedContourLogAction β z.1 z.2 R := by
  have exchange :
      exchangePinnedHistory (L ∪ R) z.2 =
      exchangePinnedHistory R (exchangePinnedHistory L z.2) := by
    funext j
    apply Prod.ext <;> funext e <;>
      by_cases hL : (j.succ,e) ∈ L <;> by_cases hR : (j.succ,e) ∈ R <;>
      first | exact (Finset.disjoint_left.mp dis hL hR).elim |
        simp [exchangePinnedHistory,Replica.exch,Finset.mem_union,hL,hR]
  let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) z.1
  let AL := pinnedContourLogAction β z.1 z.2 L
  let AR := pinnedContourLogAction β z.1 z.2 R
  let AE := pinnedContourLogAction β z.1 z.2 (L ∪ R)
  have eqL : d (exchangePinnedHistory L z.2) = Real.exp (-AL)*d z.2 :=
    pinned_contour_log_density hβ z.1 z.2 L safeL
  have eqR : d (exchangePinnedHistory R (exchangePinnedHistory L z.2)) =
      Real.exp (-AR)*d (exchangePinnedHistory L z.2) := by
    have h := pinned_contour_log_density hβ z.1 (exchangePinnedHistory L z.2) R safeR
    rwa [pinned_contour_log_action_other_exchange β z.1 z.2 R L safeL apart] at h
  have eqE : d (exchangePinnedHistory (L ∪ R) z.2) = Real.exp (-AE)*d z.2 :=
    pinned_contour_log_density hβ z.1 z.2 _ (Finset.disjoint_union_left.mpr ⟨safeL,safeR⟩)
  rw [exchange,eqR,eqL,← mul_assoc,← Real.exp_add] at eqE
  have e := Real.exp_injective
    (mul_right_cancel₀ (pinned_direct_history_density_pos hβ z.1 z.2).ne' eqE)
  change AE = AL+AR
  linarith only [e]

/-- In the independent end frames, each signed end action uses
only its own frame and its incident original interactions. -/
theorem two_framed_end_actions_split {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (gap : s+w+2 ≤ t)
    (left right : Thread SUtwo a n) (z : PairedHistory N a n) :
    let L := pinnedStencilStrip S s (s+w)
    let R := pinnedStencilStrip S t (t+w)
    let u := twoEndFrames (s+w+1) left right
    let zL := temporalFrameRepaint (fun _ => left⁻¹) z
    let zR := temporalFrameRepaint (fun _ => right⁻¹) z
    framedEndLogAction β (L ∪ R) u z =
      pinnedContourLogAction β zL.1 zL.2 L + pinnedContourLogAction β zR.1 zR.2 R := by
  intro L R u zL zR
  classical
  let z₀ := temporalFrameRepaint (fun j => (u j)⁻¹) z
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    rintro ⟨v,e⟩ hv hw
    have l := (mem_pinned_stencil_strip.mp hv).1.2
    have r := (mem_pinned_stencil_strip.mp hw).1.1
    omega
  have apart : Disjoint (pinnedCutInteractions R) (pinnedCutInteractions L) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨v,hv,hr⟩ := (Finset.mem_filter.mp hi).2.1
    obtain ⟨u,hu,hl⟩ := (Finset.mem_filter.mp hj).2.1
    have r := (mem_pinned_stencil_strip.mp hr).1.1
    have l := (mem_pinned_stencil_strip.mp hl).1.2
    have t := interaction_times_close i hv hu
    omega
  have safe : Disjoint (L ∪ R) (pinnedDisagreement N z₀.1) :=
    end_safe _ (stencil_ends_no_parent S s t w) _
  obtain ⟨sl,sr⟩ := Finset.disjoint_union_left.mp safe
  have agree (i : Fin (N+1)) (e : Tile a n) (f g : Fin (N+1) → Thread SUtwo a n)
      (eq : f i = g i) :
      pinnedHistoryLink (temporalFrameRepaint f z).1 (temporalFrameRepaint f z).2 (i,e) =
        pinnedHistoryLink (temporalFrameRepaint g z).1 (temporalFrameRepaint g z).2 (i,e) := by
    unfold pinnedHistoryLink
    rw [temporal_frame_repaint_at_slice,temporal_frame_repaint_at_slice,eq]
  have lEq : pinnedContourLogAction β z₀.1 z₀.2 L = pinnedContourLogAction β zL.1 zL.2 L := by
    apply contour_action_agrees_on_support β L z₀ zL
    intro i hi
    rintro ⟨v,e⟩ hv
    obtain ⟨b,hb,hL⟩ := (Finset.mem_filter.mp hi).2.1
    have ht := interaction_times_close i hv hb
    change v.val ≤ b.1.val+1 at ht
    have bl := (mem_pinned_stencil_strip.mp hL).1.2
    apply agree
    change (twoEndFrames (s+w+1) left right v)⁻¹ = left⁻¹
    rw [twoEndFrames,if_pos (by omega)]
  have rEq : pinnedContourLogAction β z₀.1 z₀.2 R = pinnedContourLogAction β zR.1 zR.2 R := by
    apply contour_action_agrees_on_support β R z₀ zR
    intro i hi
    rintro ⟨v,e⟩ hv
    obtain ⟨b,hb,hR⟩ := (Finset.mem_filter.mp hi).2.1
    have ht := interaction_times_close i hb hv
    change b.1.val ≤ v.val+1 at ht
    have br := (mem_pinned_stencil_strip.mp hR).1.1
    apply agree
    change (twoEndFrames (s+w+1) left right v)⁻¹ = right⁻¹
    rw [twoEndFrames,if_neg (by omega)]
  change framedEndLogAction β (L ∪ R) u z = _
  rw [two_end_frame_action hβ S gap left right z,
    pinned_end_actions_add hβ L R z₀ dis apart sl sr,lEq,rEq]

set_option maxHeartbeats 950000 in
/-- The actual anchored strip uses one variance and independently
matched frames at the ends. Gauge-invariant reads retain the same
sign through the swap in either end frame. -/
theorem wilson_stationary_two_framed_ends_square {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (gap : s+w+2 ≤ t)
    (anchor : Fin N) (anchorLeft : s < anchor.succ.val) (anchorRight : anchor.succ.val ≤ s+w)
    (J : Finset (Fin N)) (interior : ∀ j ∈ J, s+w < j.succ.val ∧ j.succ.val ≤ t)
    (left right : EndFrameExterior
      ((pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w)) :
        Finset (PinnedLink N a n)) → Thread SUtwo a n)
    (lm : Measurable left) (rm : Measurable right)
    {f : Leaf SUtwo a n → ℝ} (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gaugeInv : ∀ (v : Thread SUtwo a n) X, f (repaint a X v) = f X) :
    let F := fun W : PairedHistory N a n =>
      (f (W.2 anchor).1-f (W.2 anchor).2)*(∑ j ∈ J, (f (W.2 j).1-f (W.2 j).2))
    let E := (pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w))
    let A := fun z : PairedHistory N a n =>
      let y := ((joinStationaryShell E).symm z).2
      let zL := temporalFrameRepaint (fun _ => (left y)⁻¹) z
      let zR := temporalFrameRepaint (fun _ => (right y)⁻¹) z
      pinnedContourLogAction β zL.1 zL.2 (pinnedStencilStrip S s (s+w)) +
        pinnedContourLogAction β zR.1 zR.2 (pinnedStencilStrip S t (t+w))
    let μ := wilsonStationaryPairPathLaw β N
    (∫ W,F W ∂μ)^2 ≤ (∫ W,A W ∂μ)*(∫ W,(F W)^2 ∂μ) := by
  intro F E A μ
  classical
  let U := fun y : EndFrameExterior E => twoEndFrames (N := N) (s+w+1) (left y) (right y)
  let read (j : Fin N) (z : PairedHistory N a n) := f (z.2 j).1-f (z.2 j).2
  have readb (j : Fin N) : BM (read j) :=
    (Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd).fst).sub
      (Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd).snd)
  have sumB (I : Finset (Fin N)) : BM (fun z => ∑ j ∈ I,read j z) := by
    induction I using Finset.induction_on with
    | empty => simpa using (BM.const (X := PairedHistory N a n) 0)
    | @insert j I hj ih =>
      simp only [Finset.sum_insert hj]
      simpa only [zero_sub,sub_neg_eq_add] using (readb j).sub ((BM.const 0).sub ih)
  have Fb : BM F := (readb anchor).mul (sumB J)
  have fold (z : PairedHistory N a n) (v : Fin (N+1) → Thread SUtwo a n) :
      F (temporalFrameRepaint v z) = F z := by
    unfold F temporalFrameRepaint pinnedStripRepaintPair
    simp_rw [gaugeInv]
  have safe (z : PairedHistory N a n) : Disjoint E (pinnedDisagreement N z.1) :=
    end_safe E (stencil_ends_no_parent S s t w) z.1
  have odd₀ (z : PairedHistory N a n) : F (exchangeEnds E z) = -F z := by
    have on (e : Tile a n) (he : e ∈ S) : (anchor.succ,e) ∈ E :=
      Finset.mem_union_left _ (mem_pinned_stencil_strip.mpr ⟨⟨anchorLeft,anchorRight⟩,he⟩)
    have flip : read anchor (exchangeEnds E z) = -read anchor z :=
      pinnedSliceRead_exchange z.1 z.2 E (safe z) anchor.succ S on f localRead
    have keep (j : Fin N) (hj : j ∈ J) : read j (exchangeEnds E z) = read j z := by
      obtain ⟨lo,hi⟩ := interior j hj
      have same (e : Tile a n) (he : e ∈ S) : (j.succ,e) ∉ E := by
        intro hit
        rw [Finset.mem_union,mem_pinned_stencil_strip,mem_pinned_stencil_strip] at hit
        rcases hit with h|h
        · exact (not_le_of_gt lo) h.1.2
        · exact (not_lt_of_ge hi) h.1.1
      have link (e : Tile a n) (he : e ∈ S) :
          ((exchangeEnds E z).2 j).1 e = (z.2 j).1 e ∧
          ((exchangeEnds E z).2 j).2 e = (z.2 j).2 e := by
        simp [exchangeEnds,exchangePinnedHistory,Replica.exch,same e he]
      unfold read
      rw [localRead _ _ (fun e he => (link e he).1),localRead _ _ (fun e he => (link e he).2)]
    have sumEq : (∑ j ∈ J,read j (exchangeEnds E z)) = ∑ j ∈ J,read j z :=
      Finset.sum_congr rfl keep
    change read anchor (exchangeEnds E z) * (∑ j ∈ J,read j (exchangeEnds E z)) = -F z
    rw [flip,sumEq,neg_mul]
  have Um : Measurable U := by
    apply measurable_pi_lambda
    intro j
    change Measurable (fun y => if j.val ≤ s+w+1 then left y else right y)
    split_ifs
    · exact lm
    · exact rm
  have odd (z : PairedHistory N a n) : F (exchangeSelectedFramedEnds E U z) = -F z := by
    unfold exchangeSelectedFramedEnds exchangeFramedEnds
    rw [fold,odd₀,fold]
  have paid := selected_framed_end_odd_read_square hβ E (stencil_ends_no_parent S s t w) U Um Fb odd
  have eq (z : PairedHistory N a n) :
      framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z = A z :=
    two_framed_end_actions_split hβ S gap (left _) (right _) z
  change _ ≤ (∫ z,framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z ∂μ)*_ at paid
  simpa only [eq] using paid


/-- Read a local return forest from the unexchanged data of the two
ends. Only the parent occurrences used by the frame are read. -/
def endForestFrame {E H : Finset (PinnedLink N a n)}
    (F : HeldShellForest H) (outside : Disjoint F.frameSupport E) (y : EndFrameExterior E) :
    Thread SUtwo a n :=
  F.onFrameSupport.frame (fun v => y.2 ⟨v.1,Finset.disjoint_left.mp outside v.2⟩)

theorem end_forest_frame_measurable {E H : Finset (PinnedLink N a n)}
    (F : HeldShellForest H) (outside : Disjoint F.frameSupport E) :
    Measurable (endForestFrame F outside) :=
  (F.onFrameSupport.continuous_frame.measurable).comp
    (measurable_pi_lambda _ (fun v => (measurable_pi_apply
      (⟨v.1,Finset.disjoint_left.mp outside v.2⟩ : {v // ¬ wilsonShellInterior E v})).comp
        measurable_snd))

theorem end_forest_frame_eq_native {E H : Finset (PinnedLink N a n)}
    (F : HeldShellForest H) (outside : Disjoint F.frameSupport E) (z : PairedHistory N a n) :
    endForestFrame F outside ((joinStationaryShell E).symm z).2 =
      F.frame ((joinStationaryShell H).symm z).1 := by
  unfold endForestFrame
  rw [← F.frame_on_support_eq z]
  congr 1

theorem pinned_contour_action_complement (β : ℝ)
    (R : Finset (PinnedLink N a n)) (z : PairedHistory N a n) :
    pinnedContourLogAction β z.1 z.2 Rᶜ = pinnedContourLogAction β z.1 z.2 R := by
  classical
  have cut : pinnedCutInteractions Rᶜ = pinnedCutInteractions R := by
    ext i
    simp only [pinnedCutInteractions,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_compl,not_not, and_comm]
  have flip : Foundations.Spectral.ReplicaCluster.flip Rᶜ (fun _ => false) =
      fun v => !Foundations.Spectral.ReplicaCluster.flip R (fun _ => false) v := by
    funext v
    by_cases hv : v ∈ R <;> simp [Foundations.Spectral.ReplicaCluster.flip,Finset.mem_compl,hv]
  unfold pinnedContourLogAction
  rw [cut]
  apply Finset.sum_congr rfl
  intro i _
  unfold pinnedInteractionLogCharge pinnedPairFactor
  rw [flip]
  simp only [Bool.not_not,mul_comm]

set_option maxHeartbeats 950000 in
/-- Pay the whole signed strip using the established native
held-return bills for the two ends. Each bill is evaluated on the
original stationary Wilson law. -/
theorem wilson_stationary_two_end_forest_bill {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (gap : s+w+2 ≤ t)
    (anchor : Fin N) (anchorLeft : s < anchor.succ.val) (anchorRight : anchor.succ.val ≤ s+w)
    (J : Finset (Fin N)) (interior : ∀ j ∈ J, s+w < j.succ.val ∧ j.succ.val ≤ t)
    {f : Leaf SUtwo a n → ℝ} (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gaugeInv : ∀ (v : Thread SUtwo a n) X, f (repaint a X v) = f X) :
    let L : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
    let R : Finset (PinnedLink N a n) := pinnedStencilStrip S t (t+w)
    let E := L ∪ R
    ∀ (FL : HeldShellForest Lᶜ) (FR : HeldShellForest Rᶜ),
      Disjoint FL.frameSupport E → Disjoint FR.frameSupport E →
      let F := fun W : PairedHistory N a n =>
        (f (W.2 anchor).1-f (W.2 anchor).2)*(∑ j ∈ J, (f (W.2 j).1-f (W.2 j).2))
      let μ := wilsonStationaryPairPathLaw β N
      (∫ W,F W ∂μ)^2 ≤
        (nativeHeldCutActionBill β μ Lᶜ FL (fun _ => 1) +
          nativeHeldCutActionBill β μ Rᶜ FR (fun _ => 1))*(∫ W,(F W)^2 ∂μ) := by
  intro L R E FL FR hL hR F μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let AL := selectedShellLogAction β Lᶜ FL.frame
  let AR := selectedShellLogAction β Rᶜ FR.frame
  have lB : BM AL := selected_shell_log_action_bm hβ _ _ FL.continuous_frame.measurable
  have rB : BM AR := selected_shell_log_action_bm hβ _ _ FR.continuous_frame.measurable
  have absB {g : PairedHistory N a n → ℝ} (gb : BM g) : BM (fun z => |g z|) := by
    obtain ⟨C,cap⟩ := gb.2
    exact ⟨gb.1.abs,C,fun z => by simpa only [abs_abs] using cap z⟩
  have lPay : (∫ z,AL z ∂μ) ≤ nativeHeldCutActionBill β μ Lᶜ FL (fun _ => 1) :=
    (integral_mono lB.int (absB lB).int (fun z => le_abs_self (AL z))).trans
      (by
        have h := native_held_cut_action_mean hβ μ Lᶜ FL (fun _ => 1) (BM.const 1) (fun _ => zero_le_one)
        simpa only [one_mul] using h)
  have rPay : (∫ z,AR z ∂μ) ≤ nativeHeldCutActionBill β μ Rᶜ FR (fun _ => 1) :=
    (integral_mono rB.int (absB rB).int (fun z => le_abs_self (AR z))).trans
      (by
        have h := native_held_cut_action_mean hβ μ Rᶜ FR (fun _ => 1) (BM.const 1) (fun _ => zero_le_one)
        simpa only [one_mul] using h)
  have split (H : Finset (PinnedLink N a n)) (G : HeldShellForest Hᶜ)
      (away : Disjoint G.frameSupport E) (z : PairedHistory N a n) :
      let zH := temporalFrameRepaint (fun _ => (endForestFrame G away ((joinStationaryShell E).symm z).2)⁻¹) z
      pinnedContourLogAction β zH.1 zH.2 H = selectedShellLogAction β Hᶜ G.frame z := by
    intro zH
    have eq := end_forest_frame_eq_native G away z
    dsimp only [zH,selectedShellLogAction]
    rw [eq]
    exact (pinned_contour_action_complement β H _).symm
  have h := wilson_stationary_two_framed_ends_square hβ S gap anchor anchorLeft anchorRight J
    interior (endForestFrame FL hL) (endForestFrame FR hR)
    (end_forest_frame_measurable FL hL) (end_forest_frame_measurable FR hR) fb localRead gaugeInv
  let lAction (z : PairedHistory N a n) :=
    let q := temporalFrameRepaint (fun _ => (endForestFrame FL hL ((joinStationaryShell E).symm z).2)⁻¹) z
    pinnedContourLogAction β q.1 q.2 L
  let rAction (z : PairedHistory N a n) :=
    let q := temporalFrameRepaint (fun _ => (endForestFrame FR hR ((joinStationaryShell E).symm z).2)⁻¹) z
    pinnedContourLogAction β q.1 q.2 R
  have leq : lAction = AL := funext (split L FL hL)
  have req : rAction = AR := funext (split R FR hR)
  change (∫ z,F z ∂μ)^2 ≤ (∫ z,lAction z+rAction z ∂μ) * (∫ z,(F z)^2 ∂μ) at h
  rw [leq,req,integral_add lB.int rB.int] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add lPay rPay)
    (integral_nonneg (fun z => sq_nonneg (F z))))

/-- Each end uses its own local forest. Its parent reads lie outside
both exchanged masks, by the one-step span of a native interaction. -/
theorem two_end_forests_exist (hN : 0 < N) (S : Finset (Tile a n)) {s t w : ℕ}
    (gap : s+w+2 ≤ t) :
    let L : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
    let R : Finset (PinnedLink N a n) := pinnedStencilStrip S t (t+w)
    ∃ (FL : HeldShellForest Lᶜ) (FR : HeldShellForest Rᶜ),
      Disjoint FL.frameSupport (L ∪ R) ∧ Disjoint FR.frameSupport (L ∪ R) := by
  intro L R
  classical
  obtain ⟨FL,lParents,_⟩ := held_shell_forest_exists Lᶜ hN
  obtain ⟨FR,rParents,_⟩ := held_shell_forest_exists Rᶜ hN
  have support {H : Finset (PinnedLink N a n)} (G : HeldShellForest H)
      (hp : ∀ v, G.depth v ≠ 0 → ((G.link v).1.succ,(G.link v).2) ∈ pinnedHeldCollar H) :
      G.frameSupport ⊆ pinnedHeldCollar H := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact hp j (Finset.mem_filter.mp hj).2
  have leftSide (v : PinnedLink N a n) (hv : v ∈ pinnedHeldCollar Lᶜ) :
      v ∉ L ∧ v ∉ R := by
    obtain ⟨hit,out⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,hi,hs⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨b,hb,hbl⟩ := (Finset.mem_filter.mp hi).2.2
    have bl : b ∈ L := by simpa only [Finset.mem_compl,not_not] using hbl
    refine ⟨Finset.mem_compl.mp out,fun vr => ?_⟩
    have h1 := (mem_pinned_stencil_strip.mp bl).1.2
    have h2 := (mem_pinned_stencil_strip.mp vr).1.1
    have close := interaction_times_close i hs hb
    omega
  have rightSide (v : PinnedLink N a n) (hv : v ∈ pinnedHeldCollar Rᶜ) :
      v ∉ L ∧ v ∉ R := by
    obtain ⟨hit,out⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,hi,hs⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨b,hb,hbr⟩ := (Finset.mem_filter.mp hi).2.2
    have br : b ∈ R := by simpa only [Finset.mem_compl,not_not] using hbr
    refine ⟨fun vl => ?_,Finset.mem_compl.mp out⟩
    have h1 := (mem_pinned_stencil_strip.mp vl).1.2
    have h2 := (mem_pinned_stencil_strip.mp br).1.1
    have close := interaction_times_close i hb hs
    omega
  refine ⟨FL,FR,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · intro v hv hw
    obtain ⟨hL,hR⟩ := leftSide v (support FL lParents hv)
    exact (Finset.mem_union.mp hw).elim hL hR
  · intro v hv hw
    obtain ⟨hL,hR⟩ := rightSide v (support FR rParents hv)
    exact (Finset.mem_union.mp hw).elim hL hR

end

end Foundations.Substitutions.WilsonTick
