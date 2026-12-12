import YM.RG.PathActions
import Foundations.Spectral.PhysicalTimeDecay
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Continuity of the actual transported Wilson row. As for the
substitution Cauchy field, finite reads are continuous and one
summable majorant controls the whole field on all configurations. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.RG Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

variable {G : Gauge} {n : Side}

/-- The common domain of the transported field at every lattice
cutoff. The slots are the actual Wilson path and plaquette reads. -/
def wilsonCoverRow (R : PathData G) (p : PlaqAxes) (U : CoverConfig G) : G.Color :=
  ∑' i, (R.row p i).1 • (R.row p i).2.eval U

theorem wilson_cover_row_continuous (R : PathData G) (p : PlaqAxes)
    {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) :
    Continuous (wilsonCoverRow R p) := by
  obtain ⟨_, hb, _⟩ := H.rows p
  unfold wilsonCoverRow
  refine continuous_tsum (u := fun i => (|(R.row p i).1| *
    Real.exp (σ * (R.row p i).2.length)) * 2) ?_ (hb.mul_right 2) ?_
  · intro i
    exact (Slot.cont (G := G) (R.row p i).2).const_smul (R.row p i).1
  · intro i U
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul _ (Slot.eval_norm _ _) (norm_nonneg _) (by positivity)
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg H.width.le (by positivity)))

theorem wilson_row_on_cover (R : PathData G) (p : Face (Per n)) (U : Config G n) :
    R.ell U p = wilsonCoverRow R p.2 (expandAt p.1 U) := rfl

theorem wilson_row_continuous (R : PathData G) (p : Face (Per n)) {c : Clip} {σ C Λ : ℝ}
    (H : R.Bounds c σ C Λ) :
    Continuous (fun U : Config G n => R.ell U p) :=
  (wilson_cover_row_continuous R p.2 H).comp (by unfold expandAt; fun_prop)

private theorem wilson_slot_on_gauge (s : Slot) (t : Cover → G.El) (U : CoverConfig G) :
    s.eval (gauge t U) = G.adjoint (t 0) (s.eval U) := by
  unfold Slot.eval
  rw [travel_gauge, face_gauge, G.curvature_conjugate]
  change G.adjoint (t 0 * travel U 0 s.walk * (t s.offset)⁻¹)
      (G.adjoint (t s.offset) (G.curvature (faceValue U (s.offset, s.plaq)))) = _
  rw [← G.adjoint_mul]
  simp only [mul_assoc, inv_mul_cancel, mul_one, G.adjoint_mul]

/-- The full limiting field changes frame only at the base vertex.
Its norm therefore defines a continuous physical scalar. -/
theorem wilson_cover_row_gauge (R : PathData G) (p : PlaqAxes)
    (t : Cover → G.El) (U : CoverConfig G) {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) :
    wilsonCoverRow R p (gauge t U) = G.adjoint (t 0) (wilsonCoverRow R p U) := by
  obtain ⟨_,hb,_⟩ := H.rows p
  let S := fun i => (R.row p i).1 • (R.row p i).2.eval U
  have hs : Summable S := by
    apply (hb.mul_right 2).of_norm_bounded
    intro i
    change ‖(R.row p i).1 • (R.row p i).2.eval U‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul _ (Slot.eval_norm _ _) (norm_nonneg _) (by positivity)
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg H.width.le (by positivity)))
  let A := (G.adjoint (t 0)).toContinuousLinearMap
  change wilsonCoverRow R p (gauge t U) = A (∑' i, S i)
  rw [A.map_tsum hs]
  unfold wilsonCoverRow
  apply tsum_congr
  intro i
  rw [wilson_slot_on_gauge]
  change _ = A ((R.row p i).1 • (R.row p i).2.eval U)
  rw [map_smul]
  rfl

theorem wilson_cover_row_norm_gauge (R : PathData G) (p : PlaqAxes)
    {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) :
    GaugeInvariant (fun U : CoverConfig G => ‖wilsonCoverRow R p U‖) := by
  intro t U
  change ‖wilsonCoverRow R p (gauge t U)‖ = ‖wilsonCoverRow R p U‖
  rw [wilson_cover_row_gauge R p t U H, G.norm_adjoint]

/-- Physical configurations on the common cover are identified by
vertex gauge at every site. -/
def wilsonCoverGaugeSetoid (G : Gauge) : Setoid (CoverConfig G) where
  r U V := ∃ t : Cover → G.El, gauge t U = V
  iseqv := by
    have action (t s : Cover → G.El) (U : CoverConfig G) :
        gauge t (gauge s U) = gauge (t * s) U := by
      funext e
      simp [Lattice.gauge, mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · intro U
      refine ⟨1, ?_⟩
      funext e
      simp [Lattice.gauge]
    · rintro U V ⟨t, rfl⟩
      refine ⟨t⁻¹, ?_⟩
      rw [action, inv_mul_cancel]
      funext e
      simp [Lattice.gauge]
    · rintro U V W ⟨s, rfl⟩ ⟨t, ht⟩
      exact ⟨t * s, (action t s U).symm.trans ht⟩

abbrev WilsonCoverGaugeField (G : Gauge) := Quotient (wilsonCoverGaugeSetoid G)

/-- The transported norm descends to the physical gauge quotient of
the common cover, as the Pisot norm descends from indexed records. -/
def wilsonCoverCurvatureNorm (R : PathData G) (p : PlaqAxes)
    {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) : WilsonCoverGaugeField G → ℝ :=
  Quotient.lift (fun U => ‖wilsonCoverRow R p U‖) (by
    rintro U V ⟨t, ht⟩
    rw [← ht]
    exact (wilson_cover_row_norm_gauge R p H t U).symm)

theorem wilson_cover_curvature_norm_continuous (R : PathData G) (p : PlaqAxes)
    {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) :
    Continuous (wilsonCoverCurvatureNorm R p H) := by
  apply (isQuotientMap_quotient_mk' (s := wilsonCoverGaugeSetoid G)).continuous_iff.mpr
  exact (wilson_cover_row_continuous R p H).norm

/-- Convergence of the lifted link records on the common cover implies
convergence of the full Wilson row, even as the periods vary. -/
theorem wilson_row_tendsto_on_cover {J : Type*} (l : Filter J)
    (R : PathData G) (p : PlaqAxes) {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ)
    (period : J → Side) (U : ∀ j, Config G (period j)) (base : ∀ j, Site (period j))
    (V : CoverConfig G)
    (localLimit : Tendsto (fun j => expandAt (base j) (U j)) l (𝓝 V)) :
    Tendsto (fun j => R.ell (U j) (base j, p)) l (𝓝 (wilsonCoverRow R p V)) :=
  (wilson_cover_row_continuous R p H).continuousAt.tendsto.comp localLimit

private theorem slot_visits_bound (x : Cover) (w : Walk) {y : Cover}
    (hy : y ∈ visits x w) (j : Axis) :
    |y j - x j| ≤ (w.length : ℤ) := by
  induction w generalizing x with
  | nil =>
      simp [visits] at hy
      subst y
      simp
  | cons d w ih =>
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp; positivity
      have hd : |(d.vec : Cover) j| ≤ (1 : ℤ) := by
        rcases d with ⟨i, h⟩
        cases h <;> by_cases e : j = i <;> simp [Step.vec, step_apply, e]
      have hw := ih (x := x + d.vec) hy'
      change |y j - (x j + (d.vec : Cover) j)| ≤ _ at hw
      have hadd := abs_add_le (y j - (x j + (d.vec : Cover) j)) ((d.vec : Cover) j)
      rw [show y j - (x j + (d.vec : Cover) j) + (d.vec : Cover) j = y j - x j by ring] at hadd
      simp only [List.length_cons, Nat.cast_succ]
      omega

private theorem stop_mem_visits (x : Cover) (w : Walk) : stop x w ∈ visits x w := by
  induction w generalizing x with
  | nil => simp [stop, visits]
  | cons d w ih => exact List.mem_cons_of_mem _ (ih (x + d.vec))

/-- Both endpoints of every link read by a slot fit in the cover box
of radius equal to the path length plus its plaquette. -/
theorem wilson_slot_stencil_bound (s : Slot) {x : Cover} (hx : x ∈ s.stencil) (j : Axis) :
    |x j| ≤ (s.length : ℤ) := by
  have h : |s.offset j| ≤ (s.walk.length : ℤ) := by
    simpa [Slot.offset] using slot_visits_bound 0 s.walk (stop_mem_visits 0 s.walk) j
  unfold Slot.stencil at hx
  rcases Finset.mem_union.mp hx with hx | hx
  · have hh := slot_visits_bound 0 s.walk (List.mem_toFinset.mp hx) j
    have le : (s.walk.length : ℤ) ≤ (s.length : ℤ) := by simp [Slot.length]
    exact (by simpa using hh : |x j| ≤ (s.walk.length : ℤ)).trans le
  · have hh := slot_visits_bound s.offset (square s.plaq.val.1 s.plaq.val.2)
      (List.mem_toFinset.mp hx) j
    have he := abs_add_le (x j - s.offset j) (s.offset j)
    rw [sub_add_cancel] at he
    simp only [square, List.length_cons, List.length_nil] at hh
    simp only [Slot.length, Nat.cast_add]
    omega

/-- The weighted path norm controls the contribution of all slots
extending beyond a specified radius, uniformly in the period. -/
theorem wilson_row_window_bound (R : PathData G) (p : Face (Per n)) {c : Clip} {σ C Λ : ℝ}
    (H : R.Bounds c σ C Λ) (r : ℕ) (U V : Config G n)
    (agree : Agrees {x : Cover | ∀ j, |x j| ≤ (r : ℤ)}
      (expandAt p.1 U) (expandAt p.1 V)) :
    ‖R.ell U p - R.ell V p‖ ≤ 4 * C * Real.exp (-σ * (r : ℝ)) := by
  let weight := fun i => |(R.row p.2 i).1| * Real.exp (σ * (R.row p.2 i).2.length)
  let E := Real.exp (-σ * (r : ℝ))
  have hW : SumBudget weight C := H.rows p.2
  have hmajor : ∀ i, ‖R.ellTerms p i U - R.ellTerms p i V‖ ≤ (4 * E) * weight i := by
    intro i
    let s := (R.row p.2 i).2
    let k := (R.row p.2 i).1
    by_cases hs : s.length ≤ r
    · have eq : s.atSite U p.1 = s.atSite V p.1 := by
        apply s.covered _ _
        intro e h1 h2
        have hx {x : Cover} (hm : x ∈ s.stencil) : ∀ j, |x j| ≤ (r : ℤ) :=
          fun j => (wilson_slot_stencil_bound s hm j).trans (by exact_mod_cast hs)
        exact agree e (hx h1) (hx h2)
      unfold PathData.ellTerms
      rw [show (R.row p.2 i).2.atSite U p.1 = (R.row p.2 i).2.atSite V p.1 from eq, sub_self, norm_zero]
      exact mul_nonneg (by dsimp [E]; positivity) (hW.1 i)
    · have hsize : (1 : ℝ) ≤ Real.exp (-σ * (r : ℝ) + σ * (s.length : ℝ)) := by
        apply Real.one_le_exp_iff.mpr
        have hle : (r : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast (le_of_not_ge hs)
        nlinarith only [mul_le_mul_of_nonneg_left hle H.width.le]
      change ‖k • s.atSite U p.1 - k • s.atSite V p.1‖ ≤ (4 * E) * weight i
      calc
        _ ≤ |k| * 2 + |k| * 2 := by
          refine (norm_sub_le _ _).trans ?_
          simp only [norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left (s.eval_norm _) (abs_nonneg k))
            (mul_le_mul_of_nonneg_left (s.eval_norm _) (abs_nonneg k))
        _ ≤ (4 * E) * weight i := by
          change |k| * 2 + |k| * 2 ≤ (4 * Real.exp (-σ * (r : ℝ))) *
            (|k| * Real.exp (σ * (s.length : ℝ)))
          rw [show (4 * Real.exp (-σ * (r : ℝ))) * (|k| * Real.exp (σ * (s.length : ℝ))) =
             (4 * |k|) * Real.exp (-σ * (r : ℝ) + σ * (s.length : ℝ)) by rw [Real.exp_add]; ring]
          linarith only [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4 * |k|)]
  have summ := ((hW.2.1).mul_left (4 * E))
  have su := (R.ell_dominated H p).summable U
  have sv := (R.ell_dominated H p).summable V
  unfold PathData.ell
  rw [← su.tsum_sub sv]
  refine (tsum_of_norm_bounded summ.hasSum hmajor).trans ?_
  rw [tsum_mul_left]
  simpa [E, mul_comm C, mul_assoc, mul_left_comm] using
    mul_le_mul_of_nonneg_left hW.2.2 (show 0 ≤ 4 * E by dsimp [E]; positivity)


/-- At mesh (1/k), agreement on a fixed-radius physical window
removes exterior contributions even after polynomial renormalization. -/
theorem wilson_field_continuum_window_tail
    (R : PathData G) {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ)
    (period : ℕ → Side) (p : ∀ k, Face (Per (period k)))
    (U V : ∀ k, Config G (period k)) (r d : ℕ) (hr : 0 < r)
    (agree : ∀ᶠ k in atTop,
      Agrees {x : Cover | ∀ j, |x j| ≤ ((r * k : ℕ) : ℤ)}
        (expandAt (p k).1 (U k)) (expandAt (p k).1 (V k))) :
    Tendsto (fun k : ℕ => ((k : ℝ) ^ d) • (R.ell (U k) (p k) - R.ell (V k) (p k)))
      atTop (𝓝 0) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (σ * r)
    (mul_pos H.width hr')).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' :
      Tendsto (fun k : ℕ => 4 * C * ((k : ℝ)^d * Real.exp (- (σ * r) * (k : ℝ))))
        atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero, Function.comp_def] using hlim.const_mul (4 * C)
  apply squeeze_zero_norm' _ hlim'
  filter_upwards [agree] with k hk
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)^d)]
  calc
    _ ≤ (k : ℝ)^d * (4 * C * Real.exp (-σ * ((r * k : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (wilson_row_window_bound R (p k) H (r*k) (U k) (V k) hk)
        (by positivity)
    _ = _ := by push_cast; ring_nf

/-- The current hard clip has unequal boundary values. A continuity
proof for the transported field cannot be used across that surface
without accounting for the clipping jump. -/
theorem wilson_clip_discontinuous_at_threshold (c : Clip) {t : ℝ} (ht : 0 < t) :
    ¬ ContinuousAt (PathData.clipped c t) t := by
  intro hc
  have he : PathData.clipped c t =ᶠ[𝓝[>] t] (fun s => c.linear * t * s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact if_neg (not_le_of_gt (show t < s from hs))
  have h₁ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))
  have hpoly : ContinuousAt (fun s => c.linear * t * s) t := by fun_prop
  have h₂ := (hpoly.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))).congr' he.symm
  have h := tendsto_nhds_unique h₁ h₂
  rw [PathData.clipped, if_pos le_rfl] at h
  have hlt : c.linear < c.direct / 2 := by linarith only [c.kink, c.quadratic_pos]
  have hpos := mul_pos (sub_pos.mpr hlt) (mul_pos ht ht)
  nlinarith only [h, hpos]

/-- The finite Wilson test records stabilize off the threshold faces,
just as the indexed Pisot patch stabilizes off its tile frontiers. -/
theorem wilson_face_tests_stable (θ : Face (Per n) → ℝ) (U : Config G n)
    (regular : ∀ f, G.chord (faceValue U f) ≠ θ f) :
    ∀ᶠ V in 𝓝 U, ∀ f, G.chord (faceValue V f) ≤ θ f ↔ G.chord (faceValue U f) ≤ θ f := by
  rw [Filter.eventually_all]
  intro f
  have hc : ContinuousAt (fun V : Config G n => G.chord (faceValue V f)) U :=
    (G.continuous_chord.comp (by unfold faceValue; fun_prop)).continuousAt
  rcases lt_or_gt_of_ne (regular f) with h | h
  · filter_upwards [hc.tendsto.eventually (gt_mem_nhds h)] with V hV
    exact ⟨fun _ => h.le, fun _ => hV.le⟩
  · filter_upwards [hc.tendsto.eventually (lt_mem_nhds h)] with V hV
    have h₁ : ¬ G.chord (faceValue U f) ≤ θ f := not_le_of_gt h
    have h₂ : ¬ G.chord (faceValue V f) ≤ θ f := not_le_of_gt hV
    simp only [h₁, h₂]

theorem wilson_flags_stable (t : ℝ) (U : Config G n)
    (regular : ∀ f, G.chord (faceValue U f) ≠ t) :
    flags t =ᶠ[𝓝 U] (fun _ => flags t U) := by
  filter_upwards [wilson_face_tests_stable (fun _ => t) U regular] with V hV
  ext x
  simp only [flags_spec]
  simp_rw [← not_le, hV]

/-- All atoms use the same flag event, so even the infinite masked
series stabilizes to a single continuous series near a regular point. -/
theorem wilson_atom_series_continuous_at {k : ℕ} (F : ℕ → Atom G k)
    (p : BudgetPoint) (x : Site n) {σ C : ℝ} (hσ : 0 < σ)
    (budget : SumBudget (fun i => (F i).budget σ) C) (U : Config G n)
    (regular : ∀ f, G.chord (faceValue U f) ≠ p.threshold) :
    ContinuousAt (fun V : Config G n => PathData.atomSeries F p V x) U := by
  classical
  let frozen := fun i (V : Config G n) =>
    if Healthy p.threshold ((F i).footprint x) U then (F i).unmasked V x else 0
  have hcont : Continuous (fun V => ∑' i, frozen i V) := by
    refine continuous_tsum ?_ (budget.2.1.mul_right (2^k)) ?_
    · intro i
      unfold frozen
      split
      · exact (F i).unmasked_cont x
      · exact continuous_const
    · intro i V
      unfold frozen
      split
      · rw [Real.norm_eq_abs]
        exact ((F i).unmasked_bound V x).trans (mul_le_mul_of_nonneg_right
          ((F i).lower_budget σ hσ) (by positivity))
      · rw [norm_zero]
        exact mul_nonneg (budget.1 i) (by positivity)
  apply hcont.continuousAt.congr
  filter_upwards [wilson_flags_stable p.threshold U regular] with V hV
  unfold PathData.atomSeries
  apply tsum_congr
  intro i
  have e : Healthy p.threshold ((F i).footprint x) V ↔
      Healthy p.threshold ((F i).footprint x) U := by unfold Healthy; rw [hV]
  by_cases h : Healthy p.threshold ((F i).footprint x) U
  · simp [frozen, h, Atom.placed, e.mpr h]
  · have hn : ¬ Healthy p.threshold ((F i).footprint x) V := fun hg => h (e.mp hg)
    simp [frozen, h, Atom.placed, masked_ne _ _ _ _ hn]

private theorem finset_sum_continuousAt {ι : Type*} (S : Finset ι)
    (f : ι → Config G n → ℝ) (U : Config G n)
    (h : ∀ i ∈ S, ContinuousAt (f i) U) :
    ContinuousAt (fun V => ∑ i ∈ S, f i V) U :=
  tendsto_finsetSum S fun i hi => (h i hi).tendsto

/-- Continuity of the actual Wilson principal field away from the
clipping and retained-region boundaries. -/
theorem wilson_principal_continuous_at (R : PathData G) (p : BudgetPoint)
    {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) (β : ℝ) (U : Config G n)
    (regular : ∀ f, G.chord (faceValue U f) ≠ p.threshold)
    (keptRegular : ∀ x f, G.chord (faceValue U f) ≠
      p.threshold * Real.exp (separation x f.1 / c.relaxation)) :
    ContinuousAt (R.principal c p β) U := by
  classical
  have hbase (f : Face (Per n)) : ContinuousAt (fun V => R.baseTerm c p V f) U := by
    have hchord : Continuous (fun V : Config G n => G.chord (faceValue V f)) :=
      G.continuous_chord.comp (by unfold faceValue; fun_prop)
    have hclip : ContinuousAt (fun V : Config G n => PathData.clipped c p.threshold
        (G.chord (faceValue V f))) U := by
      obtain h | h := lt_or_gt_of_ne (regular f)
      · have hpoly : Continuous (fun V : Config G n =>
            c.direct * G.chord (faceValue V f) ^ 2 / 2) :=
          ((hchord.pow 2).const_mul _).div_const _
        apply hpoly.continuousAt.congr
        filter_upwards [hchord.continuousAt.tendsto.eventually (gt_mem_nhds h)] with V hV
        exact (if_pos hV.le).symm
      · have hpoly : Continuous (fun V : Config G n =>
            c.linear * p.threshold * G.chord (faceValue V f)) := hchord.const_mul _
        apply hpoly.continuousAt.congr
        filter_upwards [hchord.continuousAt.tendsto.eventually (lt_mem_nhds h)] with V hV
        exact (if_neg hV.not_ge).symm
    have stable : ∀ᶠ V in 𝓝 U, PathData.kept c p.threshold f.1 V ↔
        PathData.kept c p.threshold f.1 U := by
      filter_upwards [wilson_face_tests_stable
        (fun q => p.threshold * Real.exp (separation f.1 q.1 / c.relaxation)) U (keptRegular f.1)]
        with V hV
      exact forall_congr' hV
    have hsq : Continuous (fun V => ‖R.ell V f‖ ^ 2 / 2) :=
      (((wilson_row_continuous R f H).norm).pow 2).div_const _
    unfold PathData.baseTerm
    refine hclip.add ?_
    by_cases hk : PathData.kept c p.threshold f.1 U
    · apply hsq.continuousAt.congr
      filter_upwards [stable] with V hV
      exact (if_pos (hV.mpr hk)).symm
    · apply continuousAt_const.congr
      filter_upwards [stable] with V hV
      exact (if_neg (fun h => hk (hV.mp h))).symm
  unfold PathData.principal
  refine (((finset_sum_continuousAt _ _ U (fun f _ => hbase f)).add
    (finset_sum_continuousAt _ _ U (fun x _ => ?_))).const_mul β).add
    (finset_sum_continuousAt _ _ U (fun x _ =>
      wilson_atom_series_continuous_at R.loop p x H.width H.two U regular))
  exact (wilson_atom_series_continuous_at R.cubic p x H.width H.three U regular).add
    (wilson_atom_series_continuous_at R.quartic p x H.width H.four U regular)

/-- Physical-time decay survives the passage to a weak joint cover
law for continuous tests of the transported Wilson field. The joint
laws sample the two fields at the lattice times converging to `t`. -/
theorem wilson_field_continuum_correlation {J : Type*} (l : Filter J) [l.NeBot]
    (R : PathData G) (p q : PlaqAxes) {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ)
    (f g : G.Color → ℝ) (hf : Continuous f) (hg : Continuous g)
    (laws : J → ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (law : ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (weak : Tendsto laws l (𝓝 law))
    (time : J → ℝ) {t A m : ℝ} (clock : Tendsto time l (𝓝 t))
    (decay : ∀ᶠ j in l,
      |∫ U, f (wilsonCoverRow R p U.1) * g (wilsonCoverRow R q U.2)
        ∂(laws j : Measure (CoverConfig G × CoverConfig G))| ≤
        A * Real.exp (-m * time j)) :
    |∫ U, f (wilsonCoverRow R p U.1) * g (wilsonCoverRow R q U.2)
      ∂(law : Measure (CoverConfig G × CoverConfig G))| ≤ A * Real.exp (-m * t) := by
  let test : C(CoverConfig G × CoverConfig G, ℝ) :=
    ⟨fun U => f (wilsonCoverRow R p U.1) * g (wilsonCoverRow R q U.2),
      (hf.comp ((wilson_cover_row_continuous R p H).comp continuous_fst)).mul
        (hg.comp ((wilson_cover_row_continuous R q H).comp continuous_snd))⟩
  have hc := (ProbabilityMeasure.continuous_integral_continuousMap test).continuousAt.tendsto.comp weak
  exact Foundations.Spectral.PhysicalTimeDecay.limit_decay hc clock decay


end
end Foundations.Substitutions.WilsonTick
