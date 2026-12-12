import Foundations.Substitutions.WilsonTick.FieldContinuumCoefficients
import Foundations.Substitutions.WilsonTick.PairDirichlet

/-! The Wilson version of weighted tile mismatches uses the size of
each discrepancy on the actual paths read by the field. -/

namespace Foundations.Substitutions.WilsonTick
open YM YM.Lattice YM.Wilson YM.RG
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section
variable {G : Gauge}

/-- Cost of a pair of reads along the same path, including inverses
and repeated link occurrences. -/
def wilsonWalkDiscrepancy (U V : CoverConfig G) (x : Cover) : Walk → ℝ
  | [] => 0
  | e :: w =>
      ‖G.mat (e.read U x) - G.mat (e.read V x)‖ +
        wilsonWalkDiscrepancy U V (x + e.vec) w

/-- Reversing an occurrence reads the inverse of the same Wilson
link, which leaves its discrepancy unchanged. -/
theorem wilson_step_discrepancy (e : Step) (U V : CoverConfig G) (x : Cover) :
    ‖G.mat (e.read U x) - G.mat (e.read V x)‖ =
      ‖G.mat (U (e.used x)) - G.mat (V (e.used x))‖ := by
  unfold Step.read
  split
  · rw [Gauge.mat_inv, Gauge.mat_inv, ← star_sub, norm_star]
  · rfl

theorem wilson_walk_discrepancy_nonneg (U V : CoverConfig G) (x : Cover) (w : Walk) :
    0 ≤ wilsonWalkDiscrepancy U V x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons e w ih => exact add_nonneg (norm_nonneg _) (ih _)

set_option maxHeartbeats 650000 in
/-- Noncommutative telescoping of a Wilson path in the defining
representation. The unitary factors preserve the Frobenius norm. -/
theorem wilson_travel_discrepancy (U V : CoverConfig G) (x : Cover) (w : Walk) :
    ‖G.mat (travel U x w) - G.mat (travel V x w)‖ ≤ wilsonWalkDiscrepancy U V x w := by
  induction w generalizing x with
  | nil => simp [travel, wilsonWalkDiscrepancy]
  | cons e w ih =>
      let a := G.mat (e.read U x)
      let b := G.mat (e.read V x)
      let c := G.mat (travel U (x + e.vec) w)
      let d := G.mat (travel V (x + e.vec) w)
      simp only [travel, Gauge.mat_mul, wilsonWalkDiscrepancy]
      change ‖a*c - b*d‖ ≤ ‖a-b‖ + wilsonWalkDiscrepancy U V (x + e.vec) w
      rw [show a*c-b*d = (a-b)*c + b*(c-d) by noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      rw [Gauge.frob_mul_eq _ _ (G.mat_mul_star _), Gauge.mul_frob_eq _ _ (G.mat_star_mul _)]
      have htail := ih (x + e.vec)
      exact add_le_add_right htail ‖a-b‖

private theorem wilson_curvature_discrepancy (u v : G.El) :
    ‖G.curvature u - G.curvature v‖ ≤ ‖G.mat u - G.mat v‖ / G.colorScale := by
  let A := G.mat u - G.mat v
  have e : (G.mat u - star (G.mat u)) - (G.mat v - star (G.mat v)) = A - star A := by
    unfold A
    rw [star_sub]
    abel
  unfold Gauge.curvature
  rw [← map_sub, Gauge.mat_inv, Gauge.mat_inv, ← smul_sub, e]
  refine (G.project_norm _).trans (div_le_div_of_nonneg_right ?_ G.colorScale_pos.le)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have ht := norm_sub_le A (star A)
  rw [norm_star] at ht
  linarith only [ht]

private theorem wilson_adjoint_discrepancy (u v : G.El) (z : G.Color) :
    ‖G.adjoint u z - G.adjoint v z‖ ≤ 2 * ‖z‖ * ‖G.mat u - G.mat v‖ := by
  let A := G.colorMat z
  let D := G.mat u - G.mat v
  have e : G.colorMat (G.adjoint u z - G.adjoint v z) =
      D * A * star (G.mat u) + G.mat v * A * star D := by
    simp only [map_sub, Gauge.mat_adjoint, Gauge.conjugate, A, D, star_sub]
    noncomm_ring
  have hh := norm_add_le (D * A * star (G.mat u)) (G.mat v * A * star D)
  have hu : star (G.mat u) * star (star (G.mat u)) = 1 := by simp
  have he : ‖G.mat v * A * star D‖ = ‖A * star D‖ := by
    rw [mul_assoc (G.mat v) A (star D), Gauge.mul_frob_eq _ _ (G.mat_star_mul v)]
  rw [Gauge.frob_mul_eq _ _ hu, he] at hh
  have h₁ := norm_mul_le D A
  have h₂ := norm_mul_le A (star D)
  rw [norm_star] at h₂
  rw [← e, G.colorMat_norm] at hh
  have hA : ‖A‖ = G.colorScale * ‖z‖ := G.colorMat_norm z
  rw [hA] at h₁ h₂
  apply le_of_mul_le_mul_left _ G.colorScale_pos
  calc
    _ ≤ ‖D * A‖ + ‖A * star D‖ := hh
    _ ≤ ‖D‖ * (G.colorScale * ‖z‖) + (G.colorScale * ‖z‖) * ‖D‖ := add_le_add h₁ h₂
    _ = _ := by change _ = G.colorScale * (2 * ‖z‖ * ‖D‖); ring

/-- A Wilson slot reads one transport path and one curvature loop. -/
def wilsonSlotDiscrepancy (s : Slot) (U V : CoverConfig G) : ℝ :=
  min 4 (4 * wilsonWalkDiscrepancy U V 0 s.walk +
    wilsonWalkDiscrepancy U V s.offset (square s.plaq.val.1 s.plaq.val.2) / G.colorScale)

theorem wilson_slot_discrepancy (s : Slot) (U V : CoverConfig G) :
    ‖s.eval U - s.eval V‖ ≤ wilsonSlotDiscrepancy s U V := by
  unfold wilsonSlotDiscrepancy
  apply le_min
  · exact (norm_sub_le _ _).trans (by linarith only [s.eval_norm U, s.eval_norm V])
  let u := travel U 0 s.walk
  let v := travel V 0 s.walk
  let x := G.curvature (faceValue U (s.offset,s.plaq))
  let y := G.curvature (faceValue V (s.offset,s.plaq))
  change ‖G.adjoint u x - G.adjoint v y‖ ≤ _
  have eq : G.adjoint u x - G.adjoint v y =
      (G.adjoint u x - G.adjoint v x) + G.adjoint v (x-y) := by rw [map_sub]; abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [G.norm_adjoint]
  apply add_le_add
  · have hx : ‖x‖ ≤ 2 := (G.curvature_norm _).trans (G.chord_le_two _)
    refine (wilson_adjoint_discrepancy u v x).trans ?_
    calc
      _ ≤ 4 * ‖G.mat u - G.mat v‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hx]) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (wilson_travel_discrepancy U V 0 s.walk) (by norm_num)
  · refine (wilson_curvature_discrepancy _ _).trans (div_le_div_of_nonneg_right ?_ G.colorScale_pos.le)
    exact wilson_travel_discrepancy U V s.offset (square s.plaq.val.1 s.plaq.val.2)

/-- Compare signed curvatures at the running normalization. Parallel
transport errors multiply the normalized curvature itself. Only the
difference of the plaquette holonomies carries the raw scale factor. -/
theorem wilson_scaled_slot_discrepancy (r : ℝ) (s : Slot) (U V : CoverConfig G) :
    ‖r • s.eval U-r • s.eval V‖ ≤
      (2*‖r • G.curvature (faceValue U (s.offset,s.plaq))‖) *
        wilsonWalkDiscrepancy U V 0 s.walk +
      |r| * (wilsonWalkDiscrepancy U V s.offset (square s.plaq.val.1 s.plaq.val.2) / G.colorScale) := by
  let u := travel U 0 s.walk
  let v := travel V 0 s.walk
  let x := G.curvature (faceValue U (s.offset,s.plaq))
  let y := G.curvature (faceValue V (s.offset,s.plaq))
  change ‖r • G.adjoint u x-r • G.adjoint v y‖ ≤ _
  rw [← map_smul,← map_smul]
  have eq : G.adjoint u (r • x)-G.adjoint v (r • y) =
      (G.adjoint u (r • x)-G.adjoint v (r • x)) + G.adjoint v (r • (x-y)) := by
    rw [smul_sub,map_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [G.norm_adjoint,norm_smul,Real.norm_eq_abs]
  apply add_le_add
  · exact (wilson_adjoint_discrepancy u v (r • x)).trans
      (mul_le_mul_of_nonneg_left (wilson_travel_discrepancy U V 0 s.walk) (by positivity))
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (wilson_curvature_discrepancy _ _).trans
      (div_le_div_of_nonneg_right
        (wilson_travel_discrepancy U V s.offset (square s.plaq.val.1 s.plaq.val.2)) G.colorScale_pos.le)

/-- Weighted discrepancy for the transported continuum row. The cap
preserves the original absolute path budget for arbitrary histories. -/
def wilsonFieldDiscrepancy (a : Slot → ℝ) (U V : CoverConfig G) : ℝ :=
  ∑' s, |a s| * wilsonSlotDiscrepancy s U V

theorem wilson_field_discrepancy_summable {a : Slot → ℝ}
    (H : Summable (fun s => |a s|)) (U V : CoverConfig G) :
    Summable fun s => |a s| * wilsonSlotDiscrepancy s U V := by
  have hn (s : Slot) : 0 ≤ wilsonSlotDiscrepancy s U V :=
    (norm_nonneg _).trans (wilson_slot_discrepancy s U V)
  exact (H.mul_right 4).of_nonneg_of_le (fun s => mul_nonneg (abs_nonneg _) (hn s))
    (fun s => mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))

/-- Quantitative comparison of transported fields. Exact equality of
continuous link draws is unnecessary for a small discrepancy. -/
theorem wilson_continuum_row_soft_discrepancy {a : Slot → ℝ}
    (H : Summable (fun s => |a s|)) (U V : CoverConfig G) :
    ‖wilsonContinuumRow a U - wilsonContinuumRow a V‖ ≤ wilsonFieldDiscrepancy a U V := by
  have hs (W : CoverConfig G) : Summable fun s => a s • s.eval W :=
    (H.mul_right 2).of_norm_bounded (fun s => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (s.eval_norm W) (abs_nonneg _))
  unfold wilsonContinuumRow wilsonFieldDiscrepancy
  rw [← (hs U).tsum_sub (hs V)]
  apply tsum_of_norm_bounded (wilson_field_discrepancy_summable H U V).hasSum
  intro s
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (wilson_slot_discrepancy s U V) (abs_nonneg _)

theorem wilson_continuum_norm_soft_discrepancy {a : Slot → ℝ}
    (H : Summable (fun s => |a s|)) (U V : CoverConfig G) :
    |‖wilsonContinuumRow a U‖ - ‖wilsonContinuumRow a V‖| ≤ wilsonFieldDiscrepancy a U V :=
  (abs_norm_sub_norm_le _ _).trans (wilson_continuum_row_soft_discrepancy H U V)



/-- The discrepancy is a continuous test of two finite link records. -/
theorem wilson_walk_discrepancy_continuous (x : Cover) (w : Walk) :
    Continuous (fun q : CoverConfig G × CoverConfig G =>
      wilsonWalkDiscrepancy q.1 q.2 x w) := by
  induction w generalizing x with
  | nil => exact continuous_const
  | cons e w ih =>
    have hr : Continuous (fun U : CoverConfig G => G.mat (e.read U x)) := by
      rcases e with ⟨i,b⟩
      cases b
      · exact G.continuous_mat.comp (continuous_apply _)
      · exact G.continuous_mat.comp ((continuous_apply _).inv)
    exact ((hr.comp continuous_fst).sub (hr.comp continuous_snd)).norm.add (ih _)

theorem wilson_field_discrepancy_continuous {a : Slot → ℝ}
    (H : Summable (fun s => |a s|)) :
    Continuous (fun q : CoverConfig G × CoverConfig G => wilsonFieldDiscrepancy a q.1 q.2) := by
  unfold wilsonFieldDiscrepancy
  refine continuous_tsum ?_ (H.mul_right 4) ?_
  · intro s
    apply Continuous.const_mul
    unfold wilsonSlotDiscrepancy
    exact continuous_const.min (((wilson_walk_discrepancy_continuous (G := G) 0 s.walk).const_mul 4).add
      ((wilson_walk_discrepancy_continuous (G := G) s.offset
        (square s.plaq.val.1 s.plaq.val.2)).div_const _))
  · intro s q
    have hn := (norm_nonneg _).trans (wilson_slot_discrepancy s q.1 q.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hn)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)

private theorem wilson_abs_coefficient_budget {a : Slot → ℝ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) :
    SumBudget (fun s => |a s|) C := by
  have hle (s : Slot) : |a s| ≤ |a s| * Real.exp (σ * s.length) :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hs := H.2.1.of_nonneg_of_le (fun s => abs_nonneg (a s)) hle
  exact ⟨fun s => abs_nonneg (a s), hs, (hs.tsum_le_tsum hle H.2.1).trans H.2.2⟩

theorem wilson_field_discrepancy_bound {a : Slot → ℝ} {C : ℝ}
    (H : SumBudget (fun s => |a s|) C) (U V : CoverConfig G) :
    0 ≤ wilsonFieldDiscrepancy a U V ∧ wilsonFieldDiscrepancy a U V ≤ 4 * C := by
  have hn (s : Slot) : 0 ≤ wilsonSlotDiscrepancy s U V :=
    (norm_nonneg _).trans (wilson_slot_discrepancy s U V)
  unfold wilsonFieldDiscrepancy
  refine ⟨tsum_nonneg (fun s => mul_nonneg (abs_nonneg _) (hn s)), ?_⟩
  have h := (wilson_field_discrepancy_summable H.2.1 U V).tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)) (H.2.1.mul_right 4)
  rw [tsum_mul_right] at h
  calc
    _ ≤ (∑' s, |a s|) * 4 := h
    _ ≤ C * 4 := mul_le_mul_of_nonneg_right H.2.2 (by norm_num)
    _ = _ := mul_comm _ _

namespace Doeblin

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

/-- Compare the actual unmatched kernel against a spatially resolved
terminal discrepancy. Each matched child was deleted before this
majorant is transported. -/
theorem Ground.distinction_le_transported_discrepancy (hk : Bounds k δ)
    {l : ℝ} {h f : X → ℝ} (ground : Ground μ k l h) (hf : BM f)
    {D : X × X → ℝ} (hD : BM D) (cap : ∀ p, |replicaDifference f p| ≤ D p)
    (N : ℕ) (p : X × X) :
    |replicaDifference ((ratio μ k h)^[N] f) p| ≤ ((pairStep μ k h)^[N]) D p := by
  rw [← hk.pair_iter_intertwining ground.weight hf]
  let T := pairStep μ k h
  let F := replicaDifference f
  have hF : BM F := (Replica.bm_comp hf measurable_fst).sub (Replica.bm_comp hf measurable_snd)
  have bm (E : X × X → ℝ) (hE : BM E) (j : ℕ) : BM ((T^[j]) E) := by
    induction j with
    | zero => exact hE
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ground.pairStep_bm hk ih
  change |(T^[N]) F p| ≤ (T^[N]) D p
  induction N generalizing p with
  | zero => exact cap p
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    let W := unmatchedPair μ k h p
    have wi : BM W :=
      Replica.bm_comp (ground.unmatched_pair_bm hk) (measurable_const.prodMk measurable_id)
    change |∫ q, W q * (T^[j]) F q ∂(μ.prod μ)| ≤
      ∫ q, W q * (T^[j]) D q ∂(μ.prod μ)
    refine abs_integral_le_integral_abs.trans ?_
    apply integral_mono ((wi.mul (bm F hF j)).int).abs (wi.mul (bm D hD j)).int
    intro q
    change |W q * (T^[j]) F q| ≤ W q * (T^[j]) D q
    rw [abs_mul, abs_of_nonneg (unmatched_pair_nonneg h p q)]
    exact mul_le_mul_of_nonneg_left (ih q) (unmatched_pair_nonneg h p q)

theorem Ground.field_distinction_le_transported_discrepancy (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (ground : Ground μ k l h) (view : X → CoverConfig G)
    (a : Slot → ℝ) (H : Summable (fun s => |a s|))
    (hf : BM (fun x => ‖wilsonContinuumRow a (view x)‖))
    (hD : BM (fun q : X × X => wilsonFieldDiscrepancy a (view q.1) (view q.2)))
    (N : ℕ) (p : X × X) :
    |replicaDifference ((ratio μ k h)^[N] (fun x => ‖wilsonContinuumRow a (view x)‖)) p| ≤
      ((pairStep μ k h)^[N]) (fun q => wilsonFieldDiscrepancy a (view q.1) (view q.2)) p :=
  ground.distinction_le_transported_discrepancy hk hf hD
    (fun q => wilson_continuum_norm_soft_discrepancy H (view q.1) (view q.2)) N p

/-- The majorant is bounded and measurable whenever the Wilson view is
continuous. Its coefficient budget is the same geometric budget
used in the continuum extraction. -/
theorem Ground.continuum_field_transport (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (ground : Ground μ k l h)
    [TopologicalSpace X] [OpensMeasurableSpace X]
    (view : X → CoverConfig G) (hview : Continuous view)
    (a : Slot → ℝ) {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) (N : ℕ) (p : X × X) :
    |replicaDifference ((ratio μ k h)^[N] (fun x => ‖wilsonContinuumRow a (view x)‖)) p| ≤
      ((pairStep μ k h)^[N]) (fun q => wilsonFieldDiscrepancy a (view q.1) (view q.2)) p := by
  have hb := wilson_abs_coefficient_budget hσ H
  have Q (x : X) : ‖wilsonContinuumRow a (view x)‖ ≤ 2 * C := by
    unfold wilsonContinuumRow
    have hs (s : Slot) : ‖a s • s.eval (view x)‖ ≤ |a s| * 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Slot.eval_norm _ _) (abs_nonneg _)
    have h := tsum_of_norm_bounded (hb.2.1.mul_right 2).hasSum hs
    rw [tsum_mul_right] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hb.2.2 (by norm_num)).trans_eq (mul_comm _ _))
  have hf : BM (fun x => ‖wilsonContinuumRow a (view x)‖) :=
    ⟨((wilson_continuum_row_continuous a hσ H).norm.comp hview).measurable,
      2 * C, fun x => by simpa using Q x⟩
  have hD : BM (fun q : X × X => wilsonFieldDiscrepancy a (view q.1) (view q.2)) :=
    ⟨(wilson_field_discrepancy_continuous hb.2.1).measurable.comp
      ((hview.measurable.comp measurable_fst).prodMk (hview.measurable.comp measurable_snd)),
      4 * C, fun q => by
        obtain ⟨h₀,h₁⟩ := wilson_field_discrepancy_bound hb (view q.1) (view q.2)
        rwa [abs_of_nonneg h₀]⟩
  exact ground.field_distinction_le_transported_discrepancy hk view a hb.2.1 hf hD N p


/-- The vacuum correlation is bounded by the weighted unmatched
descendants of its actual terminal discrepancy, paired against the
initial signed distinction. -/
theorem Ground.correlation_le_transported_discrepancy (hk : Bounds k δ)
    {l : ℝ} {h f g : X → ℝ} (ground : Ground μ k l h)
    (hf : BM f) (hg : BM g) (centered : vac μ h f = 0)
    {D : X × X → ℝ} (hD : BM D) (cap : ∀ p, |replicaDifference g p| ≤ D p) (N : ℕ) :
    let P := ratio μ k h
    let T := pairStep μ k h
    let Z := ∫ x, h x ^ 2 ∂μ
    |vac μ h (fun x => f x * (P^[N]) g x)| ≤
      (∫ p, pairVacuumWeight h p * |replicaDifference f p| * (T^[N]) D p ∂(μ.prod μ)) /
        (2 * Z ^ 2) := by
  intro P T Z
  let gN := (P^[N]) g
  have bg (j : ℕ) : BM ((P^[j]) g) := by
    induction j with
    | zero => exact hg
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm ground.weight ih
  have bD (j : ℕ) : BM ((T^[j]) D) := by
    induction j with
    | zero => exact hD
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ground.pairStep_bm hk ih
  have w : BM (pairVacuumWeight h) :=
    (Replica.bm_comp ground.sq_bm measurable_fst).mul (Replica.bm_comp ground.sq_bm measurable_snd)
  have dF : BM (replicaDifference f) :=
    (Replica.bm_comp hf measurable_fst).sub (Replica.bm_comp hf measurable_snd)
  have dG : BM (replicaDifference gN) :=
    (Replica.bm_comp (bg N) measurable_fst).sub (Replica.bm_comp (bg N) measurable_snd)
  have id := ground.pair_bilinear hf (bg N) centered
  have hZ : 0 < Z := ground.sq_int_pos
  have eq : vac μ h (fun x => f x * gN x) =
      (∫ p, pairVacuumWeight h p * replicaDifference f p * replicaDifference gN p ∂(μ.prod μ)) /
        (2 * Z ^ 2) := by
    rw [id]
    unfold vac
    change _ / Z = (2 * Z * _) / _
    field_simp [hZ.ne']
    rfl
  rw [eq, abs_div, abs_of_pos (by positivity : 0 < 2 * Z ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have dAbs : BM (fun p => |replicaDifference f p|) :=
    ⟨dF.1.abs, by simpa only [abs_abs] using dF.2⟩
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((w.mul dF).mul dG).int.abs ((w.mul dAbs).mul (bD N)).int ?_)
  intro p
  have wp : 0 ≤ pairVacuumWeight h p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change |pairVacuumWeight h p * replicaDifference f p * replicaDifference gN p| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg wp]
  exact mul_le_mul_of_nonneg_left
    (ground.distinction_le_transported_discrepancy hk hg hD cap N p)
    (mul_nonneg wp (abs_nonneg _))


end Doeblin


end
end Foundations.Substitutions.WilsonTick
