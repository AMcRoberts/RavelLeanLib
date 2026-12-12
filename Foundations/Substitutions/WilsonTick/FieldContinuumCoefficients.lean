import Foundations.Substitutions.WilsonTick.FieldContinuum
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The Wilson continuum row is indexed by geometric path and
plaquette, independently of their enumeration at a cutoff. -/

namespace Foundations.Substitutions.WilsonTick
open YM YM.Lattice YM.Wilson YM.RG Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section

variable {G : Gauge}

/-- Coefficients of the same geometric slot add before taking a cutoff limit. -/
def wilsonContinuumCoefficient (R : PathData G) (p : PlaqAxes) (s : Slot) : ℝ :=
  ∑' i : {i : ℕ // (R.row p i).2 = s}, (R.row p i).1

def wilsonContinuumRow (a : Slot → ℝ) (U : CoverConfig G) : G.Color :=
  ∑' s, a s • s.eval U

theorem wilson_continuum_coefficient_budget (R : PathData G) (p : PlaqAxes)
    {σ C : ℝ} (H : SumBudget (fun i => |(R.row p i).1| *
      Real.exp (σ * (R.row p i).2.length)) C) :
    SumBudget (fun s => |wilsonContinuumCoefficient R p s| * Real.exp (σ * s.length)) C := by
  let d := fun i : ℕ => (R.row p i).2
  let w := fun i : ℕ => |(R.row p i).1| * Real.exp (σ * (d i).length)
  let b := fun s : Slot => ∑' i : {i : ℕ // d i = s}, w i
  have hsum : HasSum b (∑' i, w i) := H.2.1.hasSum.tsum_fiberwise d
  have hn (s : Slot) : 0 ≤ |wilsonContinuumCoefficient R p s| * Real.exp (σ * s.length) :=
    mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hle (s : Slot) : |wilsonContinuumCoefficient R p s| * Real.exp (σ * s.length) ≤ b s := by
    let t := fun i : {i : ℕ // d i = s} => (R.row p i).1 * Real.exp (σ * s.length)
    have eq (i : {i : ℕ // d i = s}) : ‖t i‖ = w i := by
      change ‖(R.row p i).1 * Real.exp (σ * s.length)‖ =
        |(R.row p i).1| * Real.exp (σ * (d i).length)
      rw [i.property, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have ht : Summable (fun i => ‖t i‖) :=
      (H.2.1.comp_injective Subtype.coe_injective).congr (fun i => (eq i).symm)
    have hh := norm_tsum_le_tsum_norm ht
    simp_rw [eq] at hh
    unfold t at hh
    rw [tsum_mul_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] at hh
    exact hh
  have hs := hsum.summable.of_nonneg_of_le hn hle
  exact ⟨hn, hs, (hs.tsum_le_tsum hle hsum.summable).trans (hsum.tsum_eq.trans_le H.2.2)⟩

theorem wilson_continuum_reindex (R : PathData G) (p : PlaqAxes) (U : CoverConfig G)
    {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) :
    wilsonCoverRow R p U = wilsonContinuumRow (wilsonContinuumCoefficient R p) U := by
  let d := fun i : ℕ => (R.row p i).2
  let a := fun i : ℕ => (R.row p i).1
  have ha : Summable (fun i => ‖a i‖) := (H.rows p).2.1.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun i => by
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg H.width.le (by positivity)))
  have hb : Summable (fun i => a i • (d i).eval U) := (ha.mul_right 2).of_norm_bounded
    (fun i => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (Slot.eval_norm _ _) (norm_nonneg _))
  have heq (s : Slot) : (∑' i : {i : ℕ // d i = s}, a i • (d i).eval U) =
      wilsonContinuumCoefficient R p s • s.eval U := by
    have h (i : {i : ℕ // d i = s}) :
        a i • (d i).eval U = a i • s.eval U := by rw [i.property]
    simp_rw [h]
    have hsub : Summable (fun i : {i : ℕ // d i = s} => a i) :=
      ha.of_norm.comp_injective Subtype.coe_injective
    exact hsub.tsum_smul_const (s.eval U)
  unfold wilsonCoverRow wilsonContinuumRow
  exact ((hb.hasSum.tsum_fiberwise d).tsum_eq).symm.trans (tsum_congr heq)

/-- A physical observation window has finitely many path types of
bounded length, regardless of the number of entries at any cutoff. -/
theorem wilson_continuum_slots_finite (m : ℕ) : {s : Slot | s.length ≤ m}.Finite := by
  let : Fintype Step := Fintype.ofInjective (fun d : Step => (d.dir, d.neg))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl)
  let : Finite {w : Walk // w.length ≤ m} := Finite.of_injective
    (fun w : {w : Walk // w.length ≤ m} =>
      (⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, List.get w.1⟩ : Σ j : Fin (m + 1), Fin j.val → Step))
    (by
      intro x y eq
      exact Subtype.ext (by simpa using (congrArg
        (fun z : (Σ j : Fin (m + 1), Fin j.val → Step) => List.ofFn z.2) eq)))
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective
    (fun s : {s : Slot // s.length ≤ m} =>
      ((⟨s.1.walk, (Nat.le_add_right _ _).trans s.2⟩ : {w : Walk // w.length ≤ m}), s.1.plaq)) ?_
  rintro ⟨⟨w,p⟩,hw⟩ ⟨⟨v,q⟩,hv⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  change p = q at h₂
  have h₁' : w = v := congrArg Subtype.val h₁
  subst v
  subst q
  rfl

private theorem wilson_coefficient_summable {a : Slot → ℝ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) :
    Summable (fun s => ‖a s‖) :=
  H.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))

private theorem wilson_continuum_row_summable {a : Slot → ℝ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) (U : CoverConfig G) :
    Summable fun s => a s • s.eval U :=
  ((wilson_coefficient_summable hσ H).mul_right 2).of_norm_bounded (fun s => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (Slot.eval_norm _ _) (norm_nonneg _))

private theorem wilson_continuum_budget_closed {J : Type*} {l : Filter J} [l.NeBot]
    (a : J → Slot → ℝ) (b : Slot → ℝ) {σ C : ℝ}
    (lim : ∀ s, Tendsto (fun j => a j s) l (𝓝 (b s)))
    (bud : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ * s.length)) C) :
    SumBudget (fun s => |b s| * Real.exp (σ * s.length)) C := by
  let w := fun s => |b s| * Real.exp (σ * s.length)
  have hn (s : Slot) : 0 ≤ w s := by dsimp [w]; positivity
  have bound (S : Finset Slot) : ∑ s ∈ S, w s ≤ C := by
    apply le_of_tendsto (tendsto_finsetSum S (fun s _ => (lim s).abs.mul_const
      (Real.exp (σ * s.length))))
    exact bud.mono fun j hj => (hj.2.1.sum_le_tsum S (fun s _ => hj.1 s)).trans hj.2.2
  have hs := summable_of_sum_le hn bound
  exact ⟨hn, hs, hs.tsum_le_of_sum_le bound⟩

theorem wilson_continuum_row_window_error {a : Slot → ℝ} {σ C : ℝ}
    (hσ : 0 ≤ σ) (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C)
    (m : ℕ) (S : Finset Slot) (cover : ∀ s, s ∉ S → m ≤ s.length) (U : CoverConfig G) :
    ‖wilsonContinuumRow a U - ∑ s ∈ S, a s • s.eval U‖ ≤ 2 * Real.exp (-σ * m) * C := by
  let w := fun s => |a s| * Real.exp (σ * s.length)
  let factor := 2 * Real.exp (-σ * m)
  have hf : 0 ≤ factor := by dsimp [factor]; positivity
  have hb : Summable fun s : {s // s ∉ S} => factor * w s :=
    (H.2.1.comp_injective Subtype.coe_injective).mul_left factor
  have hterm (s : {s // s ∉ S}) : ‖a s • s.val.eval U‖ ≤ factor * w s := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (Slot.eval_norm _ _) (abs_nonneg _)).trans ?_
    have hm : (m : ℝ) ≤ (s.val.length : ℝ) := by exact_mod_cast cover s s.property
    have h := Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hm hσ] :
      0 ≤ -σ * m + σ * (s.val.length : ℝ))
    dsimp only [w, factor]
    rw [show 2 * Real.exp (-σ * m) * (|a s| * Real.exp (σ * (s.val.length : ℝ))) =
      (|a s| * 2) * Real.exp (-σ * m + σ * (s.val.length : ℝ)) by rw [Real.exp_add]; ring]
    exact le_mul_of_one_le_right (by positivity) h
  unfold wilsonContinuumRow
  rw [← (wilson_continuum_row_summable hσ H U).sum_add_tsum_subtype_compl S, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hb.hasSum hterm).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    ((Summable.tsum_subtype_le w {s | s ∉ S} (fun s => H.1 s) H.2.1).trans H.2.2) hf

/-- Uniform convergence of the transported field for moving path
coefficients. Pointwise convergence of the geometric coefficients
suffices under the exponential path budget. -/
theorem wilson_continuum_rows_tendstoUniformly {J : Type*} (l : Filter J) [l.NeBot]
    (a : J → Slot → ℝ) (b : Slot → ℝ) {σ C : ℝ} (hσ : 0 < σ)
    (lim : ∀ s, Tendsto (fun j => a j s) l (𝓝 (b s)))
    (bud : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ * s.length)) C) :
    TendstoUniformly (fun j (U : CoverConfig G) => wilsonContinuumRow (a j) U)
      (wilsonContinuumRow b) l := by
  classical
  have hb := wilson_continuum_budget_closed a b lim bud
  have htail : Tendsto (fun m : ℕ => 2 * Real.exp (-σ * (m : ℝ)) * C) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hσ)
    simpa only [Function.comp_def, neg_mul, zero_mul, mul_zero] using (he.const_mul 2).mul_const C
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (div_pos hε (by norm_num : 0 < (3 : ℝ)))))
  let S := (wilson_continuum_slots_finite m).toFinset
  have cover (s : Slot) (hs : s ∉ S) : m ≤ s.length := by
    apply le_of_lt
    apply lt_of_not_ge
    exact fun h => hs (by simpa [S] using h)
  have middle : Tendsto (fun j => ∑ s ∈ S, |a j s - b s| * 2) l (𝓝 0) := by
    have h (s : Slot) : Tendsto (fun j => |a j s - b s| * 2) l (𝓝 0) := by
      simpa using ((lim s).sub_const (b s)).abs.mul_const (2 : ℝ)
    simpa using tendsto_finsetSum S (fun s _ => h s)
  filter_upwards [bud, middle.eventually (gt_mem_nhds (div_pos hε (by norm_num : 0 < (3 : ℝ))))]
    with j hj hjm U
  let x := ∑ s ∈ S, a j s • s.eval U
  let y := ∑ s ∈ S, b s • s.eval U
  have eq : x - y = ∑ s ∈ S, (a j s - b s) • s.eval U := by
    simp [x, y, Finset.sum_sub_distrib, sub_smul]
  have hm' : ‖x - y‖ < ε / 3 := by
    rw [eq]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Slot.eval_norm _ _) (abs_nonneg _))).trans_lt hjm
  have h₁ := (wilson_continuum_row_window_error hσ.le hj m S cover U).trans_lt (hm m le_rfl)
  have h₂ := (wilson_continuum_row_window_error hσ.le hb m S cover U).trans_lt (hm m le_rfl)
  rw [dist_comm, dist_eq_norm]
  have ht := dist_triangle (wilsonContinuumRow (a j) U) x (wilsonContinuumRow b U)
  have hu := dist_triangle x y (wilsonContinuumRow b U)
  rw [dist_comm y (wilsonContinuumRow b U), dist_eq_norm] at hu
  simp only [dist_eq_norm] at ht hu
  change ‖wilsonContinuumRow (a j) U - x‖ < ε / 3 at h₁
  change ‖wilsonContinuumRow b U - y‖ < ε / 3 at h₂
  linarith only [ht, hu, h₁, h₂, hm']

theorem wilson_continuum_row_continuous (b : Slot → ℝ) {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |b s| * Real.exp (σ * s.length)) C) :
    Continuous (fun U : CoverConfig G => wilsonContinuumRow b U) := by
  unfold wilsonContinuumRow
  refine continuous_tsum (fun s => (Slot.cont (G := G) s).const_smul (b s))
    ((wilson_coefficient_summable hσ H).mul_right 2) ?_
  intro s U
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Slot.eval_norm _ _) (norm_nonneg _)


private theorem wilson_continuum_row_bound {a : Slot → ℝ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) (U : CoverConfig G) :
    ‖wilsonContinuumRow a U‖ ≤ 2 * C := by
  simpa using wilson_continuum_row_window_error hσ H 0 ∅ (fun s _ => Nat.zero_le _) U

/-- Weighted mass of path records that can distinguish two configurations.
Agreement is checked on all endpoints in the actual slot stencil. -/
def wilsonWindowMismatch (a : Slot → ℝ) (U V : CoverConfig G) : ℝ := by
  classical
  exact ∑' s, if Agrees (↑s.stencil : Set Cover) U V then 0 else |a s|

/-- The Wilson counterpart of the Pisot observable mismatch bound.
Every shared path record cancels before the field is estimated. -/
theorem wilson_continuum_row_mismatch {a : Slot → ℝ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) (U V : CoverConfig G) :
    ‖wilsonContinuumRow a U - wilsonContinuumRow a V‖ ≤ 4 * wilsonWindowMismatch a U V := by
  classical
  let w := fun s : Slot => if Agrees (↑s.stencil : Set Cover) U V then 0 else |a s|
  have sw : Summable w := ((wilson_coefficient_summable hσ H).congr
    (fun s => Real.norm_eq_abs (a s))).of_nonneg_of_le
    (fun s => by dsimp [w]; split <;> positivity)
    (fun s => by dsimp [w]; split <;> simp)
  have bound (s : Slot) : ‖a s • s.eval U - a s • s.eval V‖ ≤ 4 * w s := by
    by_cases h : Agrees (↑s.stencil : Set Cover) U V
    · rw [s.covered U V h, sub_self, norm_zero]
      simp [w, h]
    · have hu := mul_le_mul_of_nonneg_left (s.eval_norm U) (abs_nonneg (a s))
      have hv := mul_le_mul_of_nonneg_left (s.eval_norm V) (abs_nonneg (a s))
      have ht := norm_sub_le (a s • s.eval U) (a s • s.eval V)
      simp only [norm_smul, Real.norm_eq_abs] at ht
      simp only [w, if_neg h]
      linarith only [ht, hu, hv]
  unfold wilsonContinuumRow wilsonWindowMismatch
  rw [← (wilson_continuum_row_summable hσ H U).tsum_sub (wilson_continuum_row_summable hσ H V)]
  simpa only [tsum_mul_left] using tsum_of_norm_bounded (sw.mul_left 4).hasSum bound


/-- The squared physical readout used by the replica loss is paid for
by weighted unmatched slots, with a constant uniform in the period. -/
theorem wilson_continuum_norm_mismatch_sq {a : Slot → ℝ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ * s.length)) C) (U V : CoverConfig G) :
    (‖wilsonContinuumRow a U‖ - ‖wilsonContinuumRow a V‖) ^ 2 ≤
      8 * C * wilsonWindowMismatch a U V := by
  let x := ‖wilsonContinuumRow a U‖
  let y := ‖wilsonContinuumRow a V‖
  have hx : x ≤ 2 * C := wilson_continuum_row_bound hσ H U
  have hy : y ≤ 2 * C := wilson_continuum_row_bound hσ H V
  have hxy : |x - y| ≤ 2 * C := abs_le.mpr
    ⟨by linarith [show 0 ≤ x from norm_nonneg _], by linarith [show 0 ≤ y from norm_nonneg _]⟩
  have hmis : |x - y| ≤ 4 * wilsonWindowMismatch a U V :=
    (abs_norm_sub_norm_le _ _).trans (wilson_continuum_row_mismatch hσ H U V)
  have e := mul_le_mul hxy hmis (abs_nonneg _) ((abs_nonneg _).trans hxy)
  rw [← pow_two, sq_abs] at e
  change (x-y)^2 ≤ _
  linarith only [e]

/-- The actual transported field can be passed to the limit with both
the row data and the finite period changing. The comparison occurs
on the physical observation's common cover. -/
theorem wilson_field_continuum_moving_rows {J : Type*} (l : Filter J) [l.NeBot]
    (R : J → PathData G) (p : PlaqAxes) (b : Slot → ℝ) {σ C Λ : ℝ} (hσ : 0 < σ)
    (clip : J → Clip) (H : ∀ᶠ j in l, (R j).Bounds (clip j) σ C Λ)
    (coeff : ∀ s, Tendsto (fun j => wilsonContinuumCoefficient (R j) p s) l (𝓝 (b s)))
    (period : J → Side) (U : ∀ j, Config G (period j)) (base : ∀ j, Site (period j))
    (V : CoverConfig G) (links : Tendsto (fun j => expandAt (base j) (U j)) l (𝓝 V)) :
    Tendsto (fun j => (R j).ell (U j) (base j,p)) l (𝓝 (wilsonContinuumRow b V)) := by
  let a := fun j => wilsonContinuumCoefficient (R j) p
  have bud : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ * s.length)) C :=
    H.mono fun j hj => wilson_continuum_coefficient_budget (R j) p (hj.rows p)
  have uni := wilson_continuum_rows_tendstoUniformly (G := G) l a b hσ coeff bud
  have cont := wilson_continuum_row_continuous (G := G) b hσ.le
    (wilson_continuum_budget_closed a b coeff bud)
  refine (uni.tendsto_comp cont.continuousAt links).congr' ?_
  exact H.mono fun j hj => (wilson_continuum_reindex (R j) p (expandAt (base j) (U j)) hj).symm


/-- The cutoff fields and the joint laws can now move simultaneously.
The tested scalar is the product of two physical curvature norms. -/
theorem wilson_continuum_moving_norm_correlations {J : Type*} (l : Filter J) [l.NeBot]
    (R : J → PathData G) (p q : PlaqAxes) (b d : Slot → ℝ) {σ C Λ : ℝ} (hσ : 0 < σ)
    (clip : J → Clip) (H : ∀ᶠ j in l, (R j).Bounds (clip j) σ C Λ)
    (left : ∀ s, Tendsto (fun j => wilsonContinuumCoefficient (R j) p s) l (𝓝 (b s)))
    (right : ∀ s, Tendsto (fun j => wilsonContinuumCoefficient (R j) q s) l (𝓝 (d s)))
    (laws : J → ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (law : ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (weak : Tendsto laws l (𝓝 law)) :
    Tendsto (fun j => ∫ U, ‖wilsonCoverRow (R j) p U.1‖ * ‖wilsonCoverRow (R j) q U.2‖
      ∂(laws j : Measure (CoverConfig G × CoverConfig G))) l
      (𝓝 (∫ U, ‖wilsonContinuumRow b U.1‖ * ‖wilsonContinuumRow d U.2‖
        ∂(law : Measure (CoverConfig G × CoverConfig G)))) := by
  let a := fun j => wilsonContinuumCoefficient (R j) p
  let e := fun j => wilsonContinuumCoefficient (R j) q
  have hA : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ * s.length)) C :=
    H.mono fun j hj => wilson_continuum_coefficient_budget (R j) p (hj.rows p)
  have hE : ∀ᶠ j in l, SumBudget (fun s => |e j s| * Real.exp (σ * s.length)) C :=
    H.mono fun j hj => wilson_continuum_coefficient_budget (R j) q (hj.rows q)
  have hb := wilson_continuum_budget_closed a b left hA
  have hd := wilson_continuum_budget_closed e d right hE
  have C0 : 0 ≤ C := (tsum_nonneg hb.1).trans hb.2.2
  have uA := Metric.tendstoUniformly_iff.mp
    (wilson_continuum_rows_tendstoUniformly (G := G) l a b hσ left hA)
  have uE := Metric.tendstoUniformly_iff.mp
    (wilson_continuum_rows_tendstoUniformly (G := G) l e d hσ right hE)
  let F := fun U : CoverConfig G × CoverConfig G =>
    ‖wilsonContinuumRow b U.1‖ * ‖wilsonContinuumRow d U.2‖
  let F' := fun j (U : CoverConfig G × CoverConfig G) =>
    ‖wilsonContinuumRow (a j) U.1‖ * ‖wilsonContinuumRow (e j) U.2‖
  have fc : Continuous F :=
    ((wilson_continuum_row_continuous b hσ.le hb).norm.comp continuous_fst).mul
      ((wilson_continuum_row_continuous d hσ.le hd).norm.comp continuous_snd)
  let err := fun j => (∫ U, F' j U ∂(laws j : Measure (CoverConfig G × CoverConfig G))) -
    ∫ U, F U ∂(laws j : Measure (CoverConfig G × CoverConfig G))
  have herror : Tendsto err l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (4 * C + 1)
    have δpos : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hA, hE, uA δ δpos, uE δ δpos] with j ha he ua ue
    have f'c : Continuous (F' j) :=
      ((wilson_continuum_row_continuous (a j) hσ.le ha).norm.comp continuous_fst).mul
        ((wilson_continuum_row_continuous (e j) hσ.le he).norm.comp continuous_snd)
    have bound (U : CoverConfig G × CoverConfig G) : ‖F' j U - F U‖ ≤ 4 * C * δ := by
      let x := ‖wilsonContinuumRow (a j) U.1‖
      let y := ‖wilsonContinuumRow (e j) U.2‖
      let z := ‖wilsonContinuumRow b U.1‖
      let w := ‖wilsonContinuumRow d U.2‖
      have hx : |x - z| ≤ δ := by
        exact (abs_norm_sub_norm_le _ _).trans (by
          simpa only [dist_eq_norm, norm_sub_rev] using (ua U.1).le)
      have hy : |y - w| ≤ δ := by
        exact (abs_norm_sub_norm_le _ _).trans (by
          simpa only [dist_eq_norm, norm_sub_rev] using (ue U.2).le)
      have hz : z ≤ 2 * C := wilson_continuum_row_bound hσ.le hb _
      have hY : y ≤ 2 * C := wilson_continuum_row_bound hσ.le he _
      change ‖x * y - z * w‖ ≤ _
      rw [Real.norm_eq_abs, show x*y-z*w = (x-z)*y + z*(y-w) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ y from norm_nonneg _),
        abs_of_nonneg (show 0 ≤ z from norm_nonneg _)]
      have h₁ := mul_le_mul hx hY (show 0 ≤ y from norm_nonneg _) δpos.le
      have h₂ := mul_le_mul hz hy (abs_nonneg _) (by positivity : 0 ≤ 2 * C)
      linarith only [h₁, h₂]
    have hI := norm_integral_le_of_norm_le_const
      (μ := (laws j : Measure (CoverConfig G × CoverConfig G)))
      (Eventually.of_forall bound)
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hI
    have intF := fc.integrable_of_hasCompactSupport
      (μ := (laws j : Measure (CoverConfig G × CoverConfig G))) (HasCompactSupport.of_compactSpace _)
    have intF' := f'c.integrable_of_hasCompactSupport
      (μ := (laws j : Measure (CoverConfig G × CoverConfig G))) (HasCompactSupport.of_compactSpace _)
    rw [dist_zero_right]
    change ‖(∫ U, F' j U ∂(laws j : Measure (CoverConfig G × CoverConfig G))) - _‖ < ε
    rw [← integral_sub intF' intF]
    refine hI.trans_lt ?_
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hfix := (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F,fc⟩ : C(CoverConfig G × CoverConfig G, ℝ))).continuousAt.tendsto.comp weak
  change Tendsto (fun j => ∫ U, F U ∂(laws j : Measure (CoverConfig G × CoverConfig G))) l
    (𝓝 (∫ U, F U ∂(law : Measure (CoverConfig G × CoverConfig G)))) at hfix
  have hsum := herror.add hfix
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [H] with j hj
  dsimp only [err]
  rw [sub_add_cancel]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    dsimp [F', a, e]
    rw [← wilson_continuum_reindex (R j) p U.1 hj, ← wilson_continuum_reindex (R j) q U.2 hj]



/-- Marginal means follow the same cutoff limit as the mixed moment,
so the vacuum subtraction can be performed before or after extraction. -/
theorem wilson_continuum_moving_norm_mean {J : Type*} (l : Filter J) [l.NeBot]
    (R : J → PathData G) (p : PlaqAxes) (b : Slot → ℝ) {σ C Λ : ℝ} (hσ : 0 < σ)
    (clip : J → Clip) (H : ∀ᶠ j in l, (R j).Bounds (clip j) σ C Λ)
    (coeff : ∀ s, Tendsto (fun j => wilsonContinuumCoefficient (R j) p s) l (𝓝 (b s)))
    (laws : J → ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (law : ProbabilityMeasure (CoverConfig G × CoverConfig G)) (weak : Tendsto laws l (𝓝 law))
    (pick : CoverConfig G × CoverConfig G → CoverConfig G) (hp : Continuous pick) :
    Tendsto (fun j => ∫ U, ‖wilsonCoverRow (R j) p (pick U)‖
      ∂(laws j : Measure (CoverConfig G × CoverConfig G))) l
      (𝓝 (∫ U, ‖wilsonContinuumRow b (pick U)‖ ∂(law : Measure (CoverConfig G × CoverConfig G)))) := by
  let a := fun j => wilsonContinuumCoefficient (R j) p
  have hA : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ * s.length)) C :=
    H.mono fun j hj => wilson_continuum_coefficient_budget (R j) p (hj.rows p)
  have hb := wilson_continuum_budget_closed a b coeff hA
  have uni := Metric.tendstoUniformly_iff.mp
    (wilson_continuum_rows_tendstoUniformly (G := G) l a b hσ coeff hA)
  let F := fun U => ‖wilsonContinuumRow b (pick U)‖
  let F' := fun j U => ‖wilsonContinuumRow (a j) (pick U)‖
  have fc : Continuous F := (wilson_continuum_row_continuous b hσ.le hb).norm.comp hp
  let err := fun j => (∫ U, F' j U ∂(laws j : Measure (CoverConfig G × CoverConfig G))) -
    ∫ U, F U ∂(laws j : Measure (CoverConfig G × CoverConfig G))
  have herror : Tendsto err l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hA, uni (ε / 2) (half_pos hε)] with j ha hu
    have f'c : Continuous (F' j) := (wilson_continuum_row_continuous (a j) hσ.le ha).norm.comp hp
    have bound (U : CoverConfig G × CoverConfig G) : ‖F' j U - F U‖ ≤ ε / 2 := by
      rw [Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans (by
        simpa only [dist_eq_norm, norm_sub_rev] using (hu (pick U)).le)
    have hi := norm_integral_le_of_norm_le_const
      (μ := (laws j : Measure (CoverConfig G × CoverConfig G))) (Eventually.of_forall bound)
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hi
    have intF := fc.integrable_of_hasCompactSupport
      (μ := (laws j : Measure (CoverConfig G × CoverConfig G))) (HasCompactSupport.of_compactSpace _)
    have intF' := f'c.integrable_of_hasCompactSupport
      (μ := (laws j : Measure (CoverConfig G × CoverConfig G))) (HasCompactSupport.of_compactSpace _)
    rw [dist_zero_right]
    change ‖(∫ U, F' j U ∂(laws j : Measure (CoverConfig G × CoverConfig G))) - _‖ < ε
    rw [← integral_sub intF' intF]
    exact hi.trans_lt (half_lt_self hε)
  have hfix := (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F,fc⟩ : C(CoverConfig G × CoverConfig G, ℝ))).continuousAt.tendsto.comp weak
  change Tendsto (fun j => ∫ U, F U ∂(laws j : Measure (CoverConfig G × CoverConfig G))) l
    (𝓝 (∫ U, F U ∂(law : Measure (CoverConfig G × CoverConfig G)))) at hfix
  have hsum := herror.add hfix
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [H] with j hj
  dsimp only [err]
  rw [sub_add_cancel]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    dsimp [F', a]
    rw [← wilson_continuum_reindex (R j) p (pick U) hj]

/-- Connected curvature correlation of a joint field law. Each
marginal is centered using its own mean in that law. -/
def wilsonConnectedCorrelation (law : ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (f g : CoverConfig G → ℝ) : ℝ :=
  (∫ U, f U.1 * g U.2 ∂(law : Measure (CoverConfig G × CoverConfig G))) -
  (∫ U, f U.1 ∂(law : Measure (CoverConfig G × CoverConfig G))) *
  (∫ U, g U.2 ∂(law : Measure (CoverConfig G × CoverConfig G)))

theorem wilson_continuum_moving_connected {J : Type*} (l : Filter J) [l.NeBot]
    (R : J → PathData G) (p q : PlaqAxes) (b d : Slot → ℝ) {σ C Λ : ℝ} (hσ : 0 < σ)
    (clip : J → Clip) (H : ∀ᶠ j in l, (R j).Bounds (clip j) σ C Λ)
    (left : ∀ s, Tendsto (fun j => wilsonContinuumCoefficient (R j) p s) l (𝓝 (b s)))
    (right : ∀ s, Tendsto (fun j => wilsonContinuumCoefficient (R j) q s) l (𝓝 (d s)))
    (laws : J → ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (law : ProbabilityMeasure (CoverConfig G × CoverConfig G)) (weak : Tendsto laws l (𝓝 law)) :
    Tendsto (fun j => wilsonConnectedCorrelation (laws j)
        (fun U => ‖wilsonCoverRow (R j) p U‖) (fun U => ‖wilsonCoverRow (R j) q U‖)) l
      (𝓝 (wilsonConnectedCorrelation law (fun U => ‖wilsonContinuumRow b U‖)
        (fun U => ‖wilsonContinuumRow d U‖))) :=
  (wilson_continuum_moving_norm_correlations l R p q b d hσ clip H left right laws law weak).sub
    ((wilson_continuum_moving_norm_mean l R p b hσ clip H left laws law weak Prod.fst continuous_fst).mul
      (wilson_continuum_moving_norm_mean l R q d hσ clip H right laws law weak Prod.snd continuous_snd))

/-- Extract the actual geometric coefficient limits and the joint cover
law along one cutoff sequence. The same subsequence works for every
plaquette orientation and every finite path type. -/
theorem wilson_continuum_joint_extract {K : Type*} [Countable K] (R : ℕ → PathData G) (clip : ℕ → Clip)
    {σ C Λ : ℝ} (hσ : 0 < σ)
    (H : ∀ j, (R j).Bounds (clip j) σ C Λ)
    (laws : ℕ → K → ProbabilityMeasure (CoverConfig G × CoverConfig G)) :
    ∃ (φ : ℕ → ℕ) (b : PlaqAxes → Slot → ℝ)
      (law : K → ProbabilityMeasure (CoverConfig G × CoverConfig G)),
      StrictMono φ ∧
      (∀ p s, Tendsto (fun j => wilsonContinuumCoefficient (R (φ j)) p s) atTop
        (𝓝 (b p s))) ∧ (∀ k, Tendsto (fun j => laws (φ j) k) atTop (𝓝 (law k))) := by
  let : Countable Step := Function.Embedding.countable
    ⟨(fun d : Step => (d.dir, d.neg)), by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl⟩
  let : Countable Slot := Function.Embedding.countable
    ⟨(fun s : Slot => (s.walk, s.plaq)), by rintro ⟨w,p⟩ ⟨v,q⟩ h; cases h; rfl⟩
  let : ∀ _ : K, TopologicalSpace (ProbabilityMeasure (CoverConfig G × CoverConfig G)) :=
    fun _ => ProbabilityMeasure.instTopologicalSpace
  let : TopologicalSpace (K → ProbabilityMeasure (CoverConfig G × CoverConfig G)) :=
    Pi.topologicalSpace (t₂ := fun _ : K => ProbabilityMeasure.instTopologicalSpace)
  let first : FirstCountableTopology (ProbabilityMeasure (CoverConfig G × CoverConfig G)) :=
    inferInstance
  let : ∀ _ : K, FirstCountableTopology (ProbabilityMeasure (CoverConfig G × CoverConfig G)) :=
    fun _ => first
  let : FirstCountableTopology (K → ProbabilityMeasure (CoverConfig G × CoverConfig G)) :=
    inferInstance
  let B : Set (PlaqAxes → Slot → ℝ) := Set.univ.pi fun _ =>
    Set.univ.pi fun _ => Set.Icc (-C) C
  have compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let z := fun j : ℕ => (wilsonContinuumCoefficient (R j), laws j)
  have mem (j : ℕ) : z j ∈ B ×ˢ (Set.univ : Set (K → ProbabilityMeasure (CoverConfig G × CoverConfig G))) := by
    refine ⟨?_, Set.mem_univ _⟩
    intro p _ s _
    apply abs_le.mp
    have bud := wilson_continuum_coefficient_budget (R j) p ((H j).rows p)
    have h := (bud.2.1.le_tsum (i := s) (fun v _ => bud.1 v)).trans bud.2.2
    exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))).trans h
  obtain ⟨⟨b,law⟩, _, φ, hφ, hz⟩ := (compact.prod isCompact_univ).tendsto_subseq mem
  refine ⟨φ,b,law,hφ,?_,?_⟩
  · intro p s
    exact ((continuous_apply s).comp ((continuous_apply p).comp continuous_fst)).continuousAt.tendsto.comp hz
  · intro k
    have projection : Continuous (fun f : K → ProbabilityMeasure (CoverConfig G × CoverConfig G) => f k) :=
      @continuous_apply K (fun _ => ProbabilityMeasure (CoverConfig G × CoverConfig G))
        (fun _ => ProbabilityMeasure.instTopologicalSpace) k
    exact (projection.comp continuous_snd).continuousAt.tendsto.comp hz


/-- All the selected field correlations converge on a common subsequence
of cutoffs. The selected joint laws can include any countable family of
physical-time samples, along with the spatial probes used to read them. -/
theorem wilson_continuum_correlation_extract {K : Type*} [Countable K]
    (R : ℕ → PathData G) (clip : ℕ → Clip) {σ C Λ : ℝ} (hσ : 0 < σ)
    (H : ∀ j, (R j).Bounds (clip j) σ C Λ)
    (laws : ℕ → K → ProbabilityMeasure (CoverConfig G × CoverConfig G)) :
    ∃ (φ : ℕ → ℕ) (b : PlaqAxes → Slot → ℝ)
      (law : K → ProbabilityMeasure (CoverConfig G × CoverConfig G)),
      StrictMono φ ∧ ∀ k p q,
        Tendsto (fun j => ∫ U, ‖wilsonCoverRow (R (φ j)) p U.1‖ *
          ‖wilsonCoverRow (R (φ j)) q U.2‖
          ∂(laws (φ j) k : Measure (CoverConfig G × CoverConfig G))) atTop
          (𝓝 (∫ U, ‖wilsonContinuumRow (b p) U.1‖ * ‖wilsonContinuumRow (b q) U.2‖
            ∂(law k : Measure (CoverConfig G × CoverConfig G)))) := by
  obtain ⟨φ, b, law, mono, rows, weak⟩ := wilson_continuum_joint_extract R clip hσ H laws
  refine ⟨φ, b, law, mono, fun k p q => ?_⟩
  exact wilson_continuum_moving_norm_correlations atTop (fun j => R (φ j)) p q (b p) (b q)
    hσ (fun j => clip (φ j)) (Eventually.of_forall fun j => H (φ j)) (rows p) (rows q)
    (fun j => laws (φ j) k) (law k) (weak k)


/-- Any common physical-time estimate on the connected cutoff fields
holds in the extracted connected continuum correlations. One cutoff
sequence serves all the selected physical times. -/
theorem wilson_continuum_connected_decay_extract {K : Type*} [Countable K]
    (R : ℕ → PathData G) (clip : ℕ → Clip) {σ C Λ : ℝ} (hσ : 0 < σ)
    (H : ∀ j, (R j).Bounds (clip j) σ C Λ)
    (laws : ℕ → K → ProbabilityMeasure (CoverConfig G × CoverConfig G))
    (time : ℕ → K → ℝ) (physicalTime : K → ℝ)
    (clock : ∀ k, Tendsto (fun j => time j k) atTop (𝓝 (physicalTime k)))
    (amplitude : PlaqAxes → PlaqAxes → ℝ) (rate : ℝ)
    (decay : ∀ k p q, ∀ᶠ j in atTop,
      |wilsonConnectedCorrelation (laws j k)
        (fun U => ‖wilsonCoverRow (R j) p U‖) (fun U => ‖wilsonCoverRow (R j) q U‖)| ≤
        amplitude p q * Real.exp (-rate * time j k)) :
    ∃ (φ : ℕ → ℕ) (b : PlaqAxes → Slot → ℝ)
      (law : K → ProbabilityMeasure (CoverConfig G × CoverConfig G)),
      StrictMono φ ∧ ∀ k p q,
        Tendsto (fun j => wilsonConnectedCorrelation (laws (φ j) k)
          (fun U => ‖wilsonCoverRow (R (φ j)) p U‖) (fun U => ‖wilsonCoverRow (R (φ j)) q U‖))
          atTop (𝓝 (wilsonConnectedCorrelation (law k) (fun U => ‖wilsonContinuumRow (b p) U‖)
            (fun U => ‖wilsonContinuumRow (b q) U‖))) ∧
        |wilsonConnectedCorrelation (law k) (fun U => ‖wilsonContinuumRow (b p) U‖)
          (fun U => ‖wilsonContinuumRow (b q) U‖)| ≤
          amplitude p q * Real.exp (-rate * physicalTime k) := by
  obtain ⟨φ, b, law, mono, rows, weak⟩ := wilson_continuum_joint_extract R clip hσ H laws
  refine ⟨φ, b, law, mono, fun k p q => ?_⟩
  have hc := wilson_continuum_moving_connected atTop (fun j => R (φ j)) p q (b p) (b q)
    hσ (fun j => clip (φ j)) (Eventually.of_forall fun j => H (φ j)) (rows p) (rows q)
    (fun j => laws (φ j) k) (law k) (weak k)
  exact ⟨hc, Foundations.Spectral.PhysicalTimeDecay.limit_decay hc
    ((clock k).comp mono.tendsto_atTop) (mono.tendsto_atTop.eventually (decay k p q))⟩


end
end Foundations.Substitutions.WilsonTick
