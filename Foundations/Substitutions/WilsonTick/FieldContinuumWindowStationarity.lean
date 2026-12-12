import Foundations.Substitutions.WilsonTick.FieldContinuumVacuumPathMoments

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators

noncomputable section

private theorem window_density_cons {X : Type*} (K : X → X → ℝ) {N : ℕ}
    (x y : X) (q : Fin N → X) :
    wilsonHistoryDensity K x (Fin.cons (α := fun _ => X) y q) = K x y * wilsonHistoryDensity K y q := by
  unfold wilsonHistoryDensity
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

private theorem window_node_measurable {X : Type*} [MeasurableSpace X] {N : ℕ} (x : X)
    (i : Fin (N + 1)) : Measurable (fun q : Fin N → X => Fin.cons (α := fun _ => X) x q i) := by
  induction i using Fin.cases with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

private theorem window_peel {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (kB : BM (Function.uncurry K)) {N : ℕ} (x : X)
    {g : (Fin (N+1) → X) → ℝ} (gb : BM g) :
    (∫ q, wilsonHistoryDensity K x q * g q ∂(Measure.pi (fun _ : Fin (N+1) => μ))) =
      ∫ y, K x y * ∫ q, wilsonHistoryDensity K y q * g (Fin.cons (α := fun _ => X) y q)
        ∂(Measure.pi (fun _ : Fin N => μ)) ∂μ := by
  let F := fun q => wilsonHistoryDensity K x q * g q
  have dB := history_density_bm K x kB (fun _ : X => (1:ℝ)) (BM.const 1) (N := N+1)
  simp only [mul_one] at dB
  have b : BM F := dB.mul gb
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => X) 0
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) 0
  have he (q : X × (Fin N → X)) : e.symm q = Fin.cons (α := fun _ => X) q.1 q.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have int : Integrable (F ∘ e.symm) (μ.prod (Measure.pi fun _ : Fin N => μ)) :=
    (Replica.bm_comp b e.symm.measurable).int
  change (∫ q, F q ∂(Measure.pi fun _ : Fin (N+1) => μ)) = _
  rw [← hp.symm.integral_comp' (g := F)]
  change (∫ q, (F ∘ e.symm) q ∂(μ.prod (Measure.pi fun _ : Fin N => μ))) = _
  rw [integral_prod _ int]
  simp only [Function.comp_apply, he, F, window_density_cons, mul_assoc, integral_const_mul]

/-- The window of `L+1` consecutive slices starting at slice `S` of the
history `x, q`. This is the strip `seg` of the Pisot copies, read in time. -/
def historyWindow {X : Type*} (L S : ℕ) (x : X) (q : Fin (L+S) → X) : Fin (L+1) → X :=
  fun i => Fin.cons (α := fun _ => X) x q ⟨S+i.val,by omega⟩

theorem history_window_measurable {X : Type*} [MeasurableSpace X] (L S : ℕ) (x : X) :
    Measurable (historyWindow (X := X) L S x) := by
  apply measurable_pi_lambda
  intro i
  exact window_node_measurable x _

private theorem history_window_cons {X : Type*} (L S : ℕ) (x y : X) (q : Fin (L+S) → X) :
    historyWindow L (S+1) x (Fin.cons (α := fun _ => X) y q) = historyWindow L S y q := by
  funext i
  unfold historyWindow
  have e : (⟨S+1+i.val,by omega⟩ : Fin (L+(S+1)+1)) = (⟨S+i.val,by omega⟩ : Fin (L+S+1)).succ :=
    Fin.ext (by simp; omega)
  rw [e,Fin.cons_succ]

/-- Markov window identity. Reading a window that starts at slice `S`
is the `S`-fold transfer of the same read started at slice `0`. -/
theorem wilson_history_window_integral {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (kB : BM (Function.uncurry K)) (L : ℕ) (F : (Fin (L+1) → X) → ℝ) (Fb : BM F) :
    ∀ (S : ℕ) (x : X),
      (∫ q : Fin (L+S) → X, wilsonHistoryDensity K x q * F (historyWindow L S x q)
        ∂(Measure.pi fun _ => μ)) =
      ((fun g z => ∫ y, K z y * g y ∂μ)^[S])
        (fun z => ∫ q : Fin L → X, wilsonHistoryDensity K z q * F (Fin.cons (α := fun _ => X) z q)
          ∂(Measure.pi fun _ => μ)) x := by
  intro S
  induction S with
  | zero =>
    intro x
    have w0 (q : Fin (L+0) → X) : historyWindow L 0 x q = Fin.cons (α := fun _ => X) x q := by
      funext i
      unfold historyWindow
      congr 1
      exact Fin.ext (by simp)
    simp only [Function.iterate_zero_apply,w0]
    rfl
  | succ S ih =>
    intro x
    have gb := Replica.bm_comp Fb (history_window_measurable L (S+1) x)
    refine (window_peel μ K kB (N := L+S) x gb).trans ?_
    simp_rw [history_window_cons,ih]
    rw [Function.iterate_succ_apply']


end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open Foundations.Substitutions.WilsonTick

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1600000 in
/-- The normalized vacuum path has the same law in every time window:
a window of `L+1` slices starting at any slice `S`, with any future
padding `M`, reads exactly like a path of length `L`. -/
theorem Ground.vacuum_history_window_mean {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (hk : Bounds k δ) (symm : ∀ x y, k x y = k y x)
    (L : ℕ) {F : (Fin (L+1) → X) → ℝ} (Fb : BM F) (S M : ℕ) :
    let Lr := rowDensity μ k h
    let ρ := wilsonVacuumLaw μ h
    let pref : Fin (L+S) → Fin (L+S+M) := Fin.castLE (Nat.le_add_right (L+S) M)
    (∫ x, ∫ q : Fin (L+S+M) → X, wilsonHistoryDensity Lr x q *
      F (historyWindow L S x (q ∘ pref)) ∂Measure.pi (fun _ => μ) ∂ρ) =
      ∫ x, ∫ q : Fin L → X, wilsonHistoryDensity Lr x q *
        F (Fin.cons (α := fun _ => X) x q) ∂Measure.pi (fun _ => μ) ∂ρ := by
  intro Lr ρ pref
  have Lb : BM (Function.uncurry Lr) := G.row_joint_bm hk
  let Φ := fun z => ∫ q : Fin L → X, wilsonHistoryDensity Lr z q *
    F (Fin.cons (α := fun _ => X) z q) ∂Measure.pi (fun _ => μ)
  have Φb : BM Φ := by
    have cm : Measurable (fun p : X × (Fin L → X) => Fin.cons (α := fun _ => X) p.1 p.2) := by
      apply measurable_pi_lambda
      intro j
      induction j using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd
    have bm : BM (fun p : X × (Fin L → X) =>
        wilsonHistoryDensity Lr p.1 p.2 * F (Fin.cons (α := fun _ => X) p.1 p.2)) :=
      (history_density_joint_bm Lr Lb L).mul (Replica.bm_comp Fb cm)
    obtain ⟨C,hC⟩ := bm.2
    refine ⟨bm.1.stronglyMeasurable.integral_prod_right'.measurable,C,fun y => ?_⟩
    have bound : ∀ᵐ q ∂(Measure.pi (fun _ : Fin L => μ)),
        ‖wilsonHistoryDensity Lr y q * F (Fin.cons (α := fun _ => X) y q)‖ ≤ C :=
      Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hC (y,q)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const bound
  let P := ratio μ k h
  have e : (fun (g : X → ℝ) z => ∫ y, Lr z y * g y ∂μ) = P := by
    funext g z
    exact integral_rowDensity_mul h g z
  have recur : ∀ j, BM ((P^[j]) Φ) ∧ (∫ x, (P^[j]) Φ x ∂ρ) = ∫ x, Φ x ∂ρ := by
    intro j
    induction j with
    | zero => exact ⟨Φb,rfl⟩
    | succ j ih =>
      have gb := hk.ratio_bm (μ := μ) G.weight ih.1
      rw [Function.iterate_succ_apply']
      refine ⟨gb,?_⟩
      have e : (∫ x, P ((P^[j]) Φ) x ∂ρ) = ∫ x, (P^[j]) Φ x ∂ρ := by
        rw [G.wilson_vacuum_integral gb,G.wilson_vacuum_integral ih.1]
        unfold vac
        rw [G.stationary hk symm ih.1]
      exact e.trans ih.2
  have collapse (x : X) :
      (∫ q : Fin (L+S+M) → X, wilsonHistoryDensity Lr x q *
        F (historyWindow L S x (q ∘ pref)) ∂Measure.pi (fun _ => μ)) = (P^[S]) Φ x := by
    have pre := wilson_history_prefix_integral μ Lr Lb (hk.rowDensity_one G.weight) (L+S) M x
      (fun q => F (historyWindow L S x q)) (Replica.bm_comp Fb (history_window_measurable L S x))
    have win := wilson_history_window_integral μ Lr Lb L F Fb S x
    rw [e] at win
    exact pre.trans win
  simp_rw [collapse]
  exact (recur S).2

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section

variable {a : Axis} {n : Side}

set_option maxHeartbeats 1600000 in
/-- Time stationarity of the actual two-sheet Wilson history: any window
of `L+1` paired slices, at any start `S` and with any future padding `M`,
has exactly the law of the paired history of length `L`. -/
theorem wilson_stationary_pair_window_law {β : ℝ} (hβ : 0 ≤ β) (L S M : ℕ)
    {F : (Fin (L+1) → WilsonSlicePair a n) → ℝ} (Fb : BM F) :
    let pref : Fin (L+S) → Fin (L+S+M) := Fin.castLE (Nat.le_add_right (L+S) M)
    (∫ w, F (historyWindow L S w.1 (w.2 ∘ pref)) ∂wilsonStationaryPairPathLaw β (L+S+M)) =
      ∫ w, F (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2) ∂wilsonStationaryPairPathLaw β L := by
  intro pref
  let ν := trans n SUtwo a
  let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  let hk := temporal_kernel_bounds (a := a) (n := n) hβ
  let D := collar_pair_ground G
  have symm (x y : WilsonSlicePair a n) : collarPairKernel K x y = collarPairKernel K y x := by
    have s (x y : Leaf SUtwo a n) : K x y = K y x := by
      simpa only [inv_one] using (Slice.weight_reflect a β x y 1).symm
    unfold collarPairKernel
    rw [s x.1 y.1,s x.2 y.2]
  have row : rowDensity (ν.prod ν) (collarPairKernel K) (collarPairGround (top ν (heatR a β))) =
      wilsonDirectPairRow β := by
    funext p q
    rw [collar_pair_row G]
    unfold wilsonDirectPairRow
    rw [temporal_row_ground_density,temporal_row_ground_density]
  have station := D.vacuum_history_window_mean (collar_pair_bounds hk) symm L Fb S M
  dsimp only at station
  rw [row,collar_pair_vacuum_law G] at station
  have wm : Measurable (fun w : WilsonSlicePair a n × (Fin (L+S+M) → WilsonSlicePair a n) =>
      historyWindow L S w.1 (w.2 ∘ pref)) := by
    apply measurable_pi_lambda
    intro i
    unfold historyWindow
    generalize (⟨S+i.val,_⟩ : Fin (L+S+1)) = t
    induction t using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply (pref j)).comp measurable_snd
  have cm : Measurable (fun w : WilsonSlicePair a n × (Fin L → WilsonSlicePair a n) =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2) := by
    apply measurable_pi_lambda
    intro j
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  rw [wilson_stationary_pair_path_integral hβ (Replica.bm_comp Fb wm),
    wilson_stationary_pair_path_integral hβ (Replica.bm_comp Fb cm)]
  exact station

end

end Foundations.Substitutions.WilsonTick
