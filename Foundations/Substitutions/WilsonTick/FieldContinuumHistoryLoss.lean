import Foundations.Substitutions.WilsonTick.FieldContinuumTransport
import Foundations.Substitutions.WilsonTick.ReturnCutLoss
import Foundations.Substitutions.WilsonTick.Chapman

/-! A path integral for the Wilson continuum discrepancy. It keeps
the actual conditional density of every intermediate slice and
charges matched cuts to the terminal readout they remove. -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators
noncomputable section

/-- The starting point is kept separately from the (N) draws. -/
def wilsonHistoryDensity {X : Type*} (K : X → X → ℝ) {N : ℕ}
    (x : X) (q : Fin N → X) : ℝ :=
  ∏ i : Fin N, K (Fin.cons (α := fun _ => X) x q i.castSucc) (Fin.cons (α := fun _ => X) x q i.succ)

def wilsonHistoryEnd {X : Type*} {N : ℕ} (x : X) (q : Fin N → X) : X :=
  Fin.cons (α := fun _ => X) x q (Fin.last N)

private theorem history_density_cons {X : Type*} (K : X → X → ℝ) {N : ℕ}
    (x y : X) (q : Fin N → X) :
    wilsonHistoryDensity K x (Fin.cons (α := fun _ => X) y q) = K x y * wilsonHistoryDensity K y q := by
  unfold wilsonHistoryDensity
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

private theorem history_end_cons {X : Type*} {N : ℕ}
    (x y : X) (q : Fin N → X) :
    wilsonHistoryEnd x (Fin.cons (α := fun _ => X) y q) = wilsonHistoryEnd y q := by
  unfold wilsonHistoryEnd
  rfl

private theorem history_node_measurable {X : Type*} [MeasurableSpace X] {N : ℕ} (x : X)
    (i : Fin (N + 1)) : Measurable (fun q : Fin N → X => Fin.cons (α := fun _ => X) x q i) := by
  induction i using Fin.cases with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

theorem history_density_bm {X : Type*} [MeasurableSpace X]
    (K : X → X → ℝ) {N : ℕ} (x : X)
    (hK : BM (Function.uncurry K)) (f : X → ℝ) (hf : BM f) :
    BM (fun q : Fin N → X => wilsonHistoryDensity K x q * f (wilsonHistoryEnd x q)) := by
  obtain ⟨hKm, B, hB⟩ := hK
  obtain ⟨hfm, C, hC⟩ := hf
  refine ⟨?_, (max 0 B)^N * C, ?_⟩
  · apply Measurable.mul
    · unfold wilsonHistoryDensity
      exact Finset.measurable_prod _ fun i _ => hKm.comp
        ((history_node_measurable x i.castSucc).prodMk (history_node_measurable x i.succ))
    · exact hfm.comp (history_node_measurable x (Fin.last N))
  · intro q
    unfold wilsonHistoryDensity
    rw [abs_mul, Finset.abs_prod]
    have hprod : (∏ i : Fin N, |K (Fin.cons (α := fun _ => X) x q i.castSucc) (Fin.cons (α := fun _ => X) x q i.succ)|) ≤
        (max 0 B)^N := by
      calc
        _ ≤ ∏ _ : Fin N, max 0 B :=
          Finset.prod_le_prod (fun i _ => abs_nonneg (K (Fin.cons (α := fun _ => X) x q i.castSucc)
          (Fin.cons (α := fun _ => X) x q i.succ))) (fun i _ => (hB (Fin.cons (α := fun _ => X) x q i.castSucc,
            Fin.cons (α := fun _ => X) x q i.succ)).trans (le_max_right _ _))
        _ = _ := by simp
    exact mul_le_mul hprod (hC _) (abs_nonneg _) (pow_nonneg (le_max_left _ _) _)

/-- Measurability of the native history when the pinned parent is
also integrated against the stationary law. -/
theorem history_density_joint_bm {X : Type*} [MeasurableSpace X]
    (K : X → X → ℝ) (hK : BM (Function.uncurry K)) (N : ℕ) :
    BM (fun p : X × (Fin N → X) => wilsonHistoryDensity K p.1 p.2) := by
  let v (j : Fin (N+1)) (p : X × (Fin N → X)) :=
    Fin.cons (α := fun _ => X) p.1 p.2 j
  have vm (j) : Measurable (v j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  obtain ⟨hm,C,hC⟩ := hK
  refine ⟨Finset.measurable_prod _ (fun j _ => hm.comp
    ((vm j.castSucc).prodMk (vm j.succ))), (max 0 C)^N, fun p => ?_⟩
  change |∏ j : Fin N, K (v j.castSucc p) (v j.succ p)| ≤ _
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod (f := fun j : Fin N => |K (v j.castSucc p) (v j.succ p)|)
    (g := fun _ => max 0 C) (fun _ _ => abs_nonneg _) (fun j _ =>
      (hC (v j.castSucc p,v j.succ p)).trans (le_max_right _ _))).trans_eq (by simp)

/-- A bounded Markov-weighted history integrates to the actual
iterated operator, including its terminal observable. -/
theorem wilson_history_integral {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (hK : BM (Function.uncurry K)) (f : X → ℝ) (hf : BM f) (N : ℕ) (x : X) :
    (∫ q : Fin N → X, wilsonHistoryDensity K x q * f (wilsonHistoryEnd x q)
      ∂(Measure.pi fun _ => μ)) =
      ((fun g z => ∫ y, K z y * g y ∂μ)^[N]) f x := by
  induction N generalizing x with
  | zero =>
    rw [integral_unique]
    simp [wilsonHistoryDensity, wilsonHistoryEnd]
  | succ N ih =>
    let F := fun q : Fin (N+1) → X => wilsonHistoryDensity K x q * f (wilsonHistoryEnd x q)
    have b := history_density_bm K x hK f hf (N := N+1)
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
    simp only [Function.comp_apply, he, F, history_density_cons, history_end_cons, mul_assoc, integral_const_mul, ih,
      Function.iterate_succ_apply']

/-- The two endpoints of the final transition, including the fixed
parent when the history has only one transition. -/
def wilsonHistoryFinalPair {X : Type*} {N : ℕ} (x : X) (q : Fin (N+1) → X) : X × X :=
  (Fin.cons (α := fun _ => X) x q (Fin.last N).castSucc,
    wilsonHistoryEnd x q)

private theorem wilson_history_peel {X : Type*} [MeasurableSpace X] [Nonempty X]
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
  simp only [Function.comp_apply, he, F, history_density_cons, mul_assoc, integral_const_mul]

private theorem history_conditional_tail_bm {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (kb : BM (Function.uncurry K)) {N : ℕ} {g : (Fin (N+1) → X) → ℝ}
    (gb : BM g) :
    BM (fun y => ∫ q, wilsonHistoryDensity K y q * g (Fin.cons (α := fun _ => X) y q)
      ∂(Measure.pi (fun _ : Fin N => μ))) := by
  let path := Measure.pi (fun _ : Fin N => μ)
  have cm : Measurable (fun p : X × (Fin N → X) => Fin.cons (α := fun _ => X) p.1 p.2) := by
    apply measurable_pi_lambda
    intro j
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have bm : BM (fun p : X × (Fin N → X) =>
      wilsonHistoryDensity K p.1 p.2 * g (Fin.cons (α := fun _ => X) p.1 p.2)) :=
    (history_density_joint_bm K kb N).mul (Replica.bm_comp gb cm)
  obtain ⟨C,hC⟩ := bm.2
  refine ⟨bm.1.stronglyMeasurable.integral_prod_right'.measurable,C,fun y => ?_⟩
  have bound : ∀ᵐ q ∂path,
      ‖wilsonHistoryDensity K y q * g (Fin.cons (α := fun _ => X) y q)‖ ≤ C :=
    Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hC (y,q)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const bound

/-- A one-row projection identity lifts to the full pinned
history, including bounded measurable selections made on the
projected path. -/
theorem wilson_history_projected_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : X → X → ℝ) (J : Y → Y → ℝ) (kb : BM (Function.uncurry K))
    (jb : BM (Function.uncurry J)) (π : X → Y) (pm : Measurable π)
    (step : ∀ (f : Y → ℝ), BM f → ∀ x,
      (∫ y, K x y * f (π y) ∂μ) = ∫ y, J (π x) y * f y ∂ν)
    (N : ℕ) (x : X) (g : (Fin N → Y) → ℝ) (gb : BM g) :
    (∫ q : Fin N → X, wilsonHistoryDensity K x q * g (fun i => π (q i))
      ∂(Measure.pi fun _ => μ)) =
      ∫ q : Fin N → Y, wilsonHistoryDensity J (π x) q * g q ∂(Measure.pi fun _ => ν) := by
  induction N generalizing x with
  | zero =>
    rw [integral_unique, integral_unique]
    have e : (fun i : Fin 0 => π ((default : Fin 0 → X) i)) = (default : Fin 0 → Y) :=
      Subsingleton.elim _ _
    simp only [wilsonHistoryDensity, Finset.univ_eq_empty, Finset.prod_empty, one_mul, e, probReal_univ, one_smul]
  | succ N ih =>
    have meas : Measurable (fun q : Fin (N+1) → X => fun i => π (q i)) :=
      measurable_pi_lambda _ fun i => pm.comp (measurable_pi_apply i)
    rw [wilson_history_peel μ K kb x (Replica.bm_comp gb meas),
      wilson_history_peel ν J jb (π x) gb]
    let F := fun y => ∫ q, wilsonHistoryDensity J y q * g (Fin.cons (α := fun _ => Y) y q)
      ∂(Measure.pi (fun _ : Fin N => ν))
    have Fb : BM F := history_conditional_tail_bm ν J jb gb
    rw [← step F Fb x]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have cm : Measurable (Fin.cons (α := fun _ => Y) (π y) : (Fin N → Y) → Fin (N+1) → Y) := by
      apply measurable_pi_lambda
      intro j
      induction j using Fin.cases with
      | zero => exact measurable_const
      | succ j => exact measurable_pi_apply j
    have he (q : Fin N → X) :
        (fun i => π (Fin.cons (α := fun _ => X) y q i)) =
          Fin.cons (α := fun _ => Y) (π y) (fun i => π (q i)) := by
      funext i
      induction i using Fin.cases <;> rfl
    simp_rw [he]
    exact congrArg (fun v => K x y * v) (ih y _ (Replica.bm_comp gb cm))

/-- The two-sheet transfer inherits a one-sheet projection. The
test can depend jointly on both children. -/
theorem projected_pair_row_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : X → X → ℝ) (J : Y → Y → ℝ) (kb : BM (Function.uncurry K))
    (jb : BM (Function.uncurry J)) (π : X → Y) (pm : Measurable π)
    (step : ∀ (f : Y → ℝ), BM f → ∀ x,
      (∫ y, K x y * f (π y) ∂μ) = ∫ y, J (π x) y * f y ∂ν)
    (f : Y × Y → ℝ) (fb : BM f) (p : X × X) :
    (∫ q : X × X, (K p.1 q.1 * K p.2 q.2) * f (π q.1, π q.2) ∂μ.prod μ) =
      ∫ q : Y × Y, (J (π p.1) q.1 * J (π p.2) q.2) * f q ∂ν.prod ν := by
  have kB (x) : BM (K x) := Replica.bm_comp kb (measurable_const.prodMk measurable_id)
  have jB (x) : BM (J x) := Replica.bm_comp jb (measurable_const.prodMk measurable_id)
  let F := fun v => ∫ y, J (π p.2) y * f (v,y) ∂ν
  have Ob : BM (fun q : Y × Y => J (π p.2) q.2 * f q) :=
    (Replica.bm_comp (jB _) measurable_snd).mul fb
  obtain ⟨C,hC⟩ := Ob.2
  have Fb : BM F := by
    refine ⟨Ob.1.stronglyMeasurable.integral_prod_right'.measurable, C, fun v => ?_⟩
    have h : ∀ᵐ y ∂ν, ‖J (π p.2) y * f (v,y)‖ ≤ C :=
      Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC (v,y)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h
  have iK : Integrable (fun q : X × X => (K p.1 q.1 * K p.2 q.2) * f (π q.1, π q.2))
      (μ.prod μ) :=
    (((Replica.bm_comp (kB _) measurable_fst).mul (Replica.bm_comp (kB _) measurable_snd)).mul
      (Replica.bm_comp fb ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)))).int
  have iJ : Integrable (fun q : Y × Y => (J (π p.1) q.1 * J (π p.2) q.2) * f q)
      (ν.prod ν) :=
    (((Replica.bm_comp (jB _) measurable_fst).mul (Replica.bm_comp (jB _) measurable_snd)).mul fb).int
  rw [integral_prod _ iK, integral_prod _ iJ]
  simp only [mul_assoc, integral_const_mul]
  have e (x : X) : (∫ y, K p.2 y * f (π x,π y) ∂μ) = F (π x) :=
    step _ (Replica.bm_comp fb (measurable_const.prodMk measurable_id)) p.2
  simp_rw [e]
  exact step F Fb p.1

/-- Retain the final collar of an actual native history before
integrating any other transitions. -/
theorem wilson_history_final_collar_integral {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (kB : BM (Function.uncurry K)) (mark : X × X → ℝ) (mb : BM mark)
    (N : ℕ) (x : X) :
    (∫ q : Fin (N+1) → X, wilsonHistoryDensity K x q * mark (wilsonHistoryFinalPair x q)
      ∂(Measure.pi fun _ => μ)) =
      ((fun g z => ∫ y, K z y * g y ∂μ)^[N]) (fun z => ∫ y, K z y * mark (z,y) ∂μ) x := by
  induction N generalizing x with
  | zero =>
    rw [wilson_history_peel μ K kB x]
    · simp only [Function.iterate_zero_apply, integral_unique]
      simp [wilsonHistoryDensity, wilsonHistoryFinalPair, wilsonHistoryEnd]
    · exact Replica.bm_comp mb
        ((history_node_measurable x (Fin.last 0).castSucc).prodMk
          (history_node_measurable x (Fin.last 1)))
  | succ N ih =>
    rw [wilson_history_peel μ K kB x]
    · have H (y : X) (q : Fin (N+1) → X) :
          wilsonHistoryFinalPair x (Fin.cons (α := fun _ => X) y q) = wilsonHistoryFinalPair y q := by
        unfold wilsonHistoryFinalPair
        rw [history_end_cons]
        have i : (Fin.last (N+1)).castSucc = ((Fin.last N).castSucc).succ := Fin.ext rfl
        rw [i, Fin.cons_succ]
      simp_rw [H, ih]
      rw [Function.iterate_succ_apply']
    · exact Replica.bm_comp mb
        ((history_node_measurable x (Fin.last (N+1)).castSucc).prodMk
          (history_node_measurable x (Fin.last (N+2))))

/-- The first and last collars are ordinary weighted transitions in
the native history integral. All intervening rows keep their original
Markov weights. -/
theorem wilson_history_two_collar_integral {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (kB : BM (Function.uncurry K))
    (entry exit : X × X → ℝ) (eb : BM entry) (xb : BM exit) (N : ℕ) (x : X) :
    (∫ q : Fin (N+2) → X, wilsonHistoryDensity K x q *
      (entry (x,q 0) * exit (wilsonHistoryFinalPair x q)) ∂(Measure.pi fun _ => μ)) =
      ∫ y, K x y * entry (x,y) *
        ((fun g z => ∫ u, K z u * g u ∂μ)^[N])
          (fun z => ∫ u, K z u * exit (z,u) ∂μ) y ∂μ := by
  rw [wilson_history_peel μ K kB x]
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have H (q : Fin (N+1) → X) :
        wilsonHistoryFinalPair x (Fin.cons (α := fun _ => X) y q) = wilsonHistoryFinalPair y q := by
      unfold wilsonHistoryFinalPair
      rw [history_end_cons]
      have i : (Fin.last (N+1)).castSucc = ((Fin.last N).castSucc).succ := Fin.ext rfl
      rw [i, Fin.cons_succ]
    simp only [Fin.cons_zero,H]
    -- Pull out the entry weight without changing the terminal mark.
    have e (q : Fin (N+1) → X) :
        wilsonHistoryDensity K y q * (entry (x,y) * exit (wilsonHistoryFinalPair y q)) =
          entry (x,y) * (wilsonHistoryDensity K y q * exit (wilsonHistoryFinalPair y q)) := by ring
    simp_rw [e, integral_const_mul, wilson_history_final_collar_integral μ K kB exit xb N y]
    ring
  · exact (Replica.bm_comp eb (measurable_const.prodMk (measurable_pi_apply 0))).mul
      (Replica.bm_comp xb ((history_node_measurable x (Fin.last (N+1)).castSucc).prodMk
        (history_node_measurable x (Fin.last (N+2)))))

/-- The two orientations of a complete physical row. This formula
works after integrating out auxiliary gauge threads. -/
def pairedRow {X : Type*} (K : X → X → ℝ) (p q : X × X) : ℝ :=
  K p.1 q.1 * K p.2 q.2

def pairedRowLogAction {X : Type*} (K : X → X → ℝ) (p q : X × X) : ℝ :=
  Real.log (pairedRow K p q) - Real.log (pairedRow K p.swap q)

theorem paired_row_cross_exp {X : Type*} {K : X → X → ℝ} (positive : ∀ x y, 0 < K x y)
    (p q : X × X) :
    pairedRow K p.swap q = Real.exp (-pairedRowLogAction K p q) * pairedRow K p q := by
  have pd : 0 < pairedRow K p q := mul_pos (positive _ _) (positive _ _)
  have pc : 0 < pairedRow K p.swap q := mul_pos (positive _ _) (positive _ _)
  unfold pairedRowLogAction
  rw [neg_sub, Real.exp_sub, Real.exp_log pc, Real.exp_log pd, div_mul_cancel₀ _ pd.ne']

/-- Only the free interior slices are exchanged. Both pins and the
whole exterior record are unchanged in the physical state space. -/
def pairedPathStripExchange {X : Type*} {N : ℕ} (s t : Fin N)
    (q : Fin N → X × X) : Fin N → X × X :=
  fun j => if s.val < j.succ.val ∧ j.succ.val ≤ t.val then (q j).swap else q j

theorem paired_path_strip_preserving {X : Type*} [MeasurableSpace X] {N : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (s t : Fin N) :
    let ν := Measure.pi (fun _ : Fin N => μ.prod μ)
    MeasurePreserving (pairedPathStripExchange s t) ν ν := by
  dsimp only
  let F (j : Fin N) (p : X × X) :=
    if s.val < j.succ.val ∧ j.succ.val ≤ t.val then p.swap else p
  refine measurePreserving_pi (fun _ : Fin N => μ.prod μ) (fun _ => μ.prod μ) (f := F) ?_
  intro j
  by_cases hj : s.val < j.succ.val ∧ j.succ.val ≤ t.val
  · simpa only [F, if_pos hj] using Measure.measurePreserving_swap (μ := μ) (ν := μ)
  · have eq : F j = @id (X × X) := by
      funext x
      simp only [F,if_neg hj,id]
    rw [eq]
    exact MeasurePreserving.id _

theorem paired_path_strip_involutive {X : Type*} {N : ℕ} (s t : Fin N) :
    Function.Involutive (pairedPathStripExchange (X := X) s t) := by
  intro q
  funext j
  unfold pairedPathStripExchange
  by_cases h : s.val < j.succ.val ∧ j.succ.val ≤ t.val <;> simp only [h, true_and, if_true, if_false, Prod.swap_swap]

theorem paired_path_strip_node {X : Type*} {N : ℕ} (p : X × X)
    (q : Fin N → X × X) (s t : Fin N) (i : Fin (N+1)) :
    let v := Fin.cons (α := fun _ => X × X) p q i
    Fin.cons (α := fun _ => X × X) p (pairedPathStripExchange s t q) i =
      if s.val < i.val ∧ i.val ≤ t.val then v.swap else v := by
  induction i using Fin.cases <;> simp [pairedPathStripExchange]

def pairedPathStripAction {X : Type*} {N : ℕ} (K : X → X → ℝ) (p : X × X)
    (q : Fin N → X × X) (s t : Fin N) : ℝ :=
  let v := Fin.cons (α := fun _ => X × X) p q
  pairedRowLogAction K (v s.castSucc) (v s.succ) +
    pairedRowLogAction K (v t.castSucc) (v t.succ)

set_option maxHeartbeats 550000 in
/-- In the fully projected history the exchange action is still the
sum of exactly two seam actions. It is the log likelihood ratio of
the physical rows, with no choice of representative on a cut. -/
theorem paired_path_strip_log_density {X : Type*} {N : ℕ} {K : X → X → ℝ}
    (positive : ∀ x y, 0 < K x y) (p : X × X) (q : Fin N → X × X)
    {s t : Fin N} (hst : s < t) :
    wilsonHistoryDensity (pairedRow K) p (pairedPathStripExchange s t q) =
      Real.exp (-pairedPathStripAction K p q s t) * wilsonHistoryDensity (pairedRow K) p q := by
  classical
  let v := Fin.cons (α := fun _ => X × X) p q
  let inside := fun i : Fin (N+1) => s.val < i.val ∧ i.val ≤ t.val
  let c := fun j : Fin N => pairedRowLogAction K (v j.castSucc) (v j.succ)
  have cut (j : Fin N) : (¬ (inside j.castSucc ↔ inside j.succ)) ↔ j = s ∨ j = t := by
    have ht : s.val < t.val := hst
    change (¬ ((s.val < j.val ∧ j.val ≤ t.val) ↔ (s.val < j.val+1 ∧ j.val+1 ≤ t.val))) ↔
      j = s ∨ j = t
    rw [← Fin.val_inj (a := j) (b := s), ← Fin.val_inj (a := j) (b := t)]
    omega
  have sr (x y : X × X) : pairedRow K x.swap y.swap = pairedRow K x y :=
    mul_comm _ _
  have cross (x y : X × X) : pairedRow K x y.swap = pairedRow K x.swap y :=
    mul_comm _ _
  have fact (j : Fin N) :
      pairedRow K
        (if inside j.castSucc then (v j.castSucc).swap else v j.castSucc)
        (if inside j.succ then (v j.succ).swap else v j.succ) =
      Real.exp (-(if j = s ∨ j = t then c j else 0)) * pairedRow K (v j.castSucc) (v j.succ) := by
    by_cases hl : inside j.castSucc <;> by_cases hr : inside j.succ
    · have h := mt (cut j).2 (by simp [hl,hr])
      simp [hl,hr,h,sr]
    · have h := (cut j).1 (by simp [hl,hr])
      rw [if_pos hl, if_neg hr, if_pos h]
      exact paired_row_cross_exp positive _ _
    · have h := (cut j).1 (by simp [hl,hr])
      rw [if_neg hl, if_pos hr, if_pos h, cross]
      exact paired_row_cross_exp positive _ _
    · have h := mt (cut j).2 (by simp [hl,hr])
      simp [hl,hr,h]
  have exchanged :
      wilsonHistoryDensity (pairedRow K) p (pairedPathStripExchange s t q) =
      ∏ j : Fin N, Real.exp (-(if j = s ∨ j = t then c j else 0)) *
        pairedRow K (v j.castSucc) (v j.succ) := by
    unfold wilsonHistoryDensity
    apply Finset.prod_congr rfl
    intro j _
    rw [paired_path_strip_node p q s t j.castSucc, paired_path_strip_node p q s t j.succ]
    exact fact j
  rw [exchanged, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have eq : (∑ j : Fin N, if j = s ∨ j = t then c j else 0) = c s+c t := by
    rw [← Finset.sum_filter]
    have e : (Finset.univ.filter fun j : Fin N => j = s ∨ j = t) = {s,t} := by ext j; simp
    rw [e, Finset.sum_pair hst.ne]
  rw [eq]
  rfl


/-- Exchange ownership from one cut through the terminal readout.
The original pinned pair and the earlier slices stay fixed. -/
def pairedPathTailExchange {X : Type*} {N : ℕ} (s : Fin N)
    (q : Fin N → X × X) : Fin N → X × X :=
  fun j => if s.val ≤ j.val then (q j).swap else q j

theorem paired_path_tail_preserving {X : Type*} [MeasurableSpace X] {N : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Fin N) :
    let ν := Measure.pi (fun _ : Fin N => μ.prod μ)
    MeasurePreserving (pairedPathTailExchange s) ν ν := by
  dsimp only
  let F (j : Fin N) (p : X × X) := if s.val ≤ j.val then p.swap else p
  refine measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ.prod μ) (f := F) ?_
  intro j
  by_cases hj : s.val ≤ j.val
  · simpa only [F,if_pos hj] using Measure.measurePreserving_swap (μ := μ) (ν := μ)
  · have eq : F j = @id (X × X) := by
      funext p
      simp only [F,if_neg hj,id]
    rw [eq]
    exact MeasurePreserving.id _

theorem paired_path_tail_node {X : Type*} {N : ℕ} (p : X × X) (q : Fin N → X × X)
    (s : Fin N) (i : Fin (N+1)) :
    let v := Fin.cons (α := fun _ => X × X) p q i
    Fin.cons (α := fun _ => X × X) p (pairedPathTailExchange s q) i =
      if s.val < i.val then v.swap else v := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [Fin.cons_succ,pairedPathTailExchange,Fin.val_succ, Nat.lt_succ_iff]

theorem paired_path_tail_terminal {X : Type*} {N : ℕ} (p : X × X)
    (q : Fin N → X × X) (s : Fin N) :
    wilsonHistoryEnd p (pairedPathTailExchange s q) = (wilsonHistoryEnd p q).swap := by
  unfold wilsonHistoryEnd
  have hs : s.val < (Fin.last N).val := s.isLt
  rw [paired_path_tail_node p q s (Fin.last N), if_pos hs]

def pairedPathTailAction {X : Type*} {N : ℕ} (K : X → X → ℝ) (p : X × X)
    (q : Fin N → X × X) (s : Fin N) : ℝ :=
  let v := Fin.cons (α := fun _ => X × X) p q
  pairedRowLogAction K (v s.castSucc) (v s.succ)

/-- Flipping the terminal sheets leaves only one likelihood
charge. All subsequent rows exchange both of their arguments. -/
theorem paired_path_tail_log_density {X : Type*} {N : ℕ} {K : X → X → ℝ}
    (positive : ∀ x y, 0 < K x y) (p : X × X) (q : Fin N → X × X) (s : Fin N) :
    wilsonHistoryDensity (pairedRow K) p (pairedPathTailExchange s q) =
      Real.exp (-pairedPathTailAction K p q s) * wilsonHistoryDensity (pairedRow K) p q := by
  classical
  let v := Fin.cons (α := fun _ => X × X) p q
  let A := fun j : Fin N => pairedRowLogAction K (v j.castSucc) (v j.succ)
  have sx (x y : X × X) : pairedRow K x.swap y.swap = pairedRow K x y := mul_comm _ _
  have cross (x y : X × X) : pairedRow K x y.swap = pairedRow K x.swap y := mul_comm _ _
  have step (j : Fin N) :
      pairedRow K (Fin.cons (α := fun _ => X × X) p (pairedPathTailExchange s q) j.castSucc)
          (Fin.cons (α := fun _ => X × X) p (pairedPathTailExchange s q) j.succ) =
        Real.exp (-(if j = s then A j else 0)) * pairedRow K (v j.castSucc) (v j.succ) := by
    rw [paired_path_tail_node,paired_path_tail_node]
    change pairedRow K
      (if s.val < j.castSucc.val then (v j.castSucc).swap else v j.castSucc)
      (if s.val < j.succ.val then (v j.succ).swap else v j.succ) = _
    rcases lt_trichotomy j.val s.val with lt | eq | gt
    · have h : j ≠ s := fun e => by subst j; omega
      have h₁ : ¬ s.val < j.castSucc.val := by simpa only [Fin.val_castSucc] using (not_lt_of_ge lt.le)
      have h₂ : ¬ s.val < j.succ.val := by simp only [Fin.val_succ]; omega
      rw [if_neg h₁,if_neg h₂,if_neg h,neg_zero,Real.exp_zero,one_mul]
    · have e : j = s := Fin.ext eq
      subst j
      have h₁ : ¬ s.val < s.castSucc.val := lt_irrefl _
      have h₂ : s.val < s.succ.val := Nat.lt_succ_self _
      rw [if_neg h₁,if_pos h₂,if_pos rfl,cross]
      exact paired_row_cross_exp positive _ _
    · have h : j ≠ s := fun e => by subst j; omega
      have h₁ : s.val < j.castSucc.val := gt
      have h₂ : s.val < j.succ.val := by simp only [Fin.val_succ]; omega
      rw [if_pos h₁,if_pos h₂,if_neg h,neg_zero,Real.exp_zero,one_mul,sx]
  unfold wilsonHistoryDensity
  simp_rw [step]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib,
    Finset.sum_ite_eq' Finset.univ s]
  simp [pairedPathTailAction,A,v]


private theorem history_density_snoc {X : Type*} (K : X → X → ℝ) {N : ℕ}
    (p y : X) (q : Fin N → X) :
    wilsonHistoryDensity K p (Fin.snoc (α := fun _ => X) q y) =
      wilsonHistoryDensity K p q * K (wilsonHistoryEnd p q) y := by
  unfold wilsonHistoryDensity wilsonHistoryEnd
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.cons_snoc_eq_snoc_cons,← Fin.castSucc_succ,
    Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]

/-- Removing the final normalized row preserves every measurable
test of the earlier history. -/
theorem wilson_history_drop_last_integral {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (kb : BM (Function.uncurry K)) (one : ∀ x, (∫ y, K x y ∂μ) = 1)
    {N : ℕ} (p : X) (h : (Fin N → X) → ℝ) (hb : BM h) :
    (∫ q : Fin (N+1) → X, wilsonHistoryDensity K p q *
      h (fun j => q j.castSucc) ∂Measure.pi (fun _ => μ)) =
      ∫ q : Fin N → X, wilsonHistoryDensity K p q * h q
        ∂Measure.pi (fun _ => μ) := by
  let ν := Measure.pi (fun _ : Fin N => μ)
  let ν' := Measure.pi (fun _ : Fin (N+1) => μ)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => X) (Fin.last N)
  have mp : MeasurePreserving E ν' (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last N)
  let F := fun q : Fin (N+1) → X => wilsonHistoryDensity K p q *
    h (fun j => q j.castSucc)
  let G := fun w : X × (Fin N → X) =>
    (wilsonHistoryDensity K p w.2 * h w.2) *
      K (wilsonHistoryEnd p w.2) w.1
  have ee (w : X × (Fin N → X)) : E.symm w = Fin.snoc (α := fun _ => X) w.2 w.1 := by
    apply E.injective
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · exact (Fin.snoc_last (α := fun _ => X) w.1 w.2).symm
    · funext j
      change w.2 j = Fin.snoc (α := fun _ => X) w.2 w.1 ((Fin.last N).succAbove j)
      rw [Fin.succAbove_last_apply,Fin.snoc_castSucc]
  have test (w) : F (E.symm w) = G w := by
    unfold F G
    rw [ee,history_density_snoc]
    simp only [Fin.snoc_castSucc]
    ring
  have db : BM (wilsonHistoryDensity (N := N) K p) := by
    have b := history_density_bm K p kb (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have mb : BM (fun q : Fin N → X => wilsonHistoryDensity K p q * h q) := db.mul hb
  have em : Measurable (wilsonHistoryEnd (N := N) p) :=
    history_node_measurable p (Fin.last N)
  have gB : BM G := (Replica.bm_comp mb measurable_snd).mul
    (Replica.bm_comp kb ((em.comp measurable_snd).prodMk measurable_fst))
  change (∫ q, F q ∂ν') = _
  rw [← mp.symm.integral_comp E.symm.measurableEmbedding F]
  simp_rw [test]
  rw [integral_prod_symm _ gB.int]
  have row (q : Fin N → X) : (∫ y, G (y,q) ∂μ) =
      wilsonHistoryDensity K p q*h q := by
    change (∫ y, (wilsonHistoryDensity K p q*h q) *
      K (wilsonHistoryEnd p q) y ∂μ) = _
    rw [integral_const_mul,one,mul_one]
  simp_rw [row]
  rfl


/-- Hold the readout one step before the endpoint. Integrating the
last row restores its entire law. This permits a local ownership
cut to close after the readout without charging the terminal vacuum. -/
theorem wilson_history_penultimate_integral {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (kb : BM (Function.uncurry K)) (one : ∀ x, (∫ y, K x y ∂μ) = 1)
    {N : ℕ} (p : X) (h : X → ℝ) (hb : BM h) :
    (∫ q : Fin (N+1) → X, wilsonHistoryDensity K p q *
      h (Fin.cons (α := fun _ => X) p q (Fin.last N).castSucc) ∂Measure.pi (fun _ => μ)) =
      ∫ q : Fin N → X, wilsonHistoryDensity K p q * h (wilsonHistoryEnd p q)
        ∂Measure.pi (fun _ => μ) := by
  have m : Measurable (wilsonHistoryEnd (N := N) p) :=
    history_node_measurable p (Fin.last N)
  have e (q : Fin (N+1) → X) :
      wilsonHistoryEnd p (fun j : Fin N => q j.castSucc) =
        Fin.cons (α := fun _ => X) p q (Fin.last N).castSucc := by
    unfold wilsonHistoryEnd
    generalize (Fin.last N) = i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have s := wilson_history_drop_last_integral μ K kb one p
    (fun q => h (wilsonHistoryEnd p q)) (Replica.bm_comp hb m)
  simp_rw [e] at s
  exact s


/-- Any finite padding after a fixed prefix leaves the actual
law of that prefix unchanged. -/
theorem wilson_history_prefix_integral {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (kb : BM (Function.uncurry K)) (one : ∀ x, (∫ y, K x y ∂μ) = 1)
    (N M : ℕ) (p : X) (h : (Fin N → X) → ℝ) (hb : BM h) :
    let cut : Fin N → Fin (N+M) := Fin.castLE (Nat.le_add_right N M)
    (∫ q : Fin (N+M) → X, wilsonHistoryDensity K p q * h (q ∘ cut)
      ∂Measure.pi (fun _ => μ)) =
      ∫ q : Fin N → X, wilsonHistoryDensity K p q * h q ∂Measure.pi (fun _ => μ) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    intro cut
    let prev : Fin N → Fin (N+M) := Fin.castLE (Nat.le_add_right N M)
    have pm : Measurable (fun q : Fin (N+M) → X => q ∘ prev) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (prev j)
    have peel := wilson_history_drop_last_integral μ K kb one p
      (fun q : Fin (N+M) → X => h (q ∘ prev)) (Replica.bm_comp hb pm)
    have e (q : Fin (N+M+1) → X) :
        (fun j : Fin (N+M) => q j.castSucc) ∘ prev = q ∘ cut := by
      funext i
      change q (prev i).castSucc = q (cut i)
      exact congrArg q (Fin.ext rfl)
    simp_rw [e] at peel
    exact peel.trans ih

/-- Keep the earlier history and read the last physical child.
The conditional average uses the actual last Wilson row. -/
theorem wilson_history_last_weighted_integral {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (kb : BM (Function.uncurry K))
    {N : ℕ} (p : X) (h : (Fin N → X) → ℝ) (hb : BM h) (f : X → ℝ) (fb : BM f) :
    (∫ q : Fin (N+1) → X, wilsonHistoryDensity K p q *
      h (fun j => q j.castSucc)*f (wilsonHistoryEnd p q) ∂Measure.pi (fun _ => μ)) =
      ∫ q : Fin N → X, wilsonHistoryDensity K p q * h q *
        (∫ y, K (wilsonHistoryEnd p q) y*f y ∂μ) ∂Measure.pi (fun _ => μ) := by
  let ν := Measure.pi (fun _ : Fin N => μ)
  let ν' := Measure.pi (fun _ : Fin (N+1) => μ)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => X) (Fin.last N)
  have mp : MeasurePreserving E ν' (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last N)
  let F := fun q : Fin (N+1) → X => wilsonHistoryDensity K p q *
    h (fun j => q j.castSucc)*f (wilsonHistoryEnd p q)
  let G := fun w : X × (Fin N → X) =>
    (wilsonHistoryDensity K p w.2 * h w.2) *
      (K (wilsonHistoryEnd p w.2) w.1*f w.1)
  have ee (w : X × (Fin N → X)) : E.symm w = Fin.snoc (α := fun _ => X) w.2 w.1 := by
    apply E.injective
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · exact (Fin.snoc_last (α := fun _ => X) w.1 w.2).symm
    · funext j
      change w.2 j = Fin.snoc (α := fun _ => X) w.2 w.1 ((Fin.last N).succAbove j)
      rw [Fin.succAbove_last_apply,Fin.snoc_castSucc]
  have test (w) : F (E.symm w) = G w := by
    unfold F G
    rw [ee,history_density_snoc]
    simp only [wilsonHistoryEnd,Fin.cons_snoc_eq_snoc_cons,Fin.snoc_last,Fin.snoc_castSucc]
    ring
  have db : BM (wilsonHistoryDensity (N := N) K p) := by
    have b := history_density_bm K p kb (fun _ : X => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have mb : BM (fun q : Fin N → X => wilsonHistoryDensity K p q * h q) := db.mul hb
  have em : Measurable (wilsonHistoryEnd (N := N) p) :=
    history_node_measurable p (Fin.last N)
  have gB : BM G := (Replica.bm_comp mb measurable_snd).mul
    ((Replica.bm_comp kb ((em.comp measurable_snd).prodMk measurable_fst)).mul
      (Replica.bm_comp fb measurable_fst))
  change (∫ q, F q ∂ν') = _
  rw [← mp.symm.integral_comp E.symm.measurableEmbedding F]
  simp_rw [test]
  rw [integral_prod_symm _ gB.int]
  simp_rw [G,integral_const_mul]
  rfl

set_option maxHeartbeats 800000 in
/-- A weight on the old prefix and a terminal read commute with
appending the original physical rows between them. -/
theorem wilson_history_prefix_terminal_integral {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (kb : BM (Function.uncurry K))
    (N M : ℕ) (p : X) (h : (Fin N → X) → ℝ) (hb : BM h) (f : X → ℝ) (fb : BM f) :
    let cut : Fin N → Fin (N+M) := Fin.castLE (Nat.le_add_right N M)
    let P (g : X → ℝ) (x : X) := ∫ y,K x y*g y ∂μ
    (∫ q : Fin (N+M) → X, wilsonHistoryDensity K p q * h (q ∘ cut)*f (wilsonHistoryEnd p q)
      ∂Measure.pi (fun _ => μ)) =
      ∫ q : Fin N → X, wilsonHistoryDensity K p q * h q *
        ((P^[M]) f) (wilsonHistoryEnd p q) ∂Measure.pi (fun _ => μ) := by
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    intro cut P
    let prev : Fin N → Fin (N+M) := Fin.castLE (Nat.le_add_right N M)
    have pm : Measurable (fun q : Fin (N+M) → X => q ∘ prev) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (prev j)
    have peel := wilson_history_last_weighted_integral μ K kb p
      (fun q : Fin (N+M) → X => h (q ∘ prev)) (Replica.bm_comp hb pm) f fb
    have e (q : Fin (N+M+1) → X) : (fun j : Fin (N+M) => q j.castSucc) ∘ prev = q ∘ cut := by
      funext i
      change q (prev i).castSucc = q (cut i)
      exact congrArg q (Fin.ext rfl)
    simp_rw [e] at peel
    have pf : BM (P f) := by
      have joint : BM (fun u : X × X => K u.1 u.2*f u.2) :=
        kb.mul (Replica.bm_comp fb measurable_snd)
      obtain ⟨C,bound⟩ := joint.2
      refine ⟨joint.1.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
      have a : BM (fun y : X => K x y*f y) :=
        Replica.bm_comp joint (measurable_const.prodMk measurable_id)
      have t := integral_mono (μ := μ) (a.int.abs) (integrable_const C) (fun y => bound (x,y))
      exact abs_integral_le_integral_abs.trans (by simpa only [integral_const,probReal_univ,one_smul] using t)
    change _ = ∫ q : Fin (N+M) → X, wilsonHistoryDensity K p q*h (q ∘ prev)*
      P f (wilsonHistoryEnd p q) ∂Measure.pi (fun _ => μ) at peel
    change (∫ q : Fin (N+M+1) → X, wilsonHistoryDensity K p q*h (q ∘ cut)*
      f (wilsonHistoryEnd p q) ∂Measure.pi (fun _ => μ)) = _
    rw [peel,ih (P f) pf]
    simp only [Function.iterate_succ_apply]
    rfl

/-- Common mass can increase when the same observation is applied to
both rows. The choice of which density pays is made on the
projected child, then pulled back to the original rows. -/
theorem projected_common_mass_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] (π : X → Y) (pm : Measurable π)
    {d e : X → ℝ} {v w : Y → ℝ} (db : BM d) (eb : BM e) (vb : BM v) (wb : BM w)
    (left : ∀ f, BM f → (∫ x, d x * f (π x) ∂μ) = ∫ y, v y * f y ∂ν)
    (right : ∀ f, BM f → (∫ x, e x * f (π x) ∂μ) = ∫ y, w y * f y ∂ν) :
    (∫ x, min (d x) (e x) ∂μ) ≤ ∫ y, min (v y) (w y) ∂ν := by
  classical
  let S := {y | v y ≤ w y}
  have Smeas : MeasurableSet S := measurableSet_le vb.1 wb.1
  let a := S.indicator (fun _ => (1 : ℝ))
  let b := Sᶜ.indicator (fun _ => (1 : ℝ))
  have ba : BM a := by
    refine ⟨measurable_const.indicator Smeas, 1, fun y => ?_⟩
    by_cases hy : y ∈ S <;> simp [a,hy,Set.indicator_of_mem,Set.indicator_of_notMem]
  have bb : BM b := by
    refine ⟨measurable_const.indicator Smeas.compl, 1, fun y => ?_⟩
    by_cases hy : y ∈ Sᶜ <;> simp [b,hy,Set.indicator_of_mem,Set.indicator_of_notMem]
  have point (x) : min (d x) (e x) ≤ d x * a (π x) + e x * b (π x) := by
    by_cases hx : π x ∈ S
    · rw [show a (π x) = 1 from Set.indicator_of_mem hx _,
        show b (π x) = 0 from Set.indicator_of_notMem (show π x ∉ Sᶜ from fun h => h hx) _, mul_one, mul_zero, add_zero]
      exact min_le_left _ _
    · rw [show a (π x) = 0 from Set.indicator_of_notMem hx _,
        show b (π x) = 1 from Set.indicator_of_mem hx _, mul_zero, mul_one, zero_add]
      exact min_le_right _ _
  have I := integral_mono (μ := μ) (db.int.inf eb.int)
    (((db.mul (Replica.bm_comp ba pm)).int).add (eb.mul (Replica.bm_comp bb pm)).int) point
  change (∫ x, min (d x) (e x) ∂μ) ≤ ∫ x, d x * a (π x) + e x * b (π x) ∂μ at I
  rw [integral_add (f := fun x => d x * a (π x)) (g := fun x => e x * b (π x))
    (db.mul (Replica.bm_comp ba pm)).int (eb.mul (Replica.bm_comp bb pm)).int,
    left a ba, right b bb, ← integral_add (vb.mul ba).int (wb.mul bb).int] at I
  refine I.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
  change v y*a y + w y*b y = min (v y) (w y)
  by_cases hy : y ∈ S
  · rw [show a y = 1 from Set.indicator_of_mem hy _,
      show b y = 0 from Set.indicator_of_notMem (show y ∉ Sᶜ from fun h => h hy) _, mul_one, mul_zero,
      add_zero, min_eq_left hy]
  · rw [show a y = 0 from Set.indicator_of_notMem hy _,
      show b y = 1 from Set.indicator_of_mem hy _, mul_zero, mul_one, zero_add,
      min_eq_right (le_of_not_ge hy)]

variable {n : Side} {a : Axis}

abbrev WilsonSlicePair (a : Axis) (n : Side) := Leaf SUtwo a n × Leaf SUtwo a n

def wilsonDirectPairRow (β : ℝ) (p q : WilsonSlicePair a n) : ℝ :=
  temporalRow β p.1 q.1 * temporalRow β p.2 q.2

/-- Match budget accumulated along the actual temporal seams. -/
def wilsonHistoryMatchBudget (β : ℝ) {N : ℕ} (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) : ℝ :=
  ∑ j : Fin N,
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    Real.exp (-(max 0 (β * stripContact X.1 X.2 Y.1 Y.2)))

theorem wilson_unmatched_history_density_bound {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    wilsonHistoryDensity
      (unmatchedPair (trans n SUtwo a) (fun X Y => Slice.weight a β X Y 1)
        (top (trans n SUtwo a) (heatR a β))) p q ≤
      wilsonHistoryDensity (wilsonDirectPairRow β) p q *
        Real.exp (-wilsonHistoryMatchBudget β p q) := by
  let contact := fun j : Fin N =>
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    β * stripContact X.1 X.2 Y.1 Y.2
  have each (X Y : WilsonSlicePair a n) : 0 ≤ wilsonDirectPairRow β X Y := by
    unfold wilsonDirectPairRow
    simp_rw [temporal_row_ground_density]
    exact mul_nonneg
      ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)
      ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)
  unfold wilsonHistoryDensity
  simp_rw [temporal_unmatched_cut hβ]
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (cut_retention_product_bound Finset.univ contact)
    (Finset.prod_nonneg fun _ _ => each _ _)

set_option maxHeartbeats 1400000 in
theorem direct_pair_row_bm {β : ℝ} (hβ : 0 ≤ β) :
    BM (Function.uncurry (wilsonDirectPairRow (n := n) (a := a) β)) := by
  let F := fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2
  let l := fun p : WilsonSlicePair a n × WilsonSlicePair a n => (p.1.1, p.2.1)
  let r := fun p : WilsonSlicePair a n × WilsonSlicePair a n => (p.1.2, p.2.2)
  have hl : Measurable l := measurable_fst.fst.prodMk measurable_snd.fst
  have hr : Measurable r := measurable_fst.snd.prodMk measurable_snd.snd
  have b : BM F := temporal_row_bm_joint hβ
  change BM (fun p => F (l p) * F (r p))
  exact (Replica.bm_comp b hl).mul (Replica.bm_comp b hr)

theorem direct_path_nonneg {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    0 ≤ wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  apply Finset.prod_nonneg
  intro i _
  unfold wilsonDirectPairRow
  simp_rw [temporal_row_ground_density]
  exact mul_nonneg
    ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)
    ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)

/-- The direct product of the two temporal histories is a probability
density. Weighted moments therefore use the original conditional law
tilted only by the terminal discrepancy. -/
theorem wilson_direct_history_mass {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (p : WilsonSlicePair a n) :
    let μ := (trans n SUtwo a).prod (trans n SUtwo a)
    ∫ q : Fin N → WilsonSlicePair a n, wilsonHistoryDensity (wilsonDirectPairRow β) p q
      ∂(Measure.pi fun _ => μ) = 1 := by
  intro μ
  let T := fun (g : WilsonSlicePair a n → ℝ) z =>
    ∫ q, wilsonDirectPairRow β z q * g q ∂μ
  have row (z : WilsonSlicePair a n) : ∫ q, wilsonDirectPairRow β z q ∂μ = 1 := by
    unfold wilsonDirectPairRow
    rw [integral_prod_mul, temporal_row_normalized hβ, temporal_row_normalized hβ, mul_one]
  have hn (m : ℕ) : (T^[m]) (fun _ => (1 : ℝ)) = fun _ => 1 := by
    induction m with
    | zero => rfl
    | succ m hm =>
      rw [Function.iterate_succ_apply', hm]
      funext z
      change (∫ q, wilsonDirectPairRow β z q * 1 ∂μ) = 1
      simpa only [mul_one] using row z
  have eq := wilson_history_integral μ (wilsonDirectPairRow β) (direct_pair_row_bm hβ)
    (fun _ => (1 : ℝ)) (BM.const 1) N p
  simp only [mul_one] at eq
  rw [eq]
  exact congrFun (hn N) p

/-- Relative loss in one actual Wilson block. Histories with match
budget at least (b) surrender at least (1-e^{-b}) times their
direct weight multiplied by the terminal discrepancy. -/
theorem wilson_history_weighted_loss {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) {D : WilsonSlicePair a n → ℝ}
    (hD : BM D) (positive : ∀ z, 0 ≤ D z)
    (E : Set (Fin N → WilsonSlicePair a n)) (hE : MeasurableSet E)
    {b : ℝ} (good : ∀ q ∈ E, b ≤ wilsonHistoryMatchBudget β p q) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let T := pairStep μ (fun X Y => Slice.weight a β X Y 1) h
    let law := Measure.pi (fun _ : Fin N => μ.prod μ)
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      D (wilsonHistoryEnd p q)
    (T^[N]) D p + (1 - Real.exp (-b)) * (∫ q in E, W q ∂law) ≤ ∫ q, W q ∂law := by
  intro μ h T law W
  let K := unmatchedPair μ (fun X Y => Slice.weight a β X Y 1) h
  let M := fun q : Fin N → WilsonSlicePair a n => wilsonHistoryDensity K p q * D (wilsonHistoryEnd p q)
  let loss := 1 - Real.exp (-b)
  have Km : BM (Function.uncurry K) :=
    (temporal_kernel_ground hβ).unmatched_pair_bm (temporal_kernel_bounds hβ)
  have eq : (∫ q, M q ∂law) = (T^[N]) D p :=
    wilson_history_integral (μ.prod μ) K Km D hD N p
  have wi : Integrable W law := (history_density_bm _ _ (direct_pair_row_bm hβ) _ hD).int
  have mi : Integrable M law := (history_density_bm _ _ Km _ hD).int
  have eInt : Integrable (E.indicator W) law := wi.indicator hE
  have hi := integral_mono (mi.add (eInt.const_mul loss)) wi (fun q => by
    have nonneg : 0 ≤ W q := mul_nonneg (direct_path_nonneg hβ p q) (positive _)
    have hm : M q ≤ W q * Real.exp (-wilsonHistoryMatchBudget β p q) := by
      have hd := mul_le_mul_of_nonneg_right (wilson_unmatched_history_density_bound hβ p q)
        (positive (wilsonHistoryEnd p q))
      exact hd.trans_eq (by unfold W; ring)
    change M q + loss * E.indicator W q ≤ W q
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq]
      have hb' := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (good q hq))) nonneg
      dsimp only [loss]
      nlinarith only [hm, hb']
    · rw [Set.indicator_of_notMem hq, mul_zero, add_zero]
      have pos : 0 ≤ wilsonHistoryMatchBudget β p q :=
        Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      exact hm.trans (mul_le_of_le_one_right nonneg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos))))
  simp only [Pi.add_apply] at hi
  rw [integral_add mi (eInt.const_mul loss), integral_const_mul, integral_indicator hE, eq] at hi
  exact hi


private theorem cut_budget_quadratic (s t : ℝ) (hs : 0 ≤ s) :
    2 * t * s - t^2 * (s + s^2) ≤ 1 - Real.exp (-s) := by
  have h : 0 < 1 + s := by linarith
  have h₁ : Real.exp (-s) ≤ 1 / (1 + s) := by
    apply (le_div_iff₀ h).mpr
    rw [Real.exp_neg]
    have e := Real.add_one_le_exp s
    calc
      _ = (1+s) / Real.exp s := by rw [inv_mul_eq_div]
      _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (by linarith)
  have h₂ : (2 * t * s - t^2 * (s + s^2)) ≤ s / (1+s) := by
    apply (le_div_iff₀ h).mpr
    nlinarith only [mul_nonneg hs (sq_nonneg (1 - t * (1+s)))]
  refine h₂.trans ?_
  have hs' : s / (1+s) = 1 - 1 / (1+s) := by field_simp; ring
  rw [hs']
  linarith only [h₁]

/-- Two weighted moments of any lower estimate of the physical match
budget suffice to pay for the loss of terminal discrepancy. The free
parameter permits use of an explicit computable bound on the moments. -/
theorem wilson_history_moment_loss {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) {D : WilsonSlicePair a n → ℝ}
    (hD : BM D) (positive : ∀ z, 0 ≤ D z)
    (S : (Fin N → WilsonSlicePair a n) → ℝ) (hS : BM S)
    (budget : ∀ q, 0 ≤ S q ∧ S q ≤ wilsonHistoryMatchBudget β p q) (t : ℝ) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let T := pairStep μ (fun X Y => Slice.weight a β X Y 1) h
    let law := Measure.pi (fun _ : Fin N => μ.prod μ)
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      D (wilsonHistoryEnd p q)
    (T^[N]) D p + 2 * t * (∫ q, W q * S q ∂law) -
      t ^ 2 * (∫ q, W q * (S q + S q ^ 2) ∂law) ≤ ∫ q, W q ∂law := by
  intro μ h T law W
  let K := unmatchedPair μ (fun X Y => Slice.weight a β X Y 1) h
  let M := fun q : Fin N → WilsonSlicePair a n => wilsonHistoryDensity K p q * D (wilsonHistoryEnd p q)
  have Km : BM (Function.uncurry K) :=
    (temporal_kernel_ground hβ).unmatched_pair_bm (temporal_kernel_bounds hβ)
  have eq : (∫ q, M q ∂law) = (T^[N]) D p :=
    wilson_history_integral (μ.prod μ) K Km D hD N p
  have wb : BM W := history_density_bm _ _ (direct_pair_row_bm hβ) _ hD
  have mi : Integrable M law := (history_density_bm _ _ Km _ hD).int
  have wi : Integrable W law := wb.int
  have i₁ : Integrable (fun q => W q * S q) law := (wb.mul hS).int
  have i₂ : Integrable (fun q => W q * (S q + S q^2)) law := by
    refine (i₁.add ((wb.mul (hS.mul hS)).int (μ := law))).congr
      (Eventually.of_forall fun q => ?_)
    change W q * S q + W q * (S q * S q) = W q * (S q + S q ^ 2)
    rw [mul_add, pow_two]
  have hi := integral_mono ((mi.add (i₁.const_mul (2*t))).sub (i₂.const_mul (t^2))) wi
    (fun q => by
      have w0 : 0 ≤ W q := mul_nonneg (direct_path_nonneg hβ p q) (positive _)
      have hm : M q ≤ W q * Real.exp (-wilsonHistoryMatchBudget β p q) := by
        have hd := mul_le_mul_of_nonneg_right (wilson_unmatched_history_density_bound hβ p q)
          (positive (wilsonHistoryEnd p q))
        exact hd.trans_eq (by unfold W; ring)
      have h := (cut_budget_quadratic (S q) t (budget q).1).trans
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (budget q).2)) 1)
      have hh := mul_le_mul_of_nonneg_left h w0
      change M q + 2 * t * (W q * S q) - t^2 * (W q * (S q + S q^2)) ≤ W q
      nlinarith only [hm, hh])
  simp only [Pi.add_apply, Pi.sub_apply] at hi
  rw [integral_sub (f := fun q => M q + 2*t*(W q*S q)) (g := fun q => t^2*(W q*(S q+S q^2)))
    (mi.add (i₁.const_mul (2*t))) (i₂.const_mul (t^2)),
    integral_add mi (i₁.const_mul (2*t)), integral_const_mul, integral_const_mul, eq] at hi
  exact hi


/-- A cutoff-independent fraction of the transported discrepancy is
removed if the two normalized match moments have common bounds.
The moments are weighted by the terminal field discrepancy. -/
theorem wilson_history_fractional_loss_from_moments {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) {D : WilsonSlicePair a n → ℝ}
    (hD : BM D) (positive : ∀ z, 0 ≤ D z)
    (S : (Fin N → WilsonSlicePair a n) → ℝ) (hS : BM S)
    (budget : ∀ q, 0 ≤ S q ∧ S q ≤ wilsonHistoryMatchBudget β p q) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 < B) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let T := pairStep μ (fun X Y => Slice.weight a β X Y 1) h
    let law := Measure.pi (fun _ : Fin N => μ.prod μ)
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      D (wilsonHistoryEnd p q)
    r * (∫ q, W q ∂law) ≤ (∫ q, W q * S q ∂law) →
    (∫ q, W q * (S q + S q^2) ∂law) ≤ B * (∫ q, W q ∂law) →
    (T^[N]) D p ≤ (1 - r^2 / B) * (∫ q, W q ∂law) := by
  intro μ h T law W h₁ h₂
  let t := r / B
  have ht : 0 ≤ t := div_nonneg hr hB.le
  have h := wilson_history_moment_loss hβ p hD positive S hS budget t
  change (T^[N]) D p + 2 * t * (∫ q, W q * S q ∂law) -
    t^2 * (∫ q, W q * (S q + S q^2) ∂law) ≤ ∫ q, W q ∂law at h
  have e₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*t by positivity)
  have e₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)
  have eq : 2*t*r - t^2*B = r^2 / B := by
    unfold t
    field_simp [hB.ne']
    ring
  have lower := show (T^[N]) D p + (2*t*r - t^2*B) * (∫ q, W q ∂law) ≤ ∫ q, W q ∂law from
    by linarith only [h, e₁, e₂]
  rw [eq] at lower
  linarith only [lower]


end
end Foundations.Substitutions.WilsonTick
