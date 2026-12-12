import Foundations.Substitutions.WilsonTick.FieldContinuumHistoryLoss

/-! A prescribed thermal return in the native Wilson history pays a
common descendant mass. The receipt is weighted by the terminal
physical distinction. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Bridge Orient Doeblin
open scoped Quaternion BigOperators

noncomputable section

variable {a : Axis} {n : Side}

/-- The thermal squared disagreement on the source or descendant
collar at one cut. -/
def thermalCollarDistance (β : ℝ) (C : Finset (Tile a n)) (X W : Leaf SUtwo a n) : ℝ :=
  β * ∑ e ∈ C, ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖^2

theorem thermal_collar_distance_nonneg {β : ℝ} (hβ : 0 ≤ β) (C : Finset (Tile a n))
    (X W : Leaf SUtwo a n) : 0 ≤ thermalCollarDistance β C X W :=
  mul_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The signed cost sees only links where both sides of the cut
still disagree. Thermal sizes on those links multiply. -/
theorem thermal_strip_contact_bound {β : ℝ} (hβ : 0 ≤ β)
    (C : Finset (Tile a n)) (X W Y Z : Leaf SUtwo a n)
    (off : ∀ e ∉ C, X e = W e ∨ Y e = Z e) :
    β * stripContact X W Y Z ≤
      Real.sqrt (thermalCollarDistance β C X W * thermalCollarDistance β C Y Z) := by
  classical
  let dx := fun e => (lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])
  let dy := fun e => (lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])
  have e : stripContact X W Y Z = ∑ e ∈ C, inner ℝ (dx e) (dy e) := by
    unfold stripContact
    symm
    apply Finset.sum_subset (Finset.subset_univ C)
    intro e _ he
    rcases off e he with h|h <;> simp [dx,dy,h]
  have h : (∑ e ∈ C, ‖dx e‖ * ‖dy e‖)^2 ≤
      (∑ e ∈ C, ‖dx e‖^2) * ∑ e ∈ C, ‖dy e‖^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq C (fun e => ‖dx e‖) (fun e => ‖dy e‖)
  rw [e]
  calc
    _ ≤ β * ∑ e ∈ C, ‖dx e‖ * ‖dy e‖ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e _ => (le_abs_self _).trans (abs_real_inner_le_norm _ _)) hβ
    _ ≤ _ := by
      unfold thermalCollarDistance
      apply (Real.le_sqrt (by positivity) (mul_nonneg (thermal_collar_distance_nonneg hβ C X W)
        (thermal_collar_distance_nonneg hβ C Y Z))).mpr
      rw [mul_pow]
      have scaled := mul_le_mul_of_nonneg_left h (sq_nonneg β)
      calc
        _ ≤ β^2*((∑ e ∈ C, ‖dx e‖^2)*(∑ e ∈ C, ‖dy e‖^2)) := scaled
        _ = _ := by unfold thermalCollarDistance dx dy; ring

/-- A thermal return in a history supplies one explicit contribution
to the true overlap budget of its native temporal cut. -/
theorem wilson_history_budget_of_thermal_return {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (C : Finset (Tile a n)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    (∀ e ∉ C, X.1 e = X.2 e ∨ Y.1 e = Y.2 e) →
    thermalCollarDistance β C X.1 X.2 ≤ A →
    thermalCollarDistance β C Y.1 Y.2 ≤ B →
    Real.exp (-Real.sqrt (A*B)) ≤ wilsonHistoryMatchBudget β p q := by
  intro X Y off source child
  have h := thermal_strip_contact_bound hβ C X.1 X.2 Y.1 Y.2 off
  have le : β * stripContact X.1 X.2 Y.1 Y.2 ≤ Real.sqrt (A*B) :=
    h.trans (Real.sqrt_le_sqrt (mul_le_mul source child
      (thermal_collar_distance_nonneg hβ C Y.1 Y.2) hA))
  have hmax := max_le (Real.sqrt_nonneg (A*B)) le
  refine (Real.exp_le_exp.mpr (neg_le_neg hmax)).trans ?_
  let weights := fun k : Fin N =>
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q k.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q k.succ
    Real.exp (-(max 0 (β*stripContact X.1 X.2 Y.1 Y.2)))
  exact Finset.single_le_sum (f := weights) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)

/-- Existence of a thermal matched cut anywhere in a block removes
a fixed fraction of its original terminally weighted mass. The
matching cut can differ for every history. -/
theorem wilson_thermal_return_weighted_loss {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) {D : WilsonSlicePair a n → ℝ}
    (hD : BM D) (positive : ∀ z, 0 ≤ D z)
    (E : Set (Fin N → WilsonSlicePair a n)) (hE : MeasurableSet E)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (returns : ∀ q ∈ E, ∃ (j : Fin N) (C : Finset (Tile a n)),
      let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
      let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
      (∀ e ∉ C, X.1 e = X.2 e ∨ Y.1 e = Y.2 e) ∧
        thermalCollarDistance β C X.1 X.2 ≤ A ∧ thermalCollarDistance β C Y.1 Y.2 ≤ B) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let T := pairStep μ (fun X Y => Slice.weight a β X Y 1) h
    let law := Measure.pi (fun _ : Fin N => μ.prod μ)
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q * D (wilsonHistoryEnd p q)
    (T^[N]) D p + (1-Real.exp (-Real.exp (-Real.sqrt (A*B)))) * (∫ q in E, W q ∂law) ≤
      ∫ q, W q ∂law := by
  apply wilson_history_weighted_loss hβ p hD positive E hE
  intro q hq
  obtain ⟨j,C,off,source,child⟩ := returns q hq
  exact wilson_history_budget_of_thermal_return hβ p q j C hA hB off source child

/-- The temporal plaquette action read on a specified collar, in
the same temporal frame as the Wilson transfer. -/
def thermalTemporalCollarAction (β : ℝ) (C : Finset (Tile a n)) (X Y : Leaf SUtwo a n) : ℝ :=
  β * ∑ e ∈ C, SUtwo.price (connect a X Y 1 e)

/-- The descendant collar disagreement is paid by the incoming
disagreement and the two actual temporal plaquette actions. -/
theorem thermal_child_collar_from_parent_plaquettes {β : ℝ} (hβ : 0 ≤ β)
    (C : Finset (Tile a n)) (X W Y Z : Leaf SUtwo a n) :
    thermalCollarDistance β C Y Z ≤
      3*thermalCollarDistance β C X W +
        6*(thermalTemporalCollarAction β C X Y + thermalTemporalCollarAction β C W Z) := by
  let d := fun (A B : Leaf SUtwo a n) e => ‖(lift (A e) : ℍ[ℝ])-(lift (B e) : ℍ[ℝ])‖
  have face (A B : Leaf SUtwo a n) (e : Tile a n) :
      (d A B e)^2 = 2*SUtwo.price (connect a A B 1 e) := by
    unfold d connect
    simp only [Pi.one_apply,inv_one,mul_one]
    have h := price_Φ (lift (A e*(B e)⁻¹))
    rw [Φ_lift,lift_mul,lift_inv] at h
    rw [norm_sub_sq_real,lift_norm,lift_norm,Quaternion.inner_def,h]
    ring
  have pt (e : Tile a n) : (d Y Z e)^2 ≤ 3*((d X W e)^2 + (d X Y e)^2 + (d W Z e)^2) := by
    have tri : d Y Z e ≤ d X Y e+d X W e+d W Z e := by
      let y : ℍ[ℝ] := lift (Y e)
      let z : ℍ[ℝ] := lift (Z e)
      let x : ℍ[ℝ] := lift (X e)
      let w : ℍ[ℝ] := lift (W e)
      change ‖y-z‖ ≤ ‖x-y‖+‖x-w‖+‖w-z‖
      rw [norm_sub_rev x y]
      exact (by simpa only [dist_eq_norm] using
        (dist_triangle y w z).trans (add_le_add_left (dist_triangle y x w) (dist w z)))
    refine (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ?_
    nlinarith only [sq_nonneg (d X Y e-d X W e),sq_nonneg (d X Y e-d W Z e),
      sq_nonneg (d X W e-d W Z e)]
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := C) fun e _ => pt e) hβ
  have ex (e : Tile a n) : 3*((d X W e)^2 + (d X Y e)^2 + (d W Z e)^2) =
      3*(d X W e)^2 + 6*SUtwo.price (connect a X Y 1 e) + 6*SUtwo.price (connect a W Z 1 e) := by
    rw [face X Y, face W Z]
    ring
  simp_rw [ex] at h
  change β*(∑ e ∈ C, (d Y Z e)^2) ≤ _
  refine h.trans_eq ?_
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  unfold thermalCollarDistance thermalTemporalCollarAction
  ring

/-- The actual cost of a candidate cut. The signed interaction outside
its collar is retained as a separate positive charge. -/
def thermalReturnCutCost (β : ℝ) (C : Finset (Tile a n))
    (X W Y Z : Leaf SUtwo a n) : ℝ :=
  (thermalCollarDistance β C X W + thermalCollarDistance β C Y Z)/2 +
  max 0 (β*(stripContact X W Y Z - ∑ e ∈ C,
    inner ℝ ((lift (X e) : ℍ[ℝ])-(lift (W e) : ℍ[ℝ]))
      ((lift (Y e) : ℍ[ℝ])-(lift (Z e) : ℍ[ℝ]))))

theorem thermal_return_cut_cost_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (C : Finset (Tile a n)) (X W Y Z : Leaf SUtwo a n) :
    0 ≤ thermalReturnCutCost β C X W Y Z :=
  add_nonneg (div_nonneg (add_nonneg (thermal_collar_distance_nonneg hβ C X W)
    (thermal_collar_distance_nonneg hβ C Y Z)) (by norm_num)) (le_max_left _ _)

private theorem thermal_return_cut_controls_action {β : ℝ} (hβ : 0 ≤ β)
    (C : Finset (Tile a n)) (X W Y Z : Leaf SUtwo a n) :
    β * stripContact X W Y Z ≤ thermalReturnCutCost β C X W Y Z := by
  let dx := fun e => (lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])
  let dy := fun e => (lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])
  have h (e : Tile a n) :
      inner ℝ (dx e) (dy e) ≤ (‖dx e‖^2+‖dy e‖^2)/2 := by
    have q := norm_sub_sq_real (dx e) (dy e)
    linarith only [q,sq_nonneg ‖dx e - dy e‖]
  have r := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := C) fun e _ => h e) hβ
  rw [← Finset.sum_div,Finset.sum_add_distrib,← mul_div_assoc,mul_add] at r
  unfold thermalReturnCutCost thermalCollarDistance
  have u := le_max_right (0:ℝ) (β * (stripContact X W Y Z - ∑ e ∈ C, inner ℝ (dx e) (dy e)))
  change β * stripContact X W Y Z ≤ _ + max 0
    (β*(stripContact X W Y Z-∑ e ∈ C, inner ℝ (dx e) (dy e)))
  change β*(∑ e ∈ C, inner ℝ (dx e) (dy e)) ≤ _ at r
  linarith only [r,u]


/-- On a stationary pair of consecutive leaves the signed exterior term
retains the whole replica discrepancy, for every choice of collar. -/
theorem thermal_return_cut_cost_repeated {β : ℝ} (hβ : 0 ≤ β)
    (C : Finset (Tile a n)) (X W : Leaf SUtwo a n) :
    thermalReturnCutCost β C X W X W = thermalCollarDistance β Finset.univ X W := by
  let d (e : Tile a n) := ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖^2
  have h (e : Tile a n) :
      inner ℝ ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))
        ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])) = d e :=
    real_inner_self_eq_norm_sq _
  have le : ∑ e ∈ C, d e ≤ ∑ e, d e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (fun e _ _ => sq_nonneg _)
  unfold thermalReturnCutCost thermalCollarDistance stripContact
  simp only [h]
  rw [max_eq_right (mul_nonneg hβ (sub_nonneg.mpr le))]
  ring

/-- Erasing exterior interactions with nonpositive signed contact costs
nothing. All positive exterior interactions can be paid by the exact
joint support of the two discrepancies. -/
theorem thermal_return_cut_cost_le_support {β : ℝ} (hβ : 0 ≤ β)
    (C S : Finset (Tile a n)) (X W Y Z : Leaf SUtwo a n)
    (off : ∀ e ∉ C, e ∉ S →
      inner ℝ ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))
        ((lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])) ≤ 0) :
    thermalReturnCutCost β C X W Y Z ≤
      (thermalCollarDistance β (C ∪ S) X W + thermalCollarDistance β (C ∪ S) Y Z)/2 := by
  classical
  let d (e : Tile a n) :=
    inner ℝ ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))
      ((lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ]))
  let E (e : Tile a n) :=
    (‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖^2 +
      ‖(lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])‖^2)/2
  have point (e : Tile a n) : d e ≤ E e := by
    let x : ℍ[ℝ] := (lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])
    let y : ℍ[ℝ] := (lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])
    change inner ℝ x y ≤ (‖x‖^2+‖y‖^2)/2
    have h := norm_sub_sq_real x y
    nlinarith only [h,sq_nonneg ‖x-y‖]
  have energy (A : Finset (Tile a n)) :
      (thermalCollarDistance β A X W+thermalCollarDistance β A Y Z)/2 =
        β*∑ e ∈ A,E e := by
    unfold thermalCollarDistance E
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    ring
  have exterior :
      (∑ e,d e) - ∑ e ∈ C,d e ≤ ∑ e ∈ S \ C,E e := by
    rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ C)]
    calc
      _ ≤ ∑ e ∈ Finset.univ \ C, if e ∈ S then E e else 0 := by
        apply Finset.sum_le_sum
        intro e he
        have nc := (Finset.mem_sdiff.mp he).2
        by_cases hs : e ∈ S
        · simpa only [if_pos hs] using point e
        · simpa only [if_neg hs] using off e nc hs
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext e
        simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
        exact and_comm
  have nonnegative : 0 ≤ β*∑ e ∈ S \ C,E e := by
    apply mul_nonneg hβ
    exact Finset.sum_nonneg fun e _ => by dsimp [E]; positivity
  have sum : (∑ e ∈ C ∪ S,E e) = (∑ e ∈ C,E e) + ∑ e ∈ S \ C,E e := by
    rw [Finset.union_comm,← Finset.sdiff_union_self_eq_union,Finset.sum_union
      Finset.sdiff_disjoint]
    exact add_comm _ _
  unfold thermalReturnCutCost stripContact
  rw [energy,energy,sum,mul_add]
  exact add_le_add le_rfl (max_le nonnegative (mul_le_mul_of_nonneg_left exterior hβ))

/-- The mean cost of the native cuts in a block, with specified
collars at those cuts. -/
def wilsonHistoryMeanReturnCost (β : ℝ) {N : ℕ} (p : WilsonSlicePair a n)
    (C : Fin N → Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n) : ℝ :=
  (∑ j : Fin N,
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    thermalReturnCutCost β (C j) X.1 X.2 Y.1 Y.2) / N

private theorem mean_return_cost_nonneg {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (p : WilsonSlicePair a n) (C : Fin N → Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n) :
    0 ≤ wilsonHistoryMeanReturnCost β p C q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => thermal_return_cut_cost_nonneg hβ _ _ _ _ _)
    (Nat.cast_nonneg _)

/-- A block with bounded mean cut cost has an actual cut with a
common descendant. All costs, including the exterior, refer to
the original two Wilson histories. -/
theorem wilson_return_budget_of_mean_cost {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (p : WilsonSlicePair a n) (C : Fin N → Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    {B : ℝ} (hB : 0 ≤ B) (cost : wilsonHistoryMeanReturnCost β p C q ≤ B) :
    Real.exp (-B) ≤ wilsonHistoryMatchBudget β p q := by
  classical
  let X := fun j : Fin N => Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
  let Y := fun j : Fin N => Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
  let T := fun j => thermalReturnCutCost β (C j) (X j).1 (X j).2 (Y j).1 (Y j).2
  have ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  have avg : (∑ j : Fin N,T j)/(N:ℝ) ≤ B := cost
  have agg := (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).mp avg
  have once : (∑ j : Fin N,T j) ≤ ∑ _ : Fin N,B := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using agg
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le ne once
  let w := fun i => Real.exp (-(max 0 (β*stripContact (X i).1 (X i).2 (Y i).1 (Y i).2)))
  have cut : β*stripContact (X j).1 (X j).2 (Y j).1 (Y j).2 ≤ B :=
    (thermal_return_cut_controls_action hβ (C j) _ _ _ _).trans hj
  have ex : Real.exp (-B) ≤ w j := Real.exp_le_exp.mpr (neg_le_neg (max_le hB cut))
  exact ex.trans (Finset.single_le_sum (f := w) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j))


private theorem mean_return_cost_cont (β : ℝ) {N : ℕ}
    (p : WilsonSlicePair a n) (C : Fin N → Finset (Tile a n)) :
    Continuous (wilsonHistoryMeanReturnCost β p C) := by
  let X := Fin N → WilsonSlicePair a n
  have eval (k : Fin (N+1)) :
      Continuous (fun q : X => Fin.cons (α := fun _ => WilsonSlicePair a n) p q k) := by
    induction k using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k
  have cost (j : Fin N) :
      Continuous (fun q : X => thermalReturnCutCost β (C j)
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).1
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).2
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ).1
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ).2) := by
    let dx := fun (e : Tile a n) (q : X) =>
      (lift ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).1 e) : ℍ[ℝ]) -
        (lift ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).2 e) : ℍ[ℝ])
    let dy := fun (e : Tile a n) (q : X) =>
      (lift ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ).1 e) : ℍ[ℝ]) -
        (lift ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ).2 e) : ℍ[ℝ])
    have lc : Continuous (fun u : SUtwo.El => (lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp lift_cont
    have make (k : Fin (N+1)) (e : Tile a n) : Continuous (fun q : X =>
        (lift ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q k).1 e) : ℍ[ℝ]) -
          (lift ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q k).2 e) : ℍ[ℝ])) :=
      (lc.comp ((continuous_apply e).comp (continuous_fst.comp (eval k)))).sub
        (lc.comp ((continuous_apply e).comp (continuous_snd.comp (eval k))))
    have dxC (e) : Continuous (dx e) := make _ _
    have dyC (e) : Continuous (dy e) := make _ _
    have crossC (e) : Continuous (fun q => inner ℝ (dx e q) (dy e q)) := (dxC e).inner (dyC e)
    unfold thermalReturnCutCost thermalCollarDistance stripContact
    exact (((continuous_finsetSum (C j) fun e _ => (dxC e).norm.pow 2).const_mul β |>.add
        ((continuous_finsetSum (C j) fun e _ => (dyC e).norm.pow 2).const_mul β)).div_const 2).add
      (continuous_const.max
        (((continuous_finsetSum Finset.univ fun e _ => crossC e).sub
          (continuous_finsetSum (C j) fun e _ => crossC e)).const_mul β))
  exact (continuous_finsetSum Finset.univ fun j _ => cost j).div_const N

/-- The Pisot matched-descendant step on the native Wilson block.
A bound on the mean of the real cut costs, weighted by the terminal
readout, pays a uniform share of the direct history mass. -/
theorem wilson_history_loss_from_weighted_mean_return_cost
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (p : WilsonSlicePair a n) (C : Fin N → Finset (Tile a n))
    {D : WilsonSlicePair a n → ℝ} (hD : BM D) (D0 : ∀ z, 0 ≤ D z)
    {B : ℝ} :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let T := pairStep μ (fun X Y => Slice.weight a β X Y 1) h
    let law := Measure.pi (fun _ : Fin N => μ.prod μ)
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q * D (wilsonHistoryEnd p q)
    (∫ q, W q * wilsonHistoryMeanReturnCost β p C q ∂law) ≤ B*(∫ q, W q ∂law) →
    (T^[N]) D p + (Real.exp (-B)/2)*(∫ q, W q ∂law) ≤ ∫ q, W q ∂law := by
  intro μ h T law W avg
  let J := wilsonHistoryMeanReturnCost β p C
  let S := fun q => Real.exp (-J q)
  have W0 (q) : 0 ≤ W q := mul_nonneg (direct_path_nonneg hβ p q) (D0 _)
  have Wbm : BM W := history_density_bm _ _ (direct_pair_row_bm hβ) _ hD
  have Jc : Continuous J := mean_return_cost_cont β p C
  have Sc : Continuous S := Real.continuous_exp.comp Jc.neg
  have S01 (q) : 0 ≤ S q ∧ S q ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mean_return_cost_nonneg hβ p C q))⟩
  have Sbm : BM S := ⟨Sc.measurable,1,fun q => by rw [abs_of_nonneg (S01 q).1]; exact (S01 q).2⟩
  have Jbm : BM J := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image Jc.abs).bddAbove
    exact ⟨Jc.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
  have cut (q) : 0 ≤ S q ∧ S q ≤ wilsonHistoryMatchBudget β p q :=
    ⟨(S01 q).1,wilson_return_budget_of_mean_cost hβ hN p C q (mean_return_cost_nonneg hβ p C q) le_rfl⟩
  have exactLoss := wilson_history_moment_loss hβ p hD D0 S Sbm cut (1/2)
  change (T^[N]) D p + 2*(1/2)*(∫ q, W q*S q ∂law) -
    (1/2)^2*(∫ q, W q*(S q+S q^2) ∂law) ≤ ∫ q, W q ∂law at exactLoss
  have iW : Integrable W law := Wbm.int
  have iJ : Integrable (fun q => W q*J q) law := (Wbm.mul Jbm).int
  have iS : Integrable (fun q => W q*S q) law := (Wbm.mul Sbm).int
  have iS2 : Integrable (fun q => W q*(S q+S q^2)) law := by
    have b : BM (fun q => S q+S q^2) := ⟨(Sc.add (Sc.pow 2)).measurable,2,fun q => by
      have hs := S01 q
      rw [abs_of_nonneg (add_nonneg hs.1 (sq_nonneg _)),pow_two]
      have tt := mul_le_of_le_one_left hs.1 hs.2
      linarith only [tt,hs.2]⟩
    exact (Wbm.mul b).int
  have moment₂ : (∫ q, W q*(S q+S q^2) ∂law) ≤ 2*(∫ q, W q*S q ∂law) := by
    rw [← integral_const_mul]
    exact integral_mono iS2 (iS.const_mul 2) (fun q => by
      have hs := (S01 q)
      have t := mul_le_of_le_one_left hs.1 hs.2
      refine (mul_le_mul_of_nonneg_left (show S q+S q^2 ≤ 2*S q by
        rw [pow_two]; linarith only [t]) (W0 q)).trans_eq (by ring))
  have point (q) : Real.exp (-B) * ((1+B)*W q - W q*J q) ≤ W q*S q := by
    have h := Real.add_one_le_exp (B-J q)
    have e := mul_le_mul_of_nonneg_left h ((Real.exp_pos (-B)).le)
    rw [← Real.exp_add,show -B + (B-J q) = -J q by ring] at e
    exact (show Real.exp (-B)*((1+B)*W q-W q*J q) =
      W q * (Real.exp (-B)*(B-J q+1)) by ring).le.trans
      (mul_le_mul_of_nonneg_left e (W0 q))
  have tangent := integral_mono (((iW.const_mul (1+B)).sub iJ).const_mul (Real.exp (-B))) iS point
  change (∫ q, Real.exp (-B) * ((1+B)*W q-W q*J q) ∂law) ≤ _ at tangent
  rw [integral_const_mul,
    integral_sub (f := fun q => (1+B)*W q) (g := fun q => W q*J q) (iW.const_mul _) iJ,
    integral_const_mul] at tangent
  have size : Real.exp (-B)*(∫ q, W q ∂law) ≤ ∫ q, W q*S q ∂law := by
    have h := mul_le_mul_of_nonneg_left avg (Real.exp_pos (-B)).le
    nlinarith only [h,tangent]
  linarith only [exactLoss,moment₂,size]


end
end Foundations.Substitutions.WilsonTick
