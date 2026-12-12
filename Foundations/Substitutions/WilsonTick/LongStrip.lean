import Foundations.Substitutions.WilsonTick.TemporalResidual
import Foundations.Substitutions.WilsonTick.Replica
import Foundations.Substitutions.WilsonTick.ReturnCarrierRigidity

/-! Swapping an arbitrarily long strip of a pair of Wilson histories.
The change of action is read on the two end seams. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Orient Bridge Doeblin
open scoped Quaternion BigOperators

noncomputable section

variable {n : Side} {a : Axis}

abbrev History (a : Axis) (n : Side) := ℕ → Leaf SUtwo a n

/-- The signed difference read on the two sides of one seam. -/
def stripContact (X W Y Z : Leaf SUtwo a n) : ℝ :=
  ∑ e, inner ℝ ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))
    ((lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ]))

/-- A common frame at a repeated return preserves the seam pairing. -/
theorem strip_contact_common_frame (X W Y Z : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    stripContact (repaint a X u) (repaint a W u) (repaint a Y u) (repaint a Z u) =
      stripContact X W Y Z := by
  unfold stripContact
  apply Finset.sum_congr rfl
  intro e _
  let L (q : ℍ[ℝ]) := (lift (u e.1) : ℍ[ℝ]) * q * lift ((u (forward a e.1 e.2))⁻¹)
  have normL (q : ℍ[ℝ]) : ‖L q‖ = ‖q‖ := by
    unfold L
    rw [norm_mul,norm_mul,lift_norm,lift_norm,one_mul,mul_one]
  have subL (x y : ℍ[ℝ]) : L x - L y = L (x-y) := by
    unfold L
    rw [mul_sub,sub_mul]
  have eL (V T : Leaf SUtwo a n) :
      (lift (repaint a V u e) : ℍ[ℝ]) - lift (repaint a T u e) =
        L ((lift (V e) : ℍ[ℝ]) - lift (T e)) := by
    simp only [repaint,lift_mul]
    exact subL _ _
  rw [eL,eL]
  let x := (lift (X e) : ℍ[ℝ]) - lift (W e)
  let y := (lift (Y e) : ℍ[ℝ]) - lift (Z e)
  change inner ℝ (L x) (L y) = inner ℝ x y
  have eq := norm_sub_sq_real (L x) (L y)
  rw [subL, normL, normL, normL, norm_sub_sq_real] at eq
  linarith only [eq]

/-- The other end of the same aligned return is read in the
opposite orientation. Exactly one pair is reversed. -/
theorem strip_contact_reciprocal_frame (X W Y Z : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    stripContact (repaint a X u) (repaint a W u) (repaint a Z u) (repaint a Y u) =
      -stripContact X W Y Z := by
  rw [strip_contact_common_frame]
  unfold stripContact
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← neg_sub (lift (Y e) : ℍ[ℝ]) (lift (Z e)), inner_neg_right]


theorem transition_cross_cost (X W Y Z : Leaf SUtwo a n) :
    transition a X Z 1 + transition a W Y 1 -
      (transition a X Y 1 + transition a W Z 1) = stripContact X W Y Z := by
  have price (x y : SUtwo.El) :
      SUtwo.price (x * y⁻¹) = 1 - inner ℝ (lift y : ℍ[ℝ]) (lift x : ℍ[ℝ]) := by
    have he := price_Φ (lift (x * y⁻¹))
    rw [Φ_lift, lift_mul, lift_inv] at he
    rw [he, real_inner_comm (lift x : ℍ[ℝ]) (lift y : ℍ[ℝ]), Quaternion.inner_def]
  unfold transition stripContact
  simp only [connect, Pi.one_apply, inv_one, mul_one, price, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, inner_sub_left, inner_sub_right]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [real_inner_comm (lift (Z e) : ℍ[ℝ]) (lift (X e) : ℍ[ℝ]),
    real_inner_comm (lift (Y e) : ℍ[ℝ]) (lift (W e) : ℍ[ℝ]),
    real_inner_comm (lift (Y e) : ℍ[ℝ]) (lift (X e) : ℍ[ℝ]),
    real_inner_comm (lift (Z e) : ℍ[ℝ]) (lift (W e) : ℍ[ℝ])]
  ring

/-- Crossing the two children changes the actual pair density only by
the signed product of the two disagreements at that seam. -/
theorem temporal_cross_cost (β : ℝ) (X W Y Z : Leaf SUtwo a n) :
    temporalRow β X Z * temporalRow β W Y =
      Real.exp (-β * stripContact X W Y Z) * (temporalRow β X Y * temporalRow β W Z) := by
  have hk : kin a β X Z * kin a β W Y =
      Real.exp (-β * stripContact X W Y Z) * (kin a β X Y * kin a β W Z) := by
    unfold kin
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith only [congrArg (fun t : ℝ => -β * t) (transition_cross_cost X W Y Z)]
  unfold temporalRow temporalWeight
  rw [div_mul_div_comm, div_mul_div_comm]
  have e₁ : kin a β X Z * (evenPart a β Z * top (trans n SUtwo a) (heatR a β) Z) *
      (kin a β W Y * (evenPart a β Y * top (trans n SUtwo a) (heatR a β) Y)) =
      (kin a β X Z * kin a β W Y) *
        ((evenPart a β Y * top (trans n SUtwo a) (heatR a β) Y) *
         (evenPart a β Z * top (trans n SUtwo a) (heatR a β) Z)) := by ring
  rw [e₁, hk]
  ring

def pickHistory (choose : ℕ → Bool) (X W : History a n) : History a n :=
  fun j => if choose j then W j else X j

def pairedHistory (β : ℝ) (N : ℕ) (X W : History a n) : ℝ :=
  ∏ j ∈ Finset.range N, temporalRow β (X j) (X (j+1)) * temporalRow β (W j) (W (j+1))

/-- Every finite iteration in the temporal frame agrees with the
physical transfer on gauge-invariant readouts. -/
theorem physical_iter_in_temporal_frame {β : ℝ} (hβ : 0 ≤ β)
    {f : Leaf SUtwo a n → ℝ} (hf : BM f)
    (inv : ∀ (s : Thread SUtwo a n) X, f (repaint a X s) = f X) (N : ℕ) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let T := fun (g : Leaf SUtwo a n → ℝ) X => ∫ Y, temporalRow β X Y * g Y ∂μ
    (T^[N]) f = ((ratio μ k h)^[N]) f := by
  intro μ k h T
  let P := ratio μ k h
  have hg : Ground μ k (lam μ k) h := heat_ground hβ
  have hk := slab_bounds (a := a) (n := n) (G := SUtwo) hβ
  have orbit (g : Leaf SUtwo a n → ℝ) (s : Thread SUtwo a n) (X : Leaf SUtwo a n) :
      P g (repaint a X s) = P g X := by
    change ratio μ k h g (repaint a X s) = ratio μ k h g X
    unfold ratio op
    simp_rw [show k (repaint a X s) = k X from funext fun Y => heat_source_orbit β X Y s]
  have bm (j : ℕ) : BM ((P^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hg.weight ih
  have invP (j : ℕ) (s : Thread SUtwo a n) (X : Leaf SUtwo a n) :
      (P^[j]) f (repaint a X s) = (P^[j]) f X := by
    cases j with
    | zero => exact inv s X
    | succ j =>
      rw [Function.iterate_succ_apply']
      exact orbit _ s X
  change (T^[N]) f = (P^[N]) f
  induction N with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext X
    exact (temporal_ratio_eq hβ X (bm j) (invP j)).symm

/-- Only changes of sheet across adjacent slices cost any weight.
The weights in both interiors are preserved in the product. -/
theorem paired_history_cross (β : ℝ) (N : ℕ) (X W : History a n) (choose : ℕ → Bool) :
    pairedHistory β N (pickHistory choose X W) (pickHistory (fun j => !choose j) X W) =
      Real.exp (-β * ∑ j ∈ Finset.range N,
        if choose j = choose (j + 1) then 0 else stripContact (X j) (W j) (X (j+1)) (W (j+1))) *
        pairedHistory β N X W := by
  let cost (j : ℕ) := if choose j = choose (j + 1) then 0
    else stripContact (X j) (W j) (X (j+1)) (W (j+1))
  have law (j : ℕ) :
      temporalRow β (pickHistory choose X W j) (pickHistory choose X W (j+1)) *
        temporalRow β (pickHistory (fun j => !choose j) X W j)
          (pickHistory (fun j => !choose j) X W (j+1)) =
      Real.exp (-β * cost j) * (temporalRow β (X j) (X (j+1)) * temporalRow β (W j) (W (j+1))) := by
    cases h₁ : choose j <;> cases h₂ : choose (j+1)
    · simp [pickHistory, cost, h₁, h₂]
    · simpa [pickHistory, cost, h₁, h₂] using temporal_cross_cost β (X j) (W j) (X (j+1)) (W (j+1))
    · simpa [pickHistory, cost, h₁, h₂, mul_comm] using temporal_cross_cost β (X j) (W j) (X (j+1)) (W (j+1))
    · simp [pickHistory, cost, h₁, h₂, mul_comm]
  unfold pairedHistory
  simp_rw [law, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, ← Finset.mul_sum]

/-- Inserting the opposite sheet from slice `s+1` through slice `t`
changes the paired weight only at cuts `s` and `t`. -/
theorem paired_long_strip (β : ℝ) {N s t : ℕ} (hst : s < t) (ht : t < N) (X W : History a n) :
    let inside (j : ℕ) := decide (s < j ∧ j ≤ t)
    pairedHistory β N (pickHistory inside X W) (pickHistory (fun j => !inside j) X W) =
      Real.exp (-β * (stripContact (X s) (W s) (X (s+1)) (W (s+1)) +
        stripContact (X t) (W t) (X (t+1)) (W (t+1)))) * pairedHistory β N X W := by
  intro inside
  rw [paired_history_cross]
  congr 2
  let e (j : ℕ) := stripContact (X j) (W j) (X (j+1)) (W (j+1))
  have cut (j : ℕ) : inside j ≠ inside (j+1) ↔ j = s ∨ j = t := by
    dsimp [inside]
    simp only [decide_eq_decide]
    omega
  have point (j : ℕ) :
      (if inside j = inside (j+1) then 0 else e j) =
        if j = s ∨ j = t then e j else 0 := by
    by_cases h : inside j ≠ inside (j+1)
    · simp [h, (cut j).mp h]
    · have q : ¬ (j = s ∨ j = t) := fun z => h ((cut j).mpr z)
      simp [not_ne_iff.mp h, q]
  congr 1
  change (∑ j ∈ Finset.range N, if inside j = inside (j+1) then 0 else e j) = e s + e t
  simp_rw [point]
  rw [← Finset.sum_filter]
  have sets : (Finset.range N).filter (fun j => j = s ∨ j = t) = {s, t} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [sets, Finset.sum_pair hst.ne]

/-- Swapping the entire future costs just the entrance seam. There is
no artificial exit charge when the output end is free. -/
theorem paired_future_strip (β : ℝ) {N s : ℕ} (hs : s < N) (X W : History a n) :
    let inside (j : ℕ) := decide (s < j)
    pairedHistory β N (pickHistory inside X W) (pickHistory (fun j => !inside j) X W) =
      Real.exp (-β * stripContact (X s) (W s) (X (s+1)) (W (s+1))) * pairedHistory β N X W := by
  intro inside
  rw [paired_history_cross]
  let e (j : ℕ) := stripContact (X j) (W j) (X (j+1)) (W (j+1))
  have cut (j : ℕ) : inside j ≠ inside (j+1) ↔ j = s := by
    dsimp [inside]
    simp only [decide_eq_decide]
    omega
  have point (j : ℕ) :
      (if inside j = inside (j+1) then 0 else e j) =
        if j = s then e j else 0 := by
    by_cases h : inside j ≠ inside (j+1)
    · rw [if_neg h, if_pos ((cut j).mp h)]
    · have q : j ≠ s := fun z => h ((cut j).mpr z)
      simp [not_ne_iff.mp h, q]
  congr 3
  change (∑ j ∈ Finset.range N, if inside j = inside (j+1) then 0 else e j) = e s
  simp_rw [point]
  simp [hs]

theorem strip_contact_bound (X W Y Z : Leaf SUtwo a n) :
    |stripContact X W Y Z| ≤
      ∑ e, ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ *
           ‖(lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])‖ := by
  unfold stripContact
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_real_inner_le_norm _ _)

private def extendHistory {N : ℕ} (X : Fin (N+1) → Leaf SUtwo a n) : History a n :=
  fun j => if h : j < N+1 then X ⟨j, h⟩ else X 0

private theorem paired_history_prefix_congr (β : ℝ) (N : ℕ) (X W X' W' : History a n)
    (hX : ∀ j ≤ N, X j = X' j) (hW : ∀ j ≤ N, W j = W' j) :
    pairedHistory β N X W = pairedHistory β N X' W' := by
  unfold pairedHistory
  refine Finset.prod_congr rfl fun j hj => ?_
  have lt := Finset.mem_range.mp hj
  rw [hX j lt.le, hW j lt.le, hX (j+1) lt, hW (j+1) lt]

abbrev HistoryPair (a : Axis) (n : Side) (N : ℕ) :=
  (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n)

def pairedPrefixDensity {N : ℕ} (β : ℝ) (start : Leaf SUtwo a n → ℝ)
    (q : HistoryPair a n N) : ℝ :=
  start (q.1 0) * start (q.2 0) * pairedHistory β N (extendHistory q.1) (extendHistory q.2)

def longStripFactor {N : ℕ} (β : ℝ) (s t : ℕ) (q : HistoryPair a n N) : ℝ :=
  let X := extendHistory q.1
  let W := extendHistory q.2
  Real.exp (-β * (stripContact (X s) (W s) (X (s+1)) (W (s+1)) +
    stripContact (X t) (W t) (X (t+1)) (W (t+1))))


/-- The two cut covariances, with their physical ordering retained. -/
def stripCollarContact {N : ℕ} (s : ℕ) (q : HistoryPair a n N) : ℝ :=
  let X := extendHistory q.1
  let W := extendHistory q.2
  stripContact (X s) (W s) (X (s+1)) (W (s+1))

theorem longStripFactor_eq_contacts {N : ℕ} (β : ℝ) (s t : ℕ) (q : HistoryPair a n N) :
    longStripFactor β s t q = Real.exp (-β * (stripCollarContact s q + stripCollarContact t q)) := rfl

/-- The same return at the second end, in its reciprocal ordering,
gives zero net exchange action. Neither collar must have small
action on its own. -/
theorem longStripFactor_eq_one_of_reciprocal_return {N s t : ℕ} (β : ℝ)
    (q : HistoryPair a n N) (u : Thread SUtwo a n)
    (plus : extendHistory q.1 t = repaint a (extendHistory q.1 s) u)
    (minus : extendHistory q.2 t = repaint a (extendHistory q.2 s) u)
    (outPlus : extendHistory q.1 (t+1) = repaint a (extendHistory q.2 (s+1)) u)
    (outMinus : extendHistory q.2 (t+1) = repaint a (extendHistory q.1 (s+1)) u) :
    longStripFactor β s t q = 1 := by
  rw [longStripFactor_eq_contacts]
  unfold stripCollarContact
  simp only [plus,minus,outPlus,outMinus,strip_contact_reciprocal_frame,add_neg_cancel,
    mul_zero, Real.exp_zero]

/-- The actual path density changes only at the two cut seams
under the Wilson strip exchange. -/
theorem wilson_strip_density_exchange {N s t : ℕ} (hst : s < t) (ht : t < N)
    (β : ℝ) (start : Leaf SUtwo a n → ℝ) (q : HistoryPair a n N) :
    pairedPrefixDensity β start (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) =
      longStripFactor β s t q * pairedPrefixDensity β start q := by
  classical
  let D := Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)
  let choose := fun j : ℕ => decide (s < j ∧ j ≤ t)
  have hX (j : ℕ) (hj : j ≤ N) :
      extendHistory (Replica.exch D q).1 j =
        pickHistory choose (extendHistory q.1) (extendHistory q.2) j := by
    have lt : j < N + 1 := by omega
    have hD : (⟨j, lt⟩ : Fin (N+1)) ∈ D ↔ ¬ (s < j ∧ j ≤ t) := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases c : s < j ∧ j ≤ t
    · have no : (⟨j, lt⟩ : Fin (N+1)) ∉ D := fun h => (hD.mp h) c
      simp [extendHistory, Replica.exch, lt, pickHistory, choose, c, no]
    · have yes := hD.mpr c
      simp [extendHistory, Replica.exch, lt, pickHistory, choose, c, yes]
  have hW (j : ℕ) (hj : j ≤ N) :
      extendHistory (Replica.exch D q).2 j =
        pickHistory (fun j => !choose j) (extendHistory q.1) (extendHistory q.2) j := by
    have lt : j < N + 1 := by omega
    have hD : (⟨j, lt⟩ : Fin (N+1)) ∈ D ↔ ¬ (s < j ∧ j ≤ t) := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases c : s < j ∧ j ≤ t
    · have no : (⟨j, lt⟩ : Fin (N+1)) ∉ D := fun h => (hD.mp h) c
      simp [extendHistory, Replica.exch, lt, pickHistory, choose, c, no]
    · have yes := hD.mpr c
      simp [extendHistory, Replica.exch, lt, pickHistory, choose, c, yes]
  have h := paired_history_prefix_congr β N _ _ _ _ hX hW
  rw [paired_long_strip β hst ht] at h
  unfold pairedPrefixDensity
  rw [h]
  simp only [Replica.exch]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_zero,not_lt_zero,false_and,not_false_eq_true,if_true]
  change
    start (q.1 0) * start (q.2 0) * (longStripFactor β s t q *
      pairedHistory β N (extendHistory q.1) (extendHistory q.2)) = _
  ring

/-- The signed bulk integral can be written entirely as an end-seam
correction. The readout may include an observable outside the swapped
strip as well as one that changes sign inside. -/
theorem wilson_long_strip_end_identity (β : ℝ) {N s t : ℕ} (hst : s < t) (ht : t < N)
    (read : ((Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n)) → ℝ)
    (start : Leaf SUtwo a n → ℝ)
    (hmeas : Measurable fun q => start (q.1 0) * start (q.2 0) *
      pairedHistory β N (extendHistory q.1) (extendHistory q.2) * read q)
    (odd : ∀ q, read (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) = -read q) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let weight := fun q : (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n) =>
      start (q.1 0) * start (q.2 0) * pairedHistory β N (extendHistory q.1) (extendHistory q.2)
    let seam := fun q : (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n) =>
      let X := extendHistory q.1
      let W := extendHistory q.2
      Real.exp (-β * (stripContact (X s) (W s) (X (s+1)) (W (s+1)) +
        stripContact (X t) (W t) (X (t+1)) (W (t+1))))
    (∫ q, weight q * read q ∂(μ.prod μ)) =
      -(∫ q, seam q * (weight q * read q) ∂(μ.prod μ)) := by
  classical
  intro μ weight seam
  let D := Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)
  have hweight (q : HistoryPair a n N) : weight (Replica.exch D q) = seam q * weight q :=
    wilson_strip_density_exchange hst ht β start q
  have exchange := Replica.integral_exch (ν := trans n SUtwo a) D
    (F := fun q => weight q * read q) hmeas
  change (∫ q, weight (Replica.exch D q) * read (Replica.exch D q) ∂(μ.prod μ)) = _ at exchange
  have e (q : (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n)) :
      weight (Replica.exch D q) * read (Replica.exch D q) =
        -(seam q * (weight q * read q)) := by
    have hodd : read (Replica.exch D q) = -read q := odd q
    rw [hweight, hodd]
    ring
  simp_rw [e, integral_neg] at exchange
  exact exchange.symm

/-- A read at the parent multiplied by the signed sum across the bulk
of the strip. This tests persistence from the parent into the bulk. -/
def anchoredStripRead {N : ℕ} (s t : ℕ) (f g : Leaf SUtwo a n → ℝ)
    (q : (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n)) : ℝ :=
  (g (q.1 0) - g (q.2 0)) *
    ∑ j ∈ Finset.Ioc s t, (f (extendHistory q.1 j) - f (extendHistory q.2 j))

theorem anchored_strip_odd {N s t : ℕ} (ht : t < N) (f g : Leaf SUtwo a n → ℝ)
    (q : (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n)) :
    anchoredStripRead s t f g (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) =
        -anchoredStripRead s t f g q := by
  let D := Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)
  have h0 : (0 : Fin (N+1)) ∈ D := by simp [D]
  have e :
      (∑ j ∈ Finset.Ioc s t,
        (f (extendHistory (Replica.exch D q).1 j) - f (extendHistory (Replica.exch D q).2 j))) =
      -(∑ j ∈ Finset.Ioc s t, (f (extendHistory q.1 j) - f (extendHistory q.2 j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hm := Finset.mem_Ioc.mp hj
    have lt : j < N+1 := by omega
    have no : (⟨j, lt⟩ : Fin (N+1)) ∉ D := by
      simpa only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hm
    simp only [extendHistory, dif_pos lt, Replica.exch, if_neg no, neg_sub]
  change anchoredStripRead s t f g (Replica.exch D q) = _
  unfold anchoredStripRead
  rw [e]
  simp only [Replica.exch, h0, if_true, mul_neg]

/-- Two translated strips have exactly the same bulk contribution.
Their difference reads only the initial and final collars. -/
theorem strip_collar_sub (v : ℕ → ℝ) {s t d : ℕ} (overlap : s + d ≤ t) :
    (∑ j ∈ Finset.Ioc s t, v j) - (∑ j ∈ Finset.Ioc (s+d) (t+d), v j) =
      (∑ j ∈ Finset.Ioc s (s+d), v j) - (∑ j ∈ Finset.Ioc t (t+d), v j) := by
  have split (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) :
      (∑ j ∈ Finset.Ioc x z, v j) =
        (∑ j ∈ Finset.Ioc x y, v j) + ∑ j ∈ Finset.Ioc y z, v j := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hxy hyz]
    apply Finset.sum_union
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have h₁ := (Finset.mem_Ioc.mp hj).2
    have h₂ := (Finset.mem_Ioc.mp hj').1
    omega
  rw [split s (s+d) t (by omega) overlap, split (s+d) t (t+d) overlap (by omega)]
  ring

/-- The signed parent-to-strip readout has a uniform bound under
translation. It depends on the translation distance, with no charge
for the common bulk. -/
theorem anchored_strip_collar_bound {N s t d : ℕ} (overlap : s + d ≤ t)
    (f g : Leaf SUtwo a n → ℝ) {F G : ℝ}
    (hf : ∀ X, |f X| ≤ F) (hg : ∀ X, |g X| ≤ G)
    (q : (Fin (N+1) → Leaf SUtwo a n) × (Fin (N+1) → Leaf SUtwo a n)) :
    |anchoredStripRead s t f g q - anchoredStripRead (s+d) (t+d) f g q| ≤
      8 * d * (F * G) := by
  let v (j : ℕ) := f (extendHistory q.1 j) - f (extendHistory q.2 j)
  have f0 : 0 ≤ F := (abs_nonneg _).trans (hf 1)
  have abs_v (j : ℕ) : |v j| ≤ 2 * F := (abs_sub _ _).trans (by
    linarith only [hf (extendHistory q.1 j), hf (extendHistory q.2 j)])
  have collar (x : ℕ) : |∑ j ∈ Finset.Ioc x (x+d), v j| ≤ (d : ℝ) * (2 * F) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.Ioc x (x+d), 2 * F := Finset.sum_le_sum fun j _ => abs_v j
      _ = _ := by simp
  have hG : |g (q.1 0) - g (q.2 0)| ≤ 2 * G :=
    (abs_sub _ _).trans (by linarith only [hg (q.1 0), hg (q.2 0)])
  unfold anchoredStripRead
  change |(g (q.1 0) - g (q.2 0)) * (∑ j ∈ Finset.Ioc s t, v j) -
    (g (q.1 0) - g (q.2 0)) * (∑ j ∈ Finset.Ioc (s+d) (t+d), v j)| ≤ _
  rw [← mul_sub, strip_collar_sub v overlap, abs_mul]
  have hd : |(∑ j ∈ Finset.Ioc s (s+d), v j) - (∑ j ∈ Finset.Ioc t (t+d), v j)| ≤
      (d : ℝ) * (2 * F) + (d : ℝ) * (2 * F) :=
    (abs_sub _ _).trans (add_le_add (collar s) (collar t))
  calc
    _ ≤ (2 * G) * ((d : ℝ) * (2 * F) + (d : ℝ) * (2 * F)) :=
      mul_le_mul hG hd (abs_nonneg _) ((abs_nonneg _).trans hG)
    _ = _ := by ring

theorem temporal_row_bm_joint {β : ℝ} (hβ : 0 ≤ β) :
    BM (fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2) := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let eigenvalue := lam μ k
  have ground : Ground μ (fun X Y => Slice.weight a β X Y 1) eigenvalue h := temporal_kernel_ground hβ
  have e (X Y : Leaf SUtwo a n) :
      temporalRow β X Y = Slice.weight a β X Y 1 * h Y / (eigenvalue * h X) := by
    rw [temporal_row_ground_density]
    change (fun U V => Slice.weight a β U V 1) X Y * h Y /
      op μ (fun U V => Slice.weight a β U V 1) h X = _
    rw [ground.eigen]
  have hm₀ : Measurable (fun p : Leaf SUtwo a n × Leaf SUtwo a n => Slice.weight a β p.1 p.2 1) :=
    (temporal_kernel_bounds hβ).meas.measurable
  have hm : Measurable (fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2) := by
    simp_rw [e]
    exact (hm₀.mul (ground.bm.1.comp measurable_snd)).div
      (measurable_const.mul (ground.bm.1.comp measurable_fst))
  obtain ⟨c, hc, low⟩ := ground.low
  obtain ⟨C, cap⟩ := ground.bm.2
  refine ⟨hm, C / (eigenvalue * c), ?_⟩
  intro p
  change |temporalRow β p.1 p.2| ≤ C / (eigenvalue * c)
  have hp := mul_pos ground.lam_pos (ground.weight.pos p.1)
  have wn := Slice.weight_pos a β p.1 p.2 1
  rw [e, abs_div, abs_of_pos hp, abs_mul, abs_of_pos wn]
  have ht : Slice.weight a β p.1 p.2 1 * |h p.2| ≤ C :=
    (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one hβ _ _ _)).trans (cap _)
  exact (div_le_div_of_nonneg_right ht hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg (h p.2)).trans (cap p.2)) (mul_pos ground.lam_pos hc)
      (mul_le_mul_of_nonneg_left (low p.1) ground.lam_pos.le))

private lemma measurable_extend_history {N : ℕ} (j : ℕ) :
    Measurable (fun X : Fin (N+1) → Leaf SUtwo a n => extendHistory X j) := by
  unfold extendHistory
  split_ifs <;> exact measurable_pi_apply _

theorem paired_prefix_bm {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {start : Leaf SUtwo a n → ℝ}
    (hstart : BM start) : BM (pairedPrefixDensity (N := N) β start) := by
  let left (j : ℕ) : HistoryPair a n N → Leaf SUtwo a n := fun q => extendHistory q.1 j
  let right (j : ℕ) : HistoryPair a n N → Leaf SUtwo a n := fun q => extendHistory q.2 j
  have hl (j : ℕ) : Measurable (left j) := (measurable_extend_history j).comp measurable_fst
  have hr (j : ℕ) : Measurable (right j) := (measurable_extend_history j).comp measurable_snd
  let row (p : Leaf SUtwo a n × Leaf SUtwo a n) := temporalRow β p.1 p.2
  have hrow : BM row := temporal_row_bm_joint (a := a) (n := n) hβ
  let term (j : ℕ) (q : HistoryPair a n N) :=
    row (left j q, left (j+1) q) * row (right j q, right (j+1) q)
  have ht (j : ℕ) : BM (term j) := by
    have l : BM (fun q : HistoryPair a n N => row (left j q, left (j+1) q)) :=
      Replica.bm_comp hrow ((hl j).prodMk (hl (j+1)))
    have r : BM (fun q : HistoryPair a n N => row (right j q, right (j+1) q)) :=
      Replica.bm_comp hrow ((hr j).prodMk (hr (j+1)))
    exact l.mul r
  have product (S : Finset ℕ) : BM (fun q => ∏ j ∈ S, term j q) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (BM.const (X := HistoryPair a n N) (1 : ℝ))
    | insert j S notmem ih =>
      simp only [Finset.prod_insert notmem]
      exact (ht j).mul ih
  have ml : Measurable (fun q : HistoryPair a n N => q.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have mr : Measurable (fun q : HistoryPair a n N => q.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  change BM (fun q : HistoryPair a n N => start (q.1 0) * start (q.2 0) *
    ∏ j ∈ Finset.range N, term j q)
  have wl : BM (fun q : HistoryPair a n N => start (q.1 0)) := Replica.bm_comp hstart ml
  have wr : BM (fun q : HistoryPair a n N => start (q.2 0)) := Replica.bm_comp hstart mr
  exact (wl.mul wr).mul (product (Finset.range N))

theorem anchored_strip_measurable {N : ℕ} (s t : ℕ) {f g : Leaf SUtwo a n → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (anchoredStripRead (N := N) s t f g) :=
  ((hg.comp ((measurable_pi_apply 0).comp measurable_fst)).sub
    (hg.comp ((measurable_pi_apply 0).comp measurable_snd))).mul
      (Finset.measurable_sum _ fun j _ =>
        ((hf.comp (measurable_extend_history j |>.comp measurable_fst)).sub
          (hf.comp (measurable_extend_history j |>.comp measurable_snd))))

/-- The signed end corrections of a strip and its translate have a
bounded difference. This is an estimate after integration of the
actual Wilson weights, with the entire common bulk removed. -/
theorem wilson_translated_end_bound {N s t d : ℕ} (hst : s < t) (overlap : s + d ≤ t)
    (ht : t + d < N) (β : ℝ) (start f g : Leaf SUtwo a n → ℝ)
    {F G : ℝ} (hf : ∀ X, |f X| ≤ F) (hg : ∀ X, |g X| ≤ G) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let w := pairedPrefixDensity (N := N) β start
    let A := anchoredStripRead (N := N) s t f g
    let B := anchoredStripRead (N := N) (s+d) (t+d) f g
    Integrable w (μ.prod μ) → Measurable (fun q => w q * A q) → Measurable (fun q => w q * B q) →
    |(∫ q, longStripFactor β s t q * (w q * A q) ∂(μ.prod μ)) -
      (∫ q, longStripFactor β (s+d) (t+d) q * (w q * B q) ∂(μ.prod μ))| ≤
        (8 * d * (F * G)) * ∫ q, |w q| ∂(μ.prod μ) := by
  intro μ w A B iw m₁ m₂
  have first : (∫ q, w q * A q ∂(μ.prod μ)) =
      -(∫ q, longStripFactor β s t q * (w q * A q) ∂(μ.prod μ)) :=
    wilson_long_strip_end_identity β hst (by omega) A start m₁
      (anchored_strip_odd (by omega) f g)
  have second : (∫ q, w q * B q ∂(μ.prod μ)) =
      -(∫ q, longStripFactor β (s+d) (t+d) q * (w q * B q) ∂(μ.prod μ)) :=
    wilson_long_strip_end_identity β (by omega) ht B start m₂
      (anchored_strip_odd ht f g)
  have absRead (x y : ℕ) (q : HistoryPair a n N) :
      |anchoredStripRead x y f g q| ≤ (4 * (y-x : ℕ) * (F * G)) := by
    unfold anchoredStripRead
    rw [abs_mul]
    have tail : |∑ j ∈ Finset.Ioc x y, (f (extendHistory q.1 j) - f (extendHistory q.2 j))| ≤
        ((y-x : ℕ) : ℝ) * (2 * F) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ Finset.Ioc x y, 2 * F := Finset.sum_le_sum fun j _ =>
          (abs_sub _ _).trans (by linarith only [hf (extendHistory q.1 j), hf (extendHistory q.2 j)])
        _ = _ := by simp
    have h := (abs_sub (g (q.1 0)) (g (q.2 0))).trans (by linarith only [hg (q.1 0), hg (q.2 0)] :
      |g (q.1 0)| + |g (q.2 0)| ≤ 2 * G)
    refine (mul_le_mul h tail (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq ?_
    ring
  have int (x y : ℕ) (hm : Measurable (fun q => w q * anchoredStripRead x y f g q)) :
      Integrable (fun q => w q * anchoredStripRead x y f g q) (μ.prod μ) := by
    apply Integrable.mono (iw.abs.mul_const (4 * ((y-x : ℕ) : ℝ) * (F * G))) hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (absRead x y q) (abs_nonneg _)).trans (le_abs_self _)
  have diff :
      (∫ q, w q * A q ∂(μ.prod μ)) - (∫ q, w q * B q ∂(μ.prod μ)) =
        ∫ q, w q * (A q - B q) ∂(μ.prod μ) := by
    simp_rw [mul_sub]
    exact (integral_sub (int s t m₁) (int (s+d) (t+d) m₂)).symm
  have e₁ := congrArg Neg.neg first
  have e₂ := congrArg Neg.neg second
  simp only [neg_neg] at e₁ e₂
  have neg_pair :
      -(∫ q, w q * A q ∂(μ.prod μ)) - (-(∫ q, w q * B q ∂(μ.prod μ))) =
        -((∫ q, w q * A q ∂(μ.prod μ)) - (∫ q, w q * B q ∂(μ.prod μ))) := by ring
  rw [← e₁, ← e₂, neg_pair, abs_neg, diff]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  have ia : Integrable (fun q => |w q * (A q - B q)|) (μ.prod μ) := by
    simp_rw [mul_sub]
    exact ((int s t m₁).sub (int (s+d) (t+d) m₂)).abs
  apply integral_mono ia (iw.abs.const_mul _)
  intro q
  change |w q * (A q - B q)| ≤ (8 * (d : ℝ) * (F * G)) * |w q|
  rw [abs_mul, mul_comm (8 * (d : ℝ) * (F * G))]
  exact mul_le_mul_of_nonneg_left (anchored_strip_collar_bound overlap f g hf hg q) (abs_nonneg _)

/-- The translated end bound on the actual bounded physical readouts.
All integrability comes from the Wilson densities and the bounded
observables on this finite history. -/
theorem wilson_translated_end_bound_bm {N s t d : ℕ} (hst : s < t) (overlap : s + d ≤ t)
    (ht : t + d < N) {β : ℝ} (hβ : 0 ≤ β) {start f g : Leaf SUtwo a n → ℝ}
    (hs : BM start) (hfm : Measurable f) (hgm : Measurable g)
    {F G : ℝ} (hf : ∀ X, |f X| ≤ F) (hg : ∀ X, |g X| ≤ G) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let w := pairedPrefixDensity (N := N) β start
    let A := anchoredStripRead (N := N) s t f g
    let B := anchoredStripRead (N := N) (s+d) (t+d) f g
    |(∫ q, longStripFactor β s t q * (w q * A q) ∂(μ.prod μ)) -
      (∫ q, longStripFactor β (s+d) (t+d) q * (w q * B q) ∂(μ.prod μ))| ≤
        (8 * d * (F * G)) * ∫ q, |w q| ∂(μ.prod μ) := by
  have weight := paired_prefix_bm (N := N) hβ hs
  exact wilson_translated_end_bound hst overlap ht β start f g hf hg weight.int
    (weight.1.mul (anchored_strip_measurable s t hfm hgm))
    (weight.1.mul (anchored_strip_measurable (s+d) (t+d) hfm hgm))


private theorem strip_exchange_involutive {N : ℕ} (D : Finset (Fin (N+1))) :
    Function.Involutive (Replica.exch D : HistoryPair a n N → HistoryPair a n N) := by
  intro q
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ D <;> simp [Replica.exch,hi]

private theorem paired_prefix_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {start : Leaf SUtwo a n → ℝ} (s0 : ∀ x, 0 ≤ start x) (q : HistoryPair a n N) :
    0 ≤ pairedPrefixDensity β start q := by
  unfold pairedPrefixDensity pairedHistory
  refine mul_nonneg (mul_nonneg (s0 _) (s0 _)) (Finset.prod_nonneg fun _ _ => ?_)
  simp_rw [temporal_row_ground_density]
  exact mul_nonneg
    ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)
    ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)

/-- The common weight of the two orientations cancels on the
anchored return event. The residual of the two end collars carries
the whole signed strip integral. -/
theorem wilson_strip_unmatched_collars {N s t : ℕ} (hst : s < t) (ht : t < N)
    {β : ℝ} (hβ : 0 ≤ β) {start : Leaf SUtwo a n → ℝ} (hs : BM start)
    (s0 : ∀ x, 0 ≤ start x) (read : HistoryPair a n N → ℝ) (hr : BM read)
    (E : Set (HistoryPair a n N)) (me : MeasurableSet E)
    (odd : ∀ q, read (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) = -read q)
    (retain : ∀ q, (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) ∈ E ↔ q ∈ E) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let w := pairedPrefixDensity (N := N) β start
    (∫ q in E, w q * read q ∂(μ.prod μ)) =
      ∫ q in E, (w q * (1 - min 1 (longStripFactor β s t q))) * read q ∂(μ.prod μ) := by
  classical
  intro μ w
  let D := Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)
  let T : HistoryPair a n N → HistoryPair a n N := Replica.exch D
  let c q := min (w q) (w (T q))
  let F := E.indicator (fun q => c q * read q)
  have pres : MeasurePreserving T (μ.prod μ) (μ.prod μ) := Replica.exch_preserving (trans n SUtwo a) D
  have wb : BM w := paired_prefix_bm (N := N) hβ hs
  have w0 (q : HistoryPair a n N) : 0 ≤ w q := paired_prefix_nonneg hβ s0 q
  have cb : BM c := by
    obtain ⟨C,hC⟩ := wb.2
    refine ⟨wb.1.min (wb.1.comp pres.measurable),C,fun q => ?_⟩
    change |min (w q) (w (T q))| ≤ C
    rw [abs_of_nonneg (le_min (w0 q) (w0 (T q)))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC q))
  have meq (q : HistoryPair a n N) : c (T q) = c q := by
    unfold c
    rw [show T (T q) = q from strip_exchange_involutive D q,min_comm]
  have fodd (q : HistoryPair a n N) : F (T q) = -F q := by
    by_cases h : q ∈ E
    · rw [show F (T q) = c (T q) * read (T q) from Set.indicator_of_mem ((retain q).2 h) _,
        show F q = c q * read q from Set.indicator_of_mem h _, meq]
      exact congrArg (c q * ·) (odd q) |>.trans (mul_neg _ _)
    · rw [show F (T q) = 0 from Set.indicator_of_notMem (h ∘ (retain q).1) _,
        show F q = 0 from Set.indicator_of_notMem h _,neg_zero]
  have hf : Measurable F := (cb.1.mul hr.1).indicator me
  have h := Replica.integral_exch D (ν := trans n SUtwo a) (F := F) hf
  change (∫ q, F (T q) ∂μ.prod μ) = ∫ q, F q ∂μ.prod μ at h
  simp_rw [fodd,integral_neg] at h
  have zero : (∫ q in E, c q * read q ∂μ.prod μ) = 0 := by
    rw [← integral_indicator me]
    change (∫ q, F q ∂μ.prod μ) = 0
    linarith only [h]
  have e (q : HistoryPair a n N) : c q = w q * min 1 (longStripFactor β s t q) := by
    unfold c
    have hw := wilson_strip_density_exchange hst ht β start q
    change w (T q) = _ at hw
    rw [hw,mul_comm (longStripFactor β s t q),mul_min_of_nonneg 1 _ (w0 q),mul_one]
  have changeRead :
      (fun q => (w q * (1 - min 1 (longStripFactor β s t q))) * read q) =
        fun q => w q * read q - c q * read q := by
    funext q
    rw [e]
    ring
  rw [changeRead,integral_sub (wb.mul hr).int.integrableOn (cb.mul hr).int.integrableOn,zero,sub_zero]

/-- On a reciprocal end anchor the absolute signed strip integral is
zero, independent of how many interior slices it contains. -/
theorem wilson_strip_zero_of_reciprocal_collars {N s t : ℕ} (hst : s < t) (ht : t < N)
    {β : ℝ} (hβ : 0 ≤ β) {start : Leaf SUtwo a n → ℝ} (hs : BM start)
    (s0 : ∀ x, 0 ≤ start x) (read : HistoryPair a n N → ℝ) (hr : BM read)
    (E : Set (HistoryPair a n N)) (me : MeasurableSet E)
    (odd : ∀ q, read (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) = -read q)
    (retain : ∀ q, (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) ∈ E ↔ q ∈ E)
    (matched : ∀ q ∈ E, longStripFactor β s t q = 1) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    ∫ q in E, pairedPrefixDensity β start q * read q ∂(μ.prod μ) = 0 := by
  dsimp only
  rw [wilson_strip_unmatched_collars hst ht hβ hs s0 read hr E me odd retain]
  calc
    _ = ∫ q in E, (0 : ℝ) ∂((Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)).prod
        (Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a))) := by
      apply setIntegral_congr_fun me
      intro q hq
      simp [matched q hq]
    _ = 0 := integral_zero _ _

private theorem stripCollarContact_cont {N : ℕ} (s : ℕ) :
    Continuous (stripCollarContact (a := a) (n := n) (N := N) s) := by
  have h (j : ℕ) : Continuous (fun q : Fin (N+1) → Leaf SUtwo a n => extendHistory q j) := by
    unfold extendHistory
    split_ifs <;> exact continuous_apply _
  have left (j : ℕ) (e : Tile a n) : Continuous (fun q : HistoryPair a n N =>
      (lift (extendHistory q.1 j e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp lift_cont).comp ((continuous_apply e).comp ((h j).comp continuous_fst))
  have right (j : ℕ) (e : Tile a n) : Continuous (fun q : HistoryPair a n N =>
      (lift (extendHistory q.2 j e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp lift_cont).comp ((continuous_apply e).comp ((h j).comp continuous_snd))
  exact continuous_finsetSum _ fun e _ =>
    ((left s e).sub (right s e)).inner ((left (s+1) e).sub (right (s+1) e))

/-- Absolute collar estimate for a repeated return. Only the signed
sum of the end contacts is capped. The individual end actions may
be large and cancel in the reciprocal ordering. -/
theorem wilson_strip_absolute_collar {N s t : ℕ} (hst : s < t) (ht : t < N)
    {β : ℝ} (hβ : 0 ≤ β) {start : Leaf SUtwo a n → ℝ} (hs : BM start)
    (s0 : ∀ x, 0 ≤ start x) (read : HistoryPair a n N → ℝ) (hr : BM read)
    (E : Set (HistoryPair a n N)) (me : MeasurableSet E)
    (odd : ∀ q, read (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) = -read q)
    (retain : ∀ q, (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) ∈ E ↔ q ∈ E)
    {M ε : ℝ} (e0 : 0 ≤ ε) (bounded : ∀ q, |read q| ≤ M)
    (cap : ∀ q ∈ E, β*(stripCollarContact s q + stripCollarContact t q) ≤ ε) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let w := pairedPrefixDensity (N := N) β start
    |∫ q in E, w q * read q ∂(μ.prod μ)| ≤ (M*ε) * ∫ q in E, w q ∂(μ.prod μ) := by
  intro μ w
  let R (q : HistoryPair a n N) := 1 - min 1 (longStripFactor β s t q)
  have w0 (q : HistoryPair a n N) : 0 ≤ w q := paired_prefix_nonneg hβ s0 q
  have wb : BM w := paired_prefix_bm hβ hs
  have r0 (q : HistoryPair a n N) : 0 ≤ R q := sub_nonneg.mpr (min_le_left _ _)
  have r1 (q : HistoryPair a n N) : R q ≤ 1 :=
    sub_le_self _ (le_min zero_le_one (Real.exp_pos _).le)
  have rM : Measurable R := by
    simp_rw [R,longStripFactor_eq_contacts]
    exact measurable_const.sub (measurable_const.min (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((stripCollarContact_cont s).measurable.add
        (stripCollarContact_cont t).measurable))))
  have rb : BM R := ⟨rM,1,fun q => by rw [abs_of_nonneg (r0 q)]; exact r1 q⟩
  rw [wilson_strip_unmatched_collars hst ht hβ hs s0 read hr E me odd retain]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  have fi : Integrable (fun q => (w q * R q) * read q) (μ.prod μ) := ((wb.mul rb).mul hr).int
  apply setIntegral_mono_on fi.abs.integrableOn (wb.int.const_mul _).integrableOn me
  intro q hq
  have e : R q ≤ ε := by
    have h := Real.add_one_le_exp (-β*(stripCollarContact s q + stripCollarContact t q))
    have hmin : 1-ε ≤ min 1 (longStripFactor β s t q) := by
      rw [longStripFactor_eq_contacts]
      exact le_min (by linarith) (by nlinarith only [h,cap q hq])
    unfold R
    linarith only [hmin]
  change |(w q * R q) * read q| ≤ (M*ε) * w q
  rw [abs_mul,abs_of_nonneg (mul_nonneg (w0 q) (r0 q))]
  have H := mul_le_mul e (bounded q) (abs_nonneg _) e0
  calc
    _ = w q * (R q * |read q|) := by ring
    _ ≤ w q * (ε*M) := mul_le_mul_of_nonneg_left H (w0 q)
    _ = _ := by ring

/-- The signed action of both collars, with their relative
orientation, is the one quantity paid by the bulk exchange. -/
def stripCollarAction {N : ℕ} (β : ℝ) (s t : ℕ) (q : HistoryPair a n N) : ℝ :=
  β * (stripCollarContact s q + stripCollarContact t q)

theorem longStripFactor_eq_neg_collar_action {N : ℕ} (β : ℝ) (s t : ℕ)
    (q : HistoryPair a n N) :
    longStripFactor β s t q = Real.exp (-stripCollarAction β s t q) := by
  rw [longStripFactor_eq_contacts,stripCollarAction,neg_mul]

/-- Reversing the same strip exchange interchanges the roles of its
two weights and reverses the total collar action. -/
theorem strip_collar_action_exchange {N s t : ℕ} (hst : s < t) (ht : t < N)
    {β : ℝ} (hβ : 0 ≤ β) (q : HistoryPair a n N) :
    stripCollarAction β s t (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) =
      -stripCollarAction β s t q := by
  classical
  let D := Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)
  let T : HistoryPair a n N → HistoryPair a n N := Replica.exch D
  let w := pairedPrefixDensity (N := N) β (fun _ : Leaf SUtwo a n => (1 : ℝ))
  let A := stripCollarAction (a := a) (n := n) (N := N) β s t
  have positive (X Y : Leaf SUtwo a n) : 0 < temporalRow β X Y := by
    rw [temporal_row_ground_density]
    have G := temporal_kernel_ground (a := a) (n := n) hβ
    unfold rowDensity
    rw [G.eigen]
    exact div_pos (mul_pos (Slice.weight_pos a β X Y 1) (G.weight.pos Y))
      (mul_pos G.lam_pos (G.weight.pos X))
  have w0 : 0 < w q := by
    unfold w pairedPrefixDensity pairedHistory
    exact mul_pos (mul_pos one_pos one_pos) (Finset.prod_pos fun _ _ =>
      mul_pos (positive _ _) (positive _ _))
  have law (p : HistoryPair a n N) : w (T p) = Real.exp (-A p) * w p := by
    have h := wilson_strip_density_exchange hst ht β (fun _ => 1) p
    rwa [longStripFactor_eq_neg_collar_action] at h
  have twice := law (T q)
  rw [show T (T q) = q from strip_exchange_involutive D q,law q,←mul_assoc] at twice
  have e : Real.exp (-A (T q)) * Real.exp (-A q) = 1 := by
    apply mul_right_cancel₀ w0.ne'
    rw [one_mul, ← twice]
  rw [← Real.exp_add,← Real.exp_zero] at e
  have eq := Real.exp_injective e
  change A (T q) = -A q
  linarith only [eq]

/-- Select repeated-return pairs by their actual reciprocal action,
using the same event for both orientations. -/
def reciprocalCollarEvent {N : ℕ} (β : ℝ) (s t : ℕ) (ε : ℝ) :
    Set (HistoryPair a n N) :=
  {q | |stripCollarAction β s t q| ≤ ε}

theorem reciprocal_collar_event_measurable {N : ℕ} (β : ℝ) (s t : ℕ) (ε : ℝ) :
    MeasurableSet (reciprocalCollarEvent (a := a) (n := n) (N := N) β s t ε) :=
  measurableSet_le
    ((continuous_const.mul ((stripCollarContact_cont s).add (stripCollarContact_cont t))).abs.measurable)
    measurable_const

/-- Absolute collar control on the actual Wilson event selected by
the net action of reciprocally ordered end returns. -/
theorem wilson_strip_absolute_on_reciprocal_event {N s t : ℕ} (hst : s < t) (ht : t < N)
    {β : ℝ} (hβ : 0 ≤ β) {start : Leaf SUtwo a n → ℝ} (hs : BM start)
    (s0 : ∀ x, 0 ≤ start x) (read : HistoryPair a n N → ℝ) (hr : BM read)
    (odd : ∀ q, read (Replica.exch
      (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) = -read q)
    {M ε : ℝ} (e0 : 0 ≤ ε) (bounded : ∀ q, |read q| ≤ M) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let w := pairedPrefixDensity (N := N) β start
    let E := reciprocalCollarEvent β s t ε
    |∫ q in E, w q * read q ∂(μ.prod μ)| ≤ (M*ε) * ∫ q in E, w q ∂(μ.prod μ) := by
  exact wilson_strip_absolute_collar hst ht hβ hs s0 read hr _
    (reciprocal_collar_event_measurable β s t ε) odd
    (by
      intro q
      change (|stripCollarAction β s t _| ≤ ε) ↔ (|stripCollarAction β s t q| ≤ ε)
      rw [strip_collar_action_exchange hst ht hβ,abs_neg])
    e0 bounded (fun q hq => (le_abs_self (stripCollarAction β s t q)).trans hq)

private theorem anchoredStripRead_abs_le {N s t : ℕ} (f g : Leaf SUtwo a n → ℝ)
    {F G : ℝ} (hf : ∀ X, |f X| ≤ F) (hg : ∀ X, |g X| ≤ G)
    (q : HistoryPair a n N) :
    |anchoredStripRead s t f g q| ≤ 4 * ((t-s : ℕ) : ℝ) * (F*G) := by
  have F0 : 0 ≤ F := (abs_nonneg _).trans (hf 1)
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hg 1)
  unfold anchoredStripRead
  rw [abs_mul]
  have first : |g (q.1 0) - g (q.2 0)| ≤ 2*G :=
    (abs_sub _ _).trans (by linarith only [hg (q.1 0), hg (q.2 0)])
  have rest : |∑ j ∈ Finset.Ioc s t, (f (extendHistory q.1 j) - f (extendHistory q.2 j))| ≤
      ((t-s : ℕ) : ℝ) * (2*F) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.Ioc s t, 2*F :=
        Finset.sum_le_sum fun j _ => (abs_sub _ _).trans
          (by linarith only [hf (extendHistory q.1 j),hf (extendHistory q.2 j)])
      _ = _ := by simp
  exact (mul_le_mul first rest (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The Wilson realization of the absolute collar estimate on the
actual repeated-return event. The duration is measured in physical
time, so a reciprocal action error of size inverse to that duration
has a bounded contribution, regardless of the number of slices. -/
theorem wilson_physical_strip_collar_budget {N s t : ℕ} (hst : s < t) (ht : t < N)
    {β : ℝ} (hβ : 0 ≤ β) {start f g : Leaf SUtwo a n → ℝ}
    (hs : BM start) (s0 : ∀ x, 0 ≤ start x)
    (hfm : Measurable f) (hgm : Measurable g)
    {F G τ ε C : ℝ} (hf : ∀ X, |f X| ≤ F) (hg : ∀ X, |g X| ≤ G)
    (τ0 : 0 ≤ τ) (ε0 : 0 ≤ ε) (cap : τ * ((t-s : ℕ) : ℝ) * ε ≤ C) :
    let μ := Measure.pi (fun _ : Fin (N+1) => trans n SUtwo a)
    let w := pairedPrefixDensity (N := N) β start
    let E := reciprocalCollarEvent β s t ε
    |∫ q in E, w q * (τ * anchoredStripRead s t f g q) ∂(μ.prod μ)| ≤
      (4*(F*G)*C) * ∫ q in E, w q ∂(μ.prod μ) := by
  intro μ w E
  let read (q : HistoryPair a n N) := τ * anchoredStripRead s t f g q
  let M := τ * (4 * ((t-s : ℕ) : ℝ) * (F*G))
  have bounded (q : HistoryPair a n N) : |read q| ≤ M := by
    unfold read M
    rw [abs_mul,abs_of_nonneg τ0]
    exact mul_le_mul_of_nonneg_left (anchoredStripRead_abs_le f g hf hg q) τ0
  have b : BM read :=
    ⟨(anchored_strip_measurable s t hfm hgm).const_mul τ,M,bounded⟩
  have odd (q : HistoryPair a n N) :
      read (Replica.exch (Finset.univ.filter fun j : Fin (N+1) => ¬ (s < j.val ∧ j.val ≤ t)) q) =
        -read q := by
    unfold read
    rw [anchored_strip_odd ht,mul_neg]
  have e := wilson_strip_absolute_on_reciprocal_event hst ht hβ hs s0 read b odd ε0 bounded
  have m0 : 0 ≤ ∫ q in E, w q ∂(μ.prod μ) :=
    setIntegral_nonneg (reciprocal_collar_event_measurable β s t ε) (fun q _ => paired_prefix_nonneg hβ s0 q)
  have FG0 : 0 ≤ F*G := mul_nonneg ((abs_nonneg _).trans (hf 1)) ((abs_nonneg _).trans (hg 1))
  refine e.trans (mul_le_mul_of_nonneg_right ?_ m0)
  change M*ε ≤ 4*(F*G)*C
  unfold M
  nlinarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ 4*(F*G) by positivity)]

private def collarSliceField (X : Leaf SUtwo a n) : Config SUtwo n :=
  chain a (fun _ => (X,1))

private theorem repaint_of_collar_gauge (X Y : Leaf SUtwo a n) (u : Site n → SUtwo.El)
    (h : Lattice.gauge u (collarSliceField X) = collarSliceField Y) :
    repaint a X (fun x => u (plane a 0 x)) = Y := by
  funext e
  have h' := congrArg (fun F : Config SUtwo n => F (plane a 0 e.1,e.2.val)) h
  unfold Lattice.gauge at h'
  change u (plane a 0 e.1) * collarSliceField X (plane a 0 e.1,e.2.val) *
    (u (plane a 0 e.1 + Lattice.step e.2.val))⁻¹ =
      collarSliceField Y (plane a 0 e.1,e.2.val) at h'
  rw [Slice.shift] at h'
  simpa [collarSliceField,repaint] using h'

/-- The first collar fixes its return references. If the second
collar is the same return in reciprocal order, its anchored
relations force one frame for the entire quartet, and the
absolute bulk exchange pays zero net end action. -/
theorem wilson_reciprocal_collar_anchors {N : ℕ} (q : HistoryPair a n N) (s : ℕ) (b : Site n) :
    let U : Fin 4 → Config SUtwo n := ![collarSliceField (extendHistory q.1 s),
      collarSliceField (extendHistory q.2 s), collarSliceField (extendHistory q.1 (s+1)),
      collarSliceField (extendHistory q.2 (s+1))]
    let A := fun p => (lift (SU2.framedBasedReturn (U 0) U b p) : ℍ[ℝ])
    ∃ J : Finset (Fin 4 × Edge (Site n)), J.card ≤ 2 ∧
      ∀ t : ℕ,
        let V : Fin 4 → Config SUtwo n := ![collarSliceField (extendHistory q.1 t),
          collarSliceField (extendHistory q.2 t), collarSliceField (extendHistory q.2 (t+1)),
          collarSliceField (extendHistory q.1 (t+1))]
        let B := fun p => (lift (SU2.framedBasedReturn (V 0) V b p) : ℍ[ℝ])
        (∀ p, (A p).re = (B p).re) →
        (∀ p ∈ J, ∀ q', (A p*A q').re = (B p*B q').re) →
        (∀ p ∈ J, ∀ q' ∈ J, ∀ r, (A p*A q'*A r).re = (B p*B q'*B r).re) →
        ∀ β, longStripFactor β s t q = 1 := by
  intro U A
  obtain ⟨J,hJ,select⟩ := SU2.select_simultaneous_return_anchors (U 0) U b
  refine ⟨J,hJ,?_⟩
  intro t V B hs hp ht β
  obtain ⟨u,hu⟩ := select (V 0) V hs hp ht
  apply longStripFactor_eq_one_of_reciprocal_return β q (fun x => u (plane a 0 x))
  · exact (repaint_of_collar_gauge _ _ u (hu 0)).symm
  · exact (repaint_of_collar_gauge _ _ u (hu 1)).symm
  · exact (repaint_of_collar_gauge _ _ u (hu 3)).symm
  · exact (repaint_of_collar_gauge _ _ u (hu 2)).symm

/-- Constant transport of the temporal frame preserves each native row. -/
theorem temporal_row_common_frame {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) :
    temporalRow β (repaint a X u) (repaint a Y u) = temporalRow β X Y := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  rw [temporal_row_ground_density, temporal_row_ground_density]
  change Slice.weight a β (repaint a X u) (repaint a Y u) 1 * h (repaint a Y u) /
      op μ (fun V W => Slice.weight a β V W 1) h (repaint a X u) =
    Slice.weight a β X Y 1 * h Y / op μ (fun V W => Slice.weight a β V W 1) h X
  rw [G.eigen, G.eigen, Slice.together]
  dsimp only [h, μ, k]
  rw [top_repaint hβ Y u, top_repaint hβ X u]

/-- The gauge-aligned strip exchange pays exactly two crossing
actions, measured with the same transport at both ends. -/
theorem paired_long_strip_transport_action {β : ℝ} (hβ : 0 ≤ β)
    {N s t : ℕ} (hst : s < t) (ht : t < N) (X W : History a n)
    (u : Thread SUtwo a n) :
    let inside (j : ℕ) := decide (s < j ∧ j ≤ t)
    let Y (j : ℕ) := repaint a (W j) u⁻¹
    pairedHistory β N (pickHistory inside X Y)
      (fun j => repaint a (pickHistory (fun j => !inside j) X Y j) u) =
      Real.exp (-β * (stripContact (X s) (Y s) (X (s+1)) (Y (s+1)) +
        stripContact (X t) (Y t) (X (t+1)) (Y (t+1)))) * pairedHistory β N X W := by
  intro inside Y
  have reframe : ∀ V Z : History a n,
      pairedHistory β N V (fun j => repaint a (Z j) u) = pairedHistory β N V Z := by
    intro V Z
    unfold pairedHistory
    simp only [temporal_row_common_frame hβ]
  have old : (fun j => repaint a (Y j) u) = W := by
    funext j
    dsimp [Y]
    rw [repaint_split, mul_inv_cancel, repaint_one]
  rw [reframe, paired_long_strip β hst ht X Y, ← reframe X Y, old]

/-- Match the two sheets at the near and far cuts by the same
transport. Align the second sheet, exchange the strip, and restore
its frame. Only the two outer cuts need to match. -/
theorem paired_long_strip_same_transport {β : ℝ} (hβ : 0 ≤ β)
    {N s t : ℕ} (hst : s < t) (ht : t < N) (X W : History a n)
    (u : Thread SUtwo a n)
    (near : repaint a (X s) u = W s)
    (far : repaint a (X (t+1)) u = W (t+1)) :
    let inside (j : ℕ) := decide (s < j ∧ j ≤ t)
    let Y (j : ℕ) := repaint a (W j) u⁻¹
    pairedHistory β N (pickHistory inside X Y)
      (fun j => repaint a (pickHistory (fun j => !inside j) X Y j) u) =
      pairedHistory β N X W := by
  intro inside Y
  have near' : Y s = X s := by
    dsimp [Y]
    rw [← near, repaint_split, inv_mul_cancel, repaint_one]
  have far' : Y (t+1) = X (t+1) := by
    dsimp [Y]
    rw [← far, repaint_split, inv_mul_cancel, repaint_one]
  have law := paired_long_strip_transport_action hβ hst ht X W u
  change pairedHistory β N (pickHistory inside X Y)
      (fun j => repaint a (pickHistory (fun j => !inside j) X Y j) u) =
        Real.exp (-β * (stripContact (X s) (Y s) (X (s+1)) (Y (s+1)) +
          stripContact (X t) (Y t) (X (t+1)) (Y (t+1)))) * pairedHistory β N X W at law
  rw [law, near', far']
  simp [stripContact]

/-- Compare the two endpoint pairs jointly using a single based
reference on each sheet. The mixed traces reconstruct one common
transport for both pairs, including the winding data. -/
theorem paired_long_strip_transport_of_return_anchors {β : ℝ} (hβ : 0 ≤ β)
    {N s t : ℕ} (hst : s < t) (ht : t < N) (X W : History a n) (b : Site n) :
    let U : Fin 2 → Config SUtwo n := ![collarSliceField (X s), collarSliceField (X (t+1))]
    let V : Fin 2 → Config SUtwo n := ![collarSliceField (W s), collarSliceField (W (t+1))]
    let A := fun p => (lift (SU2.framedBasedReturn (U 0) U b p) : ℍ[ℝ])
    let B := fun p => (lift (SU2.framedBasedReturn (V 0) V b p) : ℍ[ℝ])
    ∃ J : Finset (Fin 2 × Edge (Site n)), J.card ≤ 2 ∧
      ((∀ p, (A p).re = (B p).re) →
      (∀ p ∈ J, ∀ q, (A p*A q).re = (B p*B q).re) →
      (∀ p ∈ J, ∀ q ∈ J, ∀ r, (A p*A q*A r).re = (B p*B q*B r).re) →
      ∃ u : Thread SUtwo a n,
        repaint a (X s) u = W s ∧ repaint a (X (t+1)) u = W (t+1) ∧
        let inside (j : ℕ) := decide (s < j ∧ j ≤ t)
        let Y (j : ℕ) := repaint a (W j) u⁻¹
        pairedHistory β N (pickHistory inside X Y)
          (fun j => repaint a (pickHistory (fun j => !inside j) X Y j) u) =
          pairedHistory β N X W) := by
  intro U V A B
  obtain ⟨J, hJ, select⟩ := SU2.select_simultaneous_return_anchors (U 0) U b
  refine ⟨J, hJ, fun hs hp ht' => ?_⟩
  obtain ⟨g, hg⟩ := select (V 0) V hs hp ht'
  let u : Thread SUtwo a n := fun x => g (plane a 0 x)
  have near : repaint a (X s) u = W s := repaint_of_collar_gauge _ _ g (hg 0)
  have far : repaint a (X (t+1)) u = W (t+1) := repaint_of_collar_gauge _ _ g (hg 1)
  exact ⟨u, near, far, paired_long_strip_same_transport hβ hst ht X W u near far⟩

end
end Foundations.Substitutions.WilsonTick
