import Foundations.Spectral.ReplicaCluster
import Foundations.Substitutions.WilsonTick.FieldContinuumHistoryLoss
import Foundations.Substitutions.WilsonTick.BridgeExchangeLoss
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Replica exchanges with the parents held fixed. Only the active
component attached to the incoming disagreement can carry the
terminal signed readout. -/

namespace Foundations.Spectral.ReplicaCluster

open MeasureTheory
open scoped BigOperators ENNReal Quaternion

noncomputable section

variable {I V Ω : Type*} [DecidableEq I] [DecidableEq V] [Fintype V]
  [MeasurableSpace Ω]

/-- Active interaction sets that connect an incoming disagreement to the readout. -/
def reachedSets (support : I → Finset V) (s : Finset I)
    (parents read : Finset V) : Finset (Finset I) := by
  classical
  exact s.powerset.filter (fun A => ∃ v ∈ read, Reached support A parents v)

/-- Integrated cancellation for two histories whose sources are fixed.
The exchange acts only on free records. No comparison of the full
exterior densities is required. -/
theorem pinned_reached_integral (support : I → Finset V)
    (μ : Measure Ω) (w b : I → Ω → ℝ) (s : Finset I)
    (parents read : Finset V) (g : Ω → ℝ) (swap : Finset V → Ω → Ω)
    (preserve : ∀ R, Disjoint R parents → MeasurePreserving (swap R) μ μ)
    (base : ∀ i R q, Disjoint R parents → b i (swap R q) = b i q)
    (localWeight : ∀ i R q, Disjoint R parents →
      (Disjoint (support i) R ∨ support i ⊆ R) → w i (swap R q) = w i q)
    (sign : ∀ R q, Disjoint R parents → read ⊆ R → g (swap R q) = -g q)
    (integrable : ∀ A ∈ s.powerset,
      Integrable (fun q => (∏ i ∈ A, (w i q-b i q)) * (∏ i ∈ s \ A, b i q) * g q) μ) :
    (∫ q, (∏ i ∈ s, w i q)*g q ∂μ) =
      ∑ A ∈ reachedSets support s parents read,
        ∫ q, (∏ i ∈ A, (w i q-b i q)) * (∏ i ∈ s \ A, b i q) * g q ∂μ := by
  classical
  let F := fun (A : Finset I) q => (∏ i ∈ A, (w i q-b i q)) * (∏ i ∈ s \ A, b i q) * g q
  have vanish (A : Finset I) (hs : A ∈ s.powerset) (hA : ¬∃ v ∈ read, Reached support A parents v) :
      ∫ q, F A q ∂μ = 0 := by
    obtain ⟨P,hparent,hread,legal⟩ :=
      (separated_or_reached support A parents read).resolve_right hA
    let R := Finset.univ \ P
    have pinned : Disjoint R parents := Finset.disjoint_left.mpr fun v hv h =>
      (Finset.mem_sdiff.mp hv).2 (hparent h)
    have allRead : read ⊆ R := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => (Finset.disjoint_left.mp hread) he hv⟩
    have okay (i : I) (hi : i ∈ A) : Disjoint (support i) R ∨ support i ⊆ R := by
      rcases legal i hi with h|h
      · exact .inr fun v hv => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,fun he => (Finset.disjoint_left.mp h) hv he⟩
      · exact .inl (Finset.disjoint_left.mpr fun v hv he => (Finset.mem_sdiff.mp he).2 (h hv))
    have eq (x : Ω) : F A (swap R x) = -F A x := by
      dsimp [F]
      rw [sign R x pinned allRead, mul_neg]
      have hactive : (∏ i ∈ A, (w i (swap R x) - b i (swap R x))) =
          ∏ i ∈ A, (w i x - b i x) :=
        Finset.prod_congr rfl fun i hi => by
          rw [base i R x pinned, localWeight i R x pinned (okay i hi)]
      have hbase : (∏ i ∈ s \ A, b i (swap R x)) = ∏ i ∈ s \ A, b i x :=
        Finset.prod_congr rfl fun i _ => base i R x pinned
      rw [hactive, hbase]
    have mp := preserve R pinned
    have iF : Integrable (F A) μ := integrable A hs
    have meas : AEStronglyMeasurable (F A) (μ.map (swap R)) := by rw [mp.map_eq]; exact iF.1
    have h : (∫ q, F A (swap R q) ∂μ) = ∫ q, F A q ∂μ := by
      rw [← integral_map mp.measurable.aemeasurable meas,mp.map_eq]
    simp_rw [eq,integral_neg] at h
    linarith only [h]
  have e (q : Ω) : (∏ i ∈ s, w i q)*g q = ∑ A ∈ s.powerset, F A q := by
    have h := product_expansion (fun i (_ : Bool → Bool) => w i q) (fun i => b i q) s id
    rw [h,Finset.sum_mul]
    rfl
  simp_rw [e]
  rw [integral_finsetSum _ integrable]
  unfold reachedSets
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset
    (fun A => ∃ v ∈ read, Reached support A parents v)]
  rw [Finset.sum_eq_zero (s := s.powerset.filter (fun A => ¬ ∃ v ∈ read, Reached support A parents v))
    (fun A hA => vanish A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2),add_zero]

end
end Foundations.Spectral.ReplicaCluster

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators ENNReal Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Include the fixed parent when reading a spacetime link. -/
def pinnedHistoryLink (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (v : Fin (N + 1) × Tile a n) : SUtwo.El × SUtwo.El :=
  let state := Fin.cons (α := fun _ => WilsonSlicePair a n) p q v.1
  (state.1 v.2, state.2 v.2)

open Classical in
/-- Only links that actually differ in the two incoming configurations are sources. -/
def pinnedDisagreement (N : ℕ) (p : WilsonSlicePair a n) :
    Finset (Fin (N + 1) × Tile a n) :=
  Finset.univ.filter fun v => v.1 = 0 ∧ p.1 v.2 ≠ p.2 v.2

/-- Exchange a set of spacetime links in the free slices. -/
def exchangePinnedHistory (R : Finset (Fin (N + 1) × Tile a n))
    (q : Fin N → WilsonSlicePair a n) : Fin N → WilsonSlicePair a n :=
  fun j => Replica.exch (Finset.univ.filter fun e => (j.succ, e) ∉ R) (q j)

theorem exchangePinnedHistory_preserving (R : Finset (Fin (N + 1) × Tile a n)) :
    let μ := (trans n SUtwo a).prod (trans n SUtwo a)
    MeasurePreserving (exchangePinnedHistory R) (Measure.pi fun _ : Fin N => μ)
      (Measure.pi fun _ : Fin N => μ) := by
  dsimp only
  exact measurePreserving_pi _ _ fun j =>
    Replica.exch_preserving SUtwo.probHaar (Finset.univ.filter fun e => (j.succ, e) ∉ R)

theorem pinnedHistoryLink_exchange (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (Fin (N + 1) × Tile a n))
    (h : Disjoint R (pinnedDisagreement N p)) (v : Fin (N + 1) × Tile a n) :
    pinnedHistoryLink p (exchangePinnedHistory R q) v =
      if v ∈ R then (pinnedHistoryLink p q v).swap else pinnedHistoryLink p q v := by
  classical
  rcases v with ⟨t, e⟩
  refine Fin.cases ?_ (fun j => ?_) t
  · by_cases he : (0, e) ∈ R
    · have heq : p.1 e = p.2 e := by
        by_contra hn
        exact (Finset.disjoint_left.mp h he) (by simp [pinnedDisagreement, hn])
      simp [pinnedHistoryLink, he, heq]
    · simp [pinnedHistoryLink, he]
  · by_cases he : (j.succ, e) ∈ R <;>
      simp [pinnedHistoryLink, exchangePinnedHistory, Replica.exch, he]

/-- A read supported on moved links reverses sign at its own
slice, with every other slice left available to close the contour. -/
theorem pinnedSliceRead_exchange (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (Fin (N + 1) × Tile a n))
    (h : Disjoint R (pinnedDisagreement N p))
    (i : Fin (N+1)) (S : Finset (Tile a n)) (hS : ∀ e ∈ S, (i, e) ∈ R)
    (f : Leaf SUtwo a n → ℝ)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    f (Fin.cons (α := fun _ => WilsonSlicePair a n) p (exchangePinnedHistory R q) i).1 -
        f (Fin.cons (α := fun _ => WilsonSlicePair a n) p (exchangePinnedHistory R q) i).2 =
      -(f (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).1 - f (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).2) := by
  have he (e : Tile a n) (he : e ∈ S) :=
    pinnedHistoryLink_exchange p q R h (i, e)
  have result (e : Tile a n) (hes : e ∈ S) :
      ((Fin.cons (α := fun _ => WilsonSlicePair a n) p (exchangePinnedHistory R q) i).1 e,
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p (exchangePinnedHistory R q) i).2 e) =
      ((Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).2 e, (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).1 e) := by
    simpa only [hS e hes, if_true, pinnedHistoryLink, Prod.swap] using he e hes
  rw [hf _ (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).2 (fun e he => congrArg Prod.fst (result e he)),
    hf _ (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).1 (fun e he => congrArg Prod.snd (result e he))]
  ring

/-- A read supported on exchanged terminal links changes sign even when all
unread links at the terminal slice were left free. -/
theorem pinnedTerminalRead_exchange (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (Fin (N + 1) × Tile a n))
    (h : Disjoint R (pinnedDisagreement N p))
    (S : Finset (Tile a n)) (hS : ∀ e ∈ S, (Fin.last N, e) ∈ R)
    (f : Leaf SUtwo a n → ℝ)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    f (wilsonHistoryEnd p (exchangePinnedHistory R q)).1 -
        f (wilsonHistoryEnd p (exchangePinnedHistory R q)).2 =
      -(f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2) :=
  pinnedSliceRead_exchange p q R h (Fin.last N) S hS f hf


end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion
noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

private theorem temporalRows_fin {β : ℝ} (hβ : 0 ≤ β)
    (x : Fin (N + 1) → Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∏ j : Fin N, temporalRow β (x j.castSucc) (x j.succ)) =
      (h (x (Fin.last N)) / (lam μ k ^ N * h (x 0))) *
        ∏ j : Fin N, Slice.weight a β (x j.castSucc) (x j.succ) 1 := by
  dsimp only
  let y (i : ℕ) := if hi : i ≤ N then x ⟨i, Nat.lt_succ_of_le hi⟩ else x (Fin.last N)
  have hy (i : Fin (N + 1)) : y i.val = x i := by
    simp [y, Nat.le_of_lt_succ i.isLt]
  have e := (temporal_kernel_ground (a := a) (n := n) hβ).rowDensity_path y N
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range] at e
  change (∏ j : Fin N, rowDensity _ _ _ (y (j.castSucc : Fin (N + 1)).val) (y j.succ.val)) = _ at e
  have hleft : (∏ j : Fin N, rowDensity (trans n SUtwo a) (fun X Y => Slice.weight a β X Y 1)
        (top (trans n SUtwo a) (heatR (G := SUtwo) a β))
        (y (j.castSucc : Fin (N + 1)).val) (y j.succ.val)) =
      ∏ j : Fin N, temporalRow β (x j.castSucc) (x j.succ) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hy, hy, temporal_row_ground_density]
  rw [hleft] at e
  change _ = (_ / (_ * _)) *
    ∏ j : Fin N, Slice.weight a β (y (j.castSucc : Fin (N + 1)).val) (y j.succ.val) 1 at e
  rw [show y N = x (Fin.last N) from hy (Fin.last N), show y 0 = x 0 from hy 0] at e
  simp_rw [hy] at e
  exact e

/-- In the actual vacuum-normalized two-history law the vacuum factor
is supported at the endpoints. In particular, it contributes no
interaction crossing an interior time cut. -/
theorem pinned_history_density_endpoints {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    let endpoint := wilsonHistoryEnd p q
    wilsonHistoryDensity (wilsonDirectPairRow β) p q =
      (h endpoint.1 / (lam μ k ^ N * h p.1) *
        (h endpoint.2 / (lam μ k ^ N * h p.2))) *
        ∏ j : Fin N, (Slice.weight a β (x j.castSucc).1 (x j.succ).1 1 *
          Slice.weight a β (x j.castSucc).2 (x j.succ).2 1) := by
  dsimp only
  unfold wilsonHistoryDensity wilsonDirectPairRow
  let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have e₁ := temporalRows_fin hβ (fun j => (x j).1)
  have e₂ := temporalRows_fin hβ (fun j => (x j).2)
  dsimp only at e₁ e₂
  rw [e₁, e₂]
  simp only [x, Fin.cons_zero, wilsonHistoryEnd]
  ring

private theorem evenPart_finset (β : ℝ) (X : Leaf SUtwo a n) :
    evenPart a β X =
      ∏ f : SmallFace a n, Real.exp ((-β / 2) * SUtwo.price (smallLoop a X f)) := by
  unfold evenPart potential
  rw [show -β * (∑ f, SUtwo.price (smallLoop a X f)) / 2 =
    (-β / 2) * (∑ f, SUtwo.price (smallLoop a X f)) by ring]
  rw [Finset.mul_sum, Real.exp_sum]

/-- Each normalized history consists of temporal plaquette factors,
spatial half-plaquette factors, and vacuum endpoint factors. Only the
temporal factors straddle cuts. -/
theorem pinned_history_density_plaquettes {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    let e := wilsonHistoryEnd p q
    wilsonHistoryDensity (wilsonDirectPairRow β) p q =
      (h e.1 / (lam μ k ^ N * h p.1) * (h e.2 / (lam μ k ^ N * h p.2))) *
      ∏ j : Fin N,
        (∏ z : Tile a n, Real.exp (-β * SUtwo.price ((x j.castSucc).1 z * ((x j.succ).1 z)⁻¹)) *
          Real.exp (-β * SUtwo.price ((x j.castSucc).2 z * ((x j.succ).2 z)⁻¹))) *
        (∏ f : SmallFace a n, Real.exp ((-β / 2) * SUtwo.price (smallLoop a (x j.castSucc).1 f)) *
          Real.exp ((-β / 2) * SUtwo.price (smallLoop a (x j.castSucc).2 f))) *
        (∏ f : SmallFace a n, Real.exp ((-β / 2) * SUtwo.price (smallLoop a (x j.succ).1 f)) *
          Real.exp ((-β / 2) * SUtwo.price (smallLoop a (x j.succ).2 f))) := by
  dsimp only
  rw [pinned_history_density_endpoints hβ p q]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [weight_one, kin_prod, evenPart_finset, Finset.prod_mul_distrib]
  ring

/-- Exchange only the interior slices. At the two cuts and on
the exterior, the source ownership of every link is retained. -/
def pinnedTimeStrip (s t : Fin N) : Finset (Fin (N + 1) × Tile a n) :=
  Finset.univ.filter fun v => s.val < v.1.val ∧ v.1.val ≤ t.val

theorem pinned_time_strip_slice (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s t : Fin N) (i : Fin (N+1)) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    Fin.cons (α := fun _ => WilsonSlicePair a n) p
        (exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t) q) i =
      if s.val < i.val ∧ i.val ≤ t.val then X.swap else X := by
  classical
  intro X
  let R := pinnedTimeStrip (a := a) (n := n) s t
  have disj : Disjoint R (pinnedDisagreement N p) := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    have time0 := ((Finset.mem_filter.mp hd).2).1
    have inside := ((Finset.mem_filter.mp hv).2).1
    rw [time0] at inside
    exact (Nat.not_lt_zero _ inside)
  let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p (exchangePinnedHistory R q) i
  have point (e : Tile a n) : (Y.1 e,Y.2 e) =
      if s.val < i.val ∧ i.val ≤ t.val then (X.2 e,X.1 e) else (X.1 e,X.2 e) := by
    have H := pinnedHistoryLink_exchange p q R disj (i,e)
    change (Y.1 e,Y.2 e) = (if (i,e) ∈ R then (X.2 e,X.1 e) else (X.1 e,X.2 e)) at H
    rw [H]
    simp only [R, pinnedTimeStrip, Finset.mem_filter, Finset.mem_univ, true_and]
  change Y = _
  by_cases h : s.val < i.val ∧ i.val ≤ t.val
  · rw [if_pos h]
    apply Prod.ext <;> funext e
    · exact congrArg Prod.fst ((point e).trans (if_pos h))
    · exact congrArg Prod.snd ((point e).trans (if_pos h))
  · rw [if_neg h]
    apply Prod.ext <;> funext e
    · exact congrArg Prod.fst ((point e).trans (if_neg h))
    · exact congrArg Prod.snd ((point e).trans (if_neg h))

/-- A pinned history and its exchanged continuation keep the
same identity at every exterior slice. -/
theorem pinned_time_strip_involutive (s t : Fin N) :
    Function.Involutive (exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t)) := by
  intro q
  funext j
  let p := q j
  let E := exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t)
  have step (v : Fin N → WilsonSlicePair a n) :
      E v j = if s.val < j.succ.val ∧ j.succ.val ≤ t.val then (v j).swap else v j := by
    simpa only [Fin.cons_succ] using pinned_time_strip_slice p v s t j.succ
  change E (E q) j = _
  rw [step (E q), step q]
  split_ifs <;> simp

/-- The two *actual* temporal crossing costs on the strip. -/
def pinnedTimeStripAction (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (s t : Fin N) : ℝ :=
  let action := fun j : Fin N =>
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    stripContact X.1 X.2 Y.1 Y.2
  β * (action s + action t)

set_option maxHeartbeats 900000 in
/-- In the conditional history with the actual parents pinned,
the ownership exchange changes precisely the two end weights. -/
theorem pinned_time_strip_density_exchange (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) {s t : Fin N} (hst : s < t) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p
      (exchangePinnedHistory (pinnedTimeStrip s t) q) =
      Real.exp (-pinnedTimeStripAction β p q s t) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  classical
  let v := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  let inside := fun i : Fin (N+1) => s.val < i.val ∧ i.val ≤ t.val
  let c := fun j : Fin N => stripContact (v j.castSucc).1 (v j.castSucc).2 (v j.succ).1 (v j.succ).2
  have cut (j : Fin N) : (¬ (inside j.castSucc ↔ inside j.succ)) ↔ j = s ∨ j = t := by
    have ht : s.val < t.val := hst
    change (¬ ((s.val < j.val ∧ j.val ≤ t.val) ↔ (s.val < j.val+1 ∧ j.val+1 ≤ t.val))) ↔
      j = s ∨ j = t
    rw [← Fin.val_inj (a := j) (b := s), ← Fin.val_inj (a := j) (b := t)]
    omega
  have fact (j : Fin N) :
      wilsonDirectPairRow β
        (if inside j.castSucc then (v j.castSucc).swap else v j.castSucc)
        (if inside j.succ then (v j.succ).swap else v j.succ) =
      Real.exp (-β*(if j = s ∨ j = t then c j else 0)) *
        wilsonDirectPairRow β (v j.castSucc) (v j.succ) := by
    by_cases hl : inside j.castSucc <;> by_cases hr : inside j.succ
    · have h := mt (cut j).2 (by simp [hl,hr])
      simp [hl,hr,h,wilsonDirectPairRow,mul_comm]
    · have h := (cut j).1 (by simp [hl,hr])
      rw [if_pos hl, if_neg hr, if_pos h]
      change temporalRow β (v j.castSucc).2 (v j.succ).1 *
          temporalRow β (v j.castSucc).1 (v j.succ).2 = _
      rw [mul_comm]
      exact temporal_cross_cost β _ _ _ _
    · have h := (cut j).1 (by simp [hl,hr])
      rw [if_neg hl, if_pos hr, if_pos h]
      exact temporal_cross_cost β _ _ _ _
    · have h := mt (cut j).2 (by simp [hl,hr])
      simp [hl,hr,h]
  have exchanged :
      wilsonHistoryDensity (wilsonDirectPairRow β) p
        (exchangePinnedHistory (pinnedTimeStrip s t) q) =
      ∏ j : Fin N, Real.exp (-β*(if j = s ∨ j = t then c j else 0)) *
        wilsonDirectPairRow β (v j.castSucc) (v j.succ) := by
    unfold wilsonHistoryDensity
    apply Finset.prod_congr rfl
    intro j _
    rw [pinned_time_strip_slice p q s t j.castSucc, pinned_time_strip_slice p q s t j.succ]
    exact fact j
  rw [exchanged, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have eq : (∑ j : Fin N, if j = s ∨ j = t then c j else 0) = c s + c t := by
    rw [← Finset.sum_filter]
    have e : (Finset.univ.filter fun j : Fin N => j = s ∨ j = t) = {s,t} := by ext j; simp
    rw [e, Finset.sum_pair hst.ne]
  rw [eq]
  change Real.exp (-β * (c s + c t)) * wilsonHistoryDensity _ p q =
    Real.exp (-(β * (c s + c t))) * wilsonHistoryDensity _ p q
  rw [neg_mul]


/-- The unmatched parent pair remains pinned while its proposed
continuation is exchanged. The common part is a submeasure of both
orientations, is invariant under the exchange, and pays a fixed
fraction on every measurable part of the retained path law. -/
theorem pinned_time_strip_owned_measure {β ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {w : (Fin N → WilsonSlicePair a n) → ℝ} (wb : BM w) (w0 : ∀ q, 0 ≤ w q)
    (fixed : ∀ q, w (exchangePinnedHistory (pinnedTimeStrip s t) q) = w q)
    (cap : ∀ q, 0 < w q → pinnedTimeStripAction β p q s t ≤ ε) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let T := exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t)
    let d := fun q => w q * wilsonHistoryDensity (wilsonDirectPairRow β) p q
    let candidate := μ.withDensity (fun q => ENNReal.ofReal (d q))
    let owned := μ.withDensity (fun q => ENNReal.ofReal (min (d q) (d (T q))))
    owned ≤ candidate ∧ owned ≤ candidate.map T ∧ owned.map T = owned ∧
      ENNReal.ofReal (Real.exp (-ε)) • candidate ≤ owned := by
  intro μ T d candidate owned
  have pres : MeasurePreserving T μ μ := exchangePinnedHistory_preserving (pinnedTimeStrip s t)
  have inv : Function.Involutive T := pinned_time_strip_involutive s t
  have db : BM d := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ : WilsonSlicePair a n => (1 : ℝ)) (BM.const 1) (N := N)
    simp only [mul_one] at b
    exact wb.mul b
  have d0 (q) : 0 ≤ d q := mul_nonneg (w0 q) (direct_path_nonneg hβ p q)
  have map_comp (f : (Fin N → WilsonSlicePair a n) → ℝ≥0∞) (mf : Measurable f) :
      (μ.withDensity f).map T = μ.withDensity (f ∘ T) := by
    ext E he
    rw [Measure.map_apply pres.measurable he, withDensity_apply _ (pres.measurable he),
      withDensity_apply _ he, ← lintegral_indicator (pres.measurable he), ← lintegral_indicator he]
    rw [← pres.lintegral_comp ((mf.comp pres.measurable).indicator he)]
    apply lintegral_congr
    intro q
    by_cases e : T q ∈ E
    · rw [Set.indicator_of_mem (show q ∈ T ⁻¹' E from e) _, Set.indicator_of_mem e _]
      exact (congrArg f (inv q)).symm
    · rw [Set.indicator_of_notMem (show q ∉ T ⁻¹' E from e) _, Set.indicator_of_notMem e _]
  refine ⟨withDensity_mono (Eventually.of_forall fun q => ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    ?_, ?_, ?_⟩
  · rw [show candidate.map T = μ.withDensity (fun q => ENNReal.ofReal (d (T q))) from
      map_comp _ db.1.ennreal_ofReal]
    exact withDensity_mono (Eventually.of_forall fun q => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  · rw [show owned.map T = μ.withDensity (fun q => ENNReal.ofReal (min (d (T q)) (d (T (T q))))) from
      map_comp _ (db.1.min (db.1.comp pres.measurable)).ennreal_ofReal]
    change μ.withDensity (fun q => ENNReal.ofReal (min (d (T q)) (d (T (T q))))) =
      μ.withDensity (fun q => ENNReal.ofReal (min (d q) (d (T q))))
    congr 1
    funext q
    rw [inv, min_comm]
  · change ENNReal.ofReal (Real.exp (-ε)) • μ.withDensity (fun q => ENNReal.ofReal (d q)) ≤ _
    rw [← withDensity_smul _ db.1.ennreal_ofReal]
    apply withDensity_mono
    refine Eventually.of_forall fun q => ?_
    change ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (d q) ≤
      ENNReal.ofReal (min (d q) (d (T q)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    apply le_min
    · exact mul_le_of_le_one_left (d0 q) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ε0))
    · have law : d (T q) = Real.exp (-pinnedTimeStripAction β p q s t) * d q := by
        unfold d T
        rw [fixed, pinned_time_strip_density_exchange β p q hst]
        ring
      rw [law]
      rcases (w0 q).eq_or_lt with zero | positive
      · simp [d, ← zero]
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (cap q positive))) (d0 q)


/-- The complete ordered exterior, including the pinned parents and
the two boundary slices of an exchanged strip. -/
def pinnedTimeStripExterior (p : WilsonSlicePair a n) (s t : Fin N)
    (q : Fin N → WilsonSlicePair a n) :
    {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n :=
  fun i => Fin.cons (α := fun _ => WilsonSlicePair a n) p q i.1

theorem pinned_time_strip_exterior_fixed (p : WilsonSlicePair a n)
    (s t : Fin N) (q : Fin N → WilsonSlicePair a n) :
    pinnedTimeStripExterior p s t (exchangePinnedHistory (pinnedTimeStrip s t) q) =
      pinnedTimeStripExterior p s t q := by
  funext i
  simpa only [pinnedTimeStripExterior, if_neg i.2] using pinned_time_strip_slice p q s t i.1

/-- The owner selection can read the whole ordered exterior, along
with any exterior evidence used to choose the candidate branch.
Both original pins and the two boundary slices remain unchanged. -/
theorem pinned_time_strip_exterior_owned_measure {β ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {W : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) → ℝ}
    (wb : BM W) (w0 : ∀ e, 0 ≤ W e)
    (cap : ∀ q, 0 < W (pinnedTimeStripExterior p s t q) → pinnedTimeStripAction β p q s t ≤ ε) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let T := exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t)
    let d := fun q => W (pinnedTimeStripExterior p s t q) *
      wilsonHistoryDensity (wilsonDirectPairRow β) p q
    let candidate := μ.withDensity (fun q => ENNReal.ofReal (d q))
    let owned := μ.withDensity (fun q => ENNReal.ofReal (min (d q) (d (T q))))
    owned ≤ candidate ∧ owned ≤ candidate.map T ∧ owned.map T = owned ∧
      ENNReal.ofReal (Real.exp (-ε)) • candidate ≤ owned := by
  have M : Measurable (pinnedTimeStripExterior p s t) := by
    apply measurable_pi_lambda
    intro i
    let L (j : Fin (N+1)) (q : Fin N → WilsonSlicePair a n) :=
      Fin.cons (α := fun _ => WilsonSlicePair a n) p q j
    have e (j) : Measurable (L j) := by
      induction j using Fin.cases with
      | zero => exact measurable_const
      | succ j => exact measurable_pi_apply j
    exact e i.1
  exact pinned_time_strip_owned_measure hβ ε0 p hst (Replica.bm_comp wb M)
    (fun _ => w0 _) (fun q => congrArg W (pinned_time_strip_exterior_fixed p s t q)) cap


theorem pinned_time_strip_action_of_continuous {X : Type*} [TopologicalSpace X]
    (β : ℝ) (s t : Fin N) (p : X → WilsonSlicePair a n) (q : X → Fin N → WilsonSlicePair a n)
    (pc : Continuous p) (qc : Continuous q) :
    Continuous (fun x => pinnedTimeStripAction β (p x) (q x) s t) := by
  let v (i : Fin (N+1)) (x : X) := Fin.cons (α := fun _ => WilsonSlicePair a n) (p x) (q x) i
  have vc (i) : Continuous (v i) := by
    induction i using Fin.cases with
    | zero => exact pc
    | succ i => exact (continuous_apply i).comp qc
  have liftc (e : Tile a n) : Continuous (fun Y : Leaf SUtwo a n =>
      (Orient.lift (Y e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)
  let diff (i : Fin (N+1)) (e : Tile a n) (q : X) :=
    (Orient.lift ((v i q).1 e) : ℍ[ℝ]) - Orient.lift ((v i q).2 e)
  have dc (i) (e) : Continuous (diff i e) :=
    ((liftc e).comp (vc i).fst).sub ((liftc e).comp (vc i).snd)
  have C (j : Fin N) :
      Continuous (fun q => stripContact (v j.castSucc q).1 (v j.castSucc q).2
        (v j.succ q).1 (v j.succ q).2) := by
    unfold stripContact
    exact continuous_finsetSum _ fun e _ => (dc j.castSucc e).inner (dc j.succ e)
  exact continuous_const.mul ((C s).add (C t))

theorem pinned_time_strip_action_continuous (β : ℝ) (p : WilsonSlicePair a n)
    (s t : Fin N) : Continuous (fun q => pinnedTimeStripAction β p q s t) :=
  pinned_time_strip_action_of_continuous β s t _ _ continuous_const continuous_id

theorem pinned_time_strip_action_measurable (β : ℝ) (p : WilsonSlicePair a n)
    (s t : Fin N) : Measurable (fun q => pinnedTimeStripAction β p q s t) :=
  (pinned_time_strip_action_continuous β p s t).measurable

theorem pinned_time_strip_action_reverse {β : ℝ} (hβ : 0 ≤ β) (p : WilsonSlicePair a n)
    {s t : Fin N} (hst : s < t) (q : Fin N → WilsonSlicePair a n) :
    pinnedTimeStripAction β p (exchangePinnedHistory (pinnedTimeStrip s t) q) s t =
      -pinnedTimeStripAction β p q s t := by
  let T := exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t)
  let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
  let A := fun q => pinnedTimeStripAction β p q s t
  have row (x y : Leaf SUtwo a n) : 0 < temporalRow β x y := by
    rw [temporal_row_ground_density]
    have G := temporal_kernel_ground (a := a) (n := n) hβ
    unfold rowDensity
    rw [G.eigen]
    exact div_pos (mul_pos (Slice.weight_pos a β x y 1) (G.weight.pos y))
      (mul_pos G.lam_pos (G.weight.pos x))
  have d0 : 0 < d q := by
    unfold d wilsonHistoryDensity wilsonDirectPairRow
    exact Finset.prod_pos fun _ _ => mul_pos (row _ _) (row _ _)
  have law (v) : d (T v) = Real.exp (-A v) * d v :=
    pinned_time_strip_density_exchange β p v hst
  have two := law (T q)
  rw [show T (T q) = q from pinned_time_strip_involutive s t q, law q, ← mul_assoc] at two
  have e : Real.exp (-A (T q)) * Real.exp (-A q) = 1 :=
    mul_right_cancel₀ d0.ne' (by rw [one_mul, ← two])
  rw [← Real.exp_add, ← Real.exp_zero] at e
  change A (T q) = -A q
  linarith only [Real.exp_injective e]

/-- Retain the chosen exterior record only where the actual two
cut actions have a bounded reciprocal sum. The selection is itself
invariant under the ownership exchange. -/
theorem pinned_time_strip_selected_exterior_owned {β ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {W : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) → ℝ}
    (wb : BM W) (w0 : ∀ e, 0 ≤ W e) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let T := exchangePinnedHistory (pinnedTimeStrip (a := a) (n := n) s t)
    let E := {q | |pinnedTimeStripAction β p q s t| ≤ ε}
    let w := E.indicator (fun q => W (pinnedTimeStripExterior p s t q))
    let d := fun q => w q * wilsonHistoryDensity (wilsonDirectPairRow β) p q
    let candidate := μ.withDensity (fun q => ENNReal.ofReal (d q))
    let owned := μ.withDensity (fun q => ENNReal.ofReal (min (d q) (d (T q))))
    owned ≤ candidate ∧ owned ≤ candidate.map T ∧ owned.map T = owned ∧
      ENNReal.ofReal (Real.exp (-ε)) • candidate ≤ owned := by
  intro μ T E w d candidate owned
  have extM : Measurable (pinnedTimeStripExterior p s t) := by
    apply measurable_pi_lambda
    intro i
    let L (j : Fin (N+1)) (q : Fin N → WilsonSlicePair a n) :=
      Fin.cons (α := fun _ => WilsonSlicePair a n) p q j
    have e (j) : Measurable (L j) := by
      induction j using Fin.cases with
      | zero => exact measurable_const
      | succ j => exact measurable_pi_apply j
    exact e i.1
  have em : MeasurableSet E :=
    measurableSet_le (pinned_time_strip_action_measurable β p s t).abs measurable_const
  have same (q) : T q ∈ E ↔ q ∈ E := by
    change (|pinnedTimeStripAction β p (T q) s t| ≤ ε) ↔ (|pinnedTimeStripAction β p q s t| ≤ ε)
    rw [pinned_time_strip_action_reverse hβ p hst, abs_neg]
  obtain ⟨C,hC⟩ := wb.2
  have b : BM w := by
    refine ⟨(wb.1.comp extM).indicator em, max 0 C, fun q => ?_⟩
    by_cases eq : q ∈ E
    · unfold w
      rw [Set.indicator_of_mem eq]
      exact (hC _).trans (le_max_right _ _)
    · unfold w
      rw [Set.indicator_of_notMem eq, abs_zero]
      exact le_max_left _ _
  refine pinned_time_strip_owned_measure hβ ε0 p hst b
    (fun q => Set.indicator_nonneg (fun q _ => w0 (pinnedTimeStripExterior p s t q)) q) ?_ ?_
  · intro q
    unfold w
    by_cases h : q ∈ E
    · rw [Set.indicator_of_mem ((same q).2 h), Set.indicator_of_mem h,
        pinned_time_strip_exterior_fixed]
    · have e := (same q).not.mpr h
      rw [Set.indicator_of_notMem e, Set.indicator_of_notMem h]
  · intro q pos
    have e : q ∈ E := by
      by_contra h
      exact (ne_of_gt pos) (Set.indicator_of_notMem h _)
    exact (le_abs_self _).trans e


/-- Apply a fixed temporal frame to the second history, including
its source when the pair is read as a pinned history. -/
def pinnedStripRepaintPair (u : Thread SUtwo a n) (p : WilsonSlicePair a n) :
    WilsonSlicePair a n := (p.1, repaint a p.2 u)

def pinnedStripRepaint (u : Thread SUtwo a n) (q : Fin N → WilsonSlicePair a n) :
    Fin N → WilsonSlicePair a n := fun j => pinnedStripRepaintPair u (q j)

theorem pinned_strip_repaint_preserving (u : Thread SUtwo a n) :
    let μ := trans n SUtwo a
    let ν := Measure.pi (fun _ : Fin N => μ.prod μ)
    MeasurePreserving (pinnedStripRepaint u) ν ν := by
  intro μ ν
  have repaint_preserving : MeasurePreserving (fun X : Leaf SUtwo a n => repaint a X u) μ μ := by
    exact measurePreserving_pi _ _ fun e : Tile a n =>
      Orient.conj_mp (u e.1) (u (forward a e.1 e.2))
  exact measurePreserving_pi _ _ fun _ => (MeasurePreserving.id μ).prod repaint_preserving

private theorem pinned_strip_repaint_node (u : Thread SUtwo a n) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin (N+1)) :
    Fin.cons (α := fun _ => WilsonSlicePair a n) (pinnedStripRepaintPair u p)
        (pinnedStripRepaint u q) j =
      pinnedStripRepaintPair u (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j) := by
  induction j using Fin.cases <;> simp [pinnedStripRepaint]

theorem pinned_strip_repaint_density {β : ℝ} (hβ : 0 ≤ β) (u : Thread SUtwo a n)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    wilsonHistoryDensity (wilsonDirectPairRow β) (pinnedStripRepaintPair u p)
      (pinnedStripRepaint u q) = wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  unfold wilsonHistoryDensity
  apply Finset.prod_congr rfl
  intro j _
  rw [pinned_strip_repaint_node, pinned_strip_repaint_node]
  unfold wilsonDirectPairRow pinnedStripRepaintPair
  rw [temporal_row_common_frame hβ]

/-- Align, exchange, and restore the original frames. The same
transport is used at both end cuts and at every interior slice. -/
def exchangeTransportedPinnedStrip (u : Thread SUtwo a n) (s t : Fin N) :
    (Fin N → WilsonSlicePair a n) → (Fin N → WilsonSlicePair a n) :=
  pinnedStripRepaint u ∘ exchangePinnedHistory (pinnedTimeStrip s t) ∘ pinnedStripRepaint u⁻¹

theorem exchange_transported_pinned_strip_preserving (u : Thread SUtwo a n) (s t : Fin N) :
    let μ := trans n SUtwo a
    let ν := Measure.pi (fun _ : Fin N => μ.prod μ)
    MeasurePreserving (exchangeTransportedPinnedStrip u s t) ν ν :=
  (pinned_strip_repaint_preserving u).comp
    ((exchangePinnedHistory_preserving (pinnedTimeStrip s t)).comp
      (pinned_strip_repaint_preserving u⁻¹))

theorem exchange_transported_pinned_strip_exterior (u : Thread SUtwo a n)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (s t : Fin N) :
    pinnedTimeStripExterior p s t (exchangeTransportedPinnedStrip u s t q) =
      pinnedTimeStripExterior p s t q := by
  funext i
  let p' := pinnedStripRepaintPair u⁻¹ p
  let q' := pinnedStripRepaint u⁻¹ q
  let q'' := exchangePinnedHistory (pinnedTimeStrip s t) q'
  have ep : pinnedStripRepaintPair u p' = p := by
    simp [p', pinnedStripRepaintPair, repaint_split, mul_inv_cancel, repaint_one]
  have keep := congrFun (pinned_time_strip_exterior_fixed p' s t q') i
  change Fin.cons (α := fun _ => WilsonSlicePair a n) p' q'' i.1 =
    Fin.cons (α := fun _ => WilsonSlicePair a n) p' q' i.1 at keep
  change Fin.cons (α := fun _ => WilsonSlicePair a n) p (pinnedStripRepaint u q'') i.1 = _
  calc
    _ = Fin.cons (α := fun _ => WilsonSlicePair a n) (pinnedStripRepaintPair u p')
        (pinnedStripRepaint u q'') i.1 :=
      congrArg (fun z => Fin.cons (α := fun _ => WilsonSlicePair a n) z
        (pinnedStripRepaint u q'') i.1) ep.symm
    _ = pinnedStripRepaintPair u (Fin.cons (α := fun _ => WilsonSlicePair a n) p' q'' i.1) :=
      pinned_strip_repaint_node u p' q'' i.1
    _ = pinnedStripRepaintPair u (Fin.cons (α := fun _ => WilsonSlicePair a n) p' q' i.1) :=
      congrArg (pinnedStripRepaintPair u) keep
    _ = _ := by
      rw [show Fin.cons (α := fun _ => WilsonSlicePair a n) p' q' i.1 =
        pinnedStripRepaintPair u⁻¹ (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i.1)
          from pinned_strip_repaint_node u⁻¹ p q i.1]
      simp [pinnedTimeStripExterior, pinnedStripRepaintPair, repaint_split, mul_inv_cancel, repaint_one]

/-- In the transported strip the two actions are measured after
one common alignment. Restoring the frame adds no action term. -/
theorem exchange_transported_pinned_strip_density {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    {s t : Fin N} (hst : s < t) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p (exchangeTransportedPinnedStrip u s t q) =
      Real.exp (-(pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p)
        (pinnedStripRepaint u⁻¹ q) s t)) *
      wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  let p' := pinnedStripRepaintPair u⁻¹ p
  let q' := pinnedStripRepaint u⁻¹ q
  let r := exchangePinnedHistory (pinnedTimeStrip s t) q'
  have ep : pinnedStripRepaintPair u p' = p := by
    simp [p', pinnedStripRepaintPair, repaint_split, mul_inv_cancel, repaint_one]
  calc
    _ = wilsonHistoryDensity (wilsonDirectPairRow β) p' r := by
      change wilsonHistoryDensity (wilsonDirectPairRow β) p (pinnedStripRepaint u r) = _
      exact (congrArg (fun x => wilsonHistoryDensity (wilsonDirectPairRow β) x
        (pinnedStripRepaint u r)) ep).symm.trans (pinned_strip_repaint_density hβ u p' r)
    _ = Real.exp (-(pinnedTimeStripAction β p' q' s t)) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p' q' :=
      pinned_time_strip_density_exchange β p' q' hst
    _ = _ := by rw [pinned_strip_repaint_density hβ u⁻¹ p q]

/-- On the native pinned pair, agreement under one frame at both
ends makes the transported ownership exchange exact. -/
theorem exchange_transported_pinned_strip_density_of_agreeing_cuts {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    {s t : Fin N} (hst : s < t) :
    let v := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    repaint a (v s.castSucc).1 u = (v s.castSucc).2 →
    repaint a (v t.succ).1 u = (v t.succ).2 →
    wilsonHistoryDensity (wilsonDirectPairRow β) p (exchangeTransportedPinnedStrip u s t q) =
      wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  intro v near far
  let p' := pinnedStripRepaintPair u⁻¹ p
  let q' := pinnedStripRepaint u⁻¹ q
  let Z := Fin.cons (α := fun _ => WilsonSlicePair a n) p' q'
  have align (i : Fin (N+1)) (eq : repaint a (v i).1 u = (v i).2) :
      (Z i).1 = (Z i).2 := by
    rw [show Z i = pinnedStripRepaintPair u⁻¹ (v i) from pinned_strip_repaint_node u⁻¹ p q i]
    change (v i).1 = repaint a (v i).2 u⁻¹
    rw [← eq, repaint_split, inv_mul_cancel, repaint_one]
  have zero : pinnedTimeStripAction β p' q' s t = 0 := by
    change β * (stripContact (Z s.castSucc).1 (Z s.castSucc).2 (Z s.succ).1 (Z s.succ).2 +
      stripContact (Z t.castSucc).1 (Z t.castSucc).2 (Z t.succ).1 (Z t.succ).2) = 0
    rw [← align s.castSucc near, ← align t.succ far]
    simp [stripContact]
  rw [exchange_transported_pinned_strip_density hβ u p q hst, zero,
    neg_zero, Real.exp_zero, one_mul]

/-- For a selector supported on the two agreeing end cuts, the
transported candidate is exactly the original selected pinned law.
In particular the candidate can be assigned to its actual opposite
continuation without an excess term. -/
theorem exchange_transported_pinned_owned_of_agreement {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {w : (Fin N → WilsonSlicePair a n) → ℝ} (wb : BM w)
    (fixed : ∀ q, w (exchangeTransportedPinnedStrip u s t q) = w q)
    (agree : ∀ q, w q ≠ 0 →
      let v := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
      repaint a (v s.castSucc).1 u = (v s.castSucc).2 ∧
      repaint a (v t.succ).1 u = (v t.succ).2) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let T := exchangeTransportedPinnedStrip u s t
    let candidate := μ.withDensity (fun q =>
      ENNReal.ofReal (w q * wilsonHistoryDensity (wilsonDirectPairRow β) p q))
    candidate.map T = candidate := by
  intro μ T candidate
  let f := fun q => ENNReal.ofReal (w q * wilsonHistoryDensity (wilsonDirectPairRow β) p q)
  have pres : MeasurePreserving T μ μ := exchange_transported_pinned_strip_preserving u s t
  have fm : Measurable f := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ : WilsonSlicePair a n => (1 : ℝ)) (BM.const 1) (N := N)
    simp only [mul_one] at b
    exact (wb.mul b).1.ennreal_ofReal
  have e (q) : f (T q) = f q := by
    unfold f
    rw [fixed q]
    by_cases h : w q = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨near, far⟩ := agree q h
      rw [exchange_transported_pinned_strip_density_of_agreeing_cuts hβ u p q hst near far]
  change (μ.withDensity f).map T = μ.withDensity f
  ext A hA
  rw [Measure.map_apply pres.measurable hA, withDensity_apply _ (pres.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (pres.measurable hA), ← lintegral_indicator hA,
    ← pres.lintegral_comp (fm.indicator hA)]
  apply lintegral_congr
  intro q
  by_cases hq : T q ∈ A
  · rw [Set.indicator_of_mem (show q ∈ T ⁻¹' A from hq) _, Set.indicator_of_mem hq _, e]
  · rw [Set.indicator_of_notMem (show q ∉ T ⁻¹' A from hq) _, Set.indicator_of_notMem hq _]


private theorem pinned_bm_min {Y : Type*} [MeasurableSpace Y] {f g : Y → ℝ}
    (hf : BM f) (hg : BM g) (f0 : ∀ y, 0 ≤ f y) (g0 : ∀ y, 0 ≤ g y) :
    BM (fun y => min (f y) (g y)) := by
  obtain ⟨C,hC⟩ := hf.2
  refine ⟨hf.1.min hg.1, C, fun y => ?_⟩
  change |min (f y) (g y)| ≤ C
  rw [abs_of_nonneg (le_min (f0 y) (g0 y))]
  exact (min_le_left _ _).trans ((le_abs_self _).trans (hC y))

/-- Removing histories before exchanging the strip costs at most
their removed mass in each orientation. The removed histories may
depend on all the fields, including the selected cuts. -/
theorem retained_strip_match_after_removal {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {T : Y → Y} (pres : MeasurePreserving T μ μ)
    {E : Set Y} (hE : MeasurableSet E)
    {d r : Y → ℝ} (db : BM d) (rb : BM r)
    (r0 : ∀ y, 0 ≤ r y) (sub : ∀ y, r y ≤ d y)
    {c : ℝ} (c1 : c ≤ 1) (paid : ∀ y ∈ E, c*d y ≤ d (T y)) :
    c * (∫ y in E, d y ∂μ) ≤
      (∫ y in E, min (r y) (r (T y)) ∂μ) + 2 * ∫ y, (d y-r y) ∂μ := by
  let L := fun y => d y-r y
  have l0 (y) : 0 ≤ L y := sub_nonneg.mpr (sub y)
  have d0 (y) : 0 ≤ d y := (r0 y).trans (sub y)
  have lb : BM L := db.sub rb
  have tb : BM (fun y => L (T y)) := Replica.bm_comp lb pres.measurable
  have mb := pinned_bm_min rb (Replica.bm_comp rb pres.measurable) r0 (fun y => r0 (T y))
  have point (y) (hy : y ∈ E) :
      c * d y ≤ min (r y) (r (T y)) + (L y + L (T y)) := by
    have e : c*d y ≤ min (d y) (d (T y)) :=
      le_min (mul_le_of_le_one_left (d0 y) c1) (paid y hy)
    refine e.trans ?_
    rcases le_total (r y) (r (T y)) with h | h
    · rw [min_eq_left h]
      have h' := min_le_left (d y) (d (T y))
      have n := l0 (T y)
      unfold L at *
      linarith only [h',n]
    · rw [min_eq_right h]
      have h' := min_le_right (d y) (d (T y))
      have n := l0 y
      unfold L at *
      linarith only [h',n]
  have hs := setIntegral_mono_on (μ := μ) (db.int.const_mul c).integrableOn
    (mb.int.add (lb.int.add tb.int)).integrableOn hE point
  change (∫ y in E, c*d y ∂μ) ≤
    ∫ y in E, min (r y) (r (T y)) + (L y + L (T y)) ∂μ at hs
  rw [integral_const_mul, integral_add
    (f := fun y => min (r y) (r (T y))) (g := fun y => L y + L (T y))
    mb.int.integrableOn (lb.int.add tb.int).integrableOn] at hs
  have drop : (∫ y in E, L y + L (T y) ∂μ) ≤ 2 * ∫ y, L y ∂μ := by
    have le := setIntegral_le_integral (μ := μ) (s := E) (lb.int.add tb.int)
      (Eventually.of_forall fun y => add_nonneg (l0 y) (l0 (T y)))
    have eq : (∫ y, L (T y) ∂μ) = ∫ y, L y ∂μ :=
      by
        have h : AEStronglyMeasurable L (μ.map T) := by
          rw [pres.map_eq]
          exact lb.1.aestronglyMeasurable
        rw [← integral_map pres.measurable.aemeasurable h, pres.map_eq]
    refine le.trans_eq ?_
    change (∫ y, L y + L (T y) ∂μ) = _
    rw [integral_add (f := L) (g := fun y => L (T y)) lb.int tb.int, eq]
    ring
  exact hs.trans (add_le_add le_rfl drop)

/-- The two-cut ownership payment survives earlier deletions in the
actual pinned path law. If a bounded-action event has candidate mass
b, then a small earlier loss leaves a new opposite-owned part of
size at least exp(-eps) * b minus twice that loss. -/
theorem transported_pinned_match_after_removal {β ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    (u : Thread SUtwo a n) (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    (E : Set (Fin N → WilsonSlicePair a n)) (hE : MeasurableSet E)
    {w r : (Fin N → WilsonSlicePair a n) → ℝ} (wb : BM w) (w0 : ∀ q, 0 ≤ w q)
    (rb : BM r) (r0 : ∀ q, 0 ≤ r q)
    (sub : ∀ q, r q ≤ w q * wilsonHistoryDensity (wilsonDirectPairRow β) p q)
    (fixed : ∀ q, w (exchangeTransportedPinnedStrip u s t q) = w q)
    (cap : ∀ q ∈ E, pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p)
      (pinnedStripRepaint u⁻¹ q) s t ≤ ε) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let T := exchangeTransportedPinnedStrip u s t
    let d := fun q => w q * wilsonHistoryDensity (wilsonDirectPairRow β) p q
    Real.exp (-ε) * (∫ q in E, d q ∂μ) ≤
      (∫ q in E, min (r q) (r (T q)) ∂μ) + 2 * ∫ q, (d q-r q) ∂μ := by
  intro μ T d
  have pres : MeasurePreserving T μ μ := exchange_transported_pinned_strip_preserving u s t
  have db : BM d := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ : WilsonSlicePair a n => (1 : ℝ)) (BM.const 1) (N := N)
    simp only [mul_one] at b
    exact wb.mul b
  refine retained_strip_match_after_removal pres hE db rb r0 sub
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ε0)) ?_
  intro q hq
  have eq : d (T q) = Real.exp (-(pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p)
      (pinnedStripRepaint u⁻¹ q) s t)) * d q := by
    unfold d T
    rw [fixed q, exchange_transported_pinned_strip_density hβ u p q hst]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (cap q hq)))
    (mul_nonneg (w0 q) (direct_path_nonneg hβ p q))


/-- Swap one pair of leaves after expressing both leaves in a common
frame, then restore their original frames. -/
def exchangeFramedLeaf (u : Thread SUtwo a n) (x : WilsonSlicePair a n) :
    WilsonSlicePair a n :=
  (repaint a x.2 u⁻¹, repaint a x.1 u)

theorem exchange_framed_leaf_involutive (u : Thread SUtwo a n) :
    Function.Involutive (exchangeFramedLeaf u) := by
  intro x
  simp [exchangeFramedLeaf,repaint_split,inv_mul_cancel,mul_inv_cancel,repaint_one]

theorem pinned_strip_repaint_pair_continuous :
    Continuous (fun z : Thread SUtwo a n × WilsonSlicePair a n =>
      pinnedStripRepaintPair z.1 z.2) := by
  have move (X : Thread SUtwo a n × WilsonSlicePair a n → Leaf SUtwo a n)
      (u : Thread SUtwo a n × WilsonSlicePair a n → Thread SUtwo a n)
      (Xc : Continuous X) (uc : Continuous u) :
      Continuous (fun p => repaint a (X p) (u p)) := by
    apply continuous_pi
    intro e
    change Continuous (fun p => u p e.1 * X p e * (u p (forward a e.1 e.2))⁻¹)
    exact (((continuous_apply e.1).comp uc).mul ((continuous_apply e).comp Xc)).mul
      (((continuous_apply (forward a e.1 e.2)).comp uc).inv)
  exact continuous_snd.fst.prodMk (move _ _ continuous_snd.snd continuous_fst)

theorem exchange_framed_leaf_continuous :
    Continuous (fun p : Thread SUtwo a n × WilsonSlicePair a n =>
      exchangeFramedLeaf p.1 p.2) := by
  have h := pinned_strip_repaint_pair_continuous (a := a) (n := n)
  have near := h.comp (continuous_fst.inv.prodMk continuous_snd)
  have far := h.comp (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))
  exact near.snd.prodMk far.snd

/-- The cost is continuous in the alignment and the original
history before any measurable choice of alignment is made. -/
theorem transported_strip_action_continuous (β : ℝ) (p : WilsonSlicePair a n)
    (s t : Fin N) :
    Continuous (fun z : Thread SUtwo a n × (Fin N → WilsonSlicePair a n) =>
      pinnedTimeStripAction β (pinnedStripRepaintPair z.1⁻¹ p)
        (pinnedStripRepaint z.1⁻¹ z.2) s t) := by
  have h := pinned_strip_repaint_pair_continuous (a := a) (n := n)
  have frameC : Continuous (fun z : Thread SUtwo a n × (Fin N → WilsonSlicePair a n) => z.1⁻¹) :=
    continuous_fst.inv
  have pcont : Continuous (fun z : Thread SUtwo a n × (Fin N → WilsonSlicePair a n) =>
      pinnedStripRepaintPair z.1⁻¹ p) := h.comp (frameC.prodMk continuous_const)
  have qcont : Continuous (fun z : Thread SUtwo a n × (Fin N → WilsonSlicePair a n) =>
      pinnedStripRepaint z.1⁻¹ z.2) := by
    apply continuous_pi
    intro j
    exact h.comp (frameC.prodMk ((continuous_apply j).comp continuous_snd))
  exact pinned_time_strip_action_of_continuous β s t _ _ pcont qcont

set_option maxHeartbeats 2500000 in
theorem exchange_framed_leaf_preserving (u : Thread SUtwo a n) :
    let μ := trans n SUtwo a
    MeasurePreserving (exchangeFramedLeaf u) (μ.prod μ) (μ.prod μ) := by
  intro μ
  have frame (w : Thread SUtwo a n) :
      MeasurePreserving (fun X : Leaf SUtwo a n => repaint a X w) μ μ :=
    measurePreserving_pi _ _ fun e : Tile a n =>
      Orient.conj_mp (w e.1) (w (forward a e.1 e.2))
  have h1 : MeasurePreserving
      (fun x : WilsonSlicePair a n => (repaint a x.1 u⁻¹,repaint a x.2 u)) (μ.prod μ) (μ.prod μ) :=
    (frame u⁻¹).prod (frame u)
  have h2 : MeasurePreserving (Prod.swap : WilsonSlicePair a n → WilsonSlicePair a n)
      (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  change MeasurePreserving ((fun x : WilsonSlicePair a n =>
    (repaint a x.1 u⁻¹,repaint a x.2 u)) ∘ Prod.swap) (μ.prod μ) (μ.prod μ)
  exact h1.comp h2

theorem exchange_transported_pinned_strip_apply (u : Thread SUtwo a n) (s t : Fin N)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) :
    exchangeTransportedPinnedStrip u s t q j =
      if s.val < j.succ.val ∧ j.succ.val ≤ t.val then exchangeFramedLeaf u (q j) else q j := by
  have atSlice := pinned_time_strip_slice (1,1) (pinnedStripRepaint u⁻¹ q) s t j.succ
  simp only [Fin.cons_succ] at atSlice
  unfold exchangeTransportedPinnedStrip
  simp only [Function.comp_apply]
  change pinnedStripRepaintPair u
    (exchangePinnedHistory (pinnedTimeStrip s t) (pinnedStripRepaint u⁻¹ q) j) = _
  rw [atSlice]
  split_ifs <;> simp [pinnedStripRepaint,pinnedStripRepaintPair,exchangeFramedLeaf,
    repaint_split,mul_inv_cancel,repaint_one,Prod.swap]

/-- Product Haar splits exactly into fixed exterior coordinates and
free interior coordinates. A transformation chosen on the former
may preserve the latter fibrewise. -/
theorem exterior_selected_pi_preserving {Y G : Type*}
    [MeasurableSpace Y] [MeasurableSpace G] (θ : Measure Y) [IsProbabilityMeasure θ]
    (p : Y) (s t : Fin N)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → Y) → G)
    (Um : Measurable U) (F₀ : Fin N → G → Y → Y)
    (Fm₀ : ∀ j, Measurable (Function.uncurry (F₀ j)))
    (Fp₀ : ∀ j u, MeasurePreserving (F₀ j u) θ θ) :
    let μ := Measure.pi (fun _ : Fin N => θ)
    MeasurePreserving (fun (q : Fin N → Y) j =>
      if s.val < j.succ.val ∧ j.succ.val ≤ t.val then
        F₀ j (U (fun i => Fin.cons (α := fun _ => Y) p q i.1)) (q j)
      else q j) μ μ := by
  classical
  intro μ
  let J := fun j : Fin N => ¬ (s.val < j.succ.val ∧ j.succ.val ≤ t.val)
  let α := Measure.pi (fun _ : Subtype J => θ)
  let γ := Measure.pi (fun _ : {j // ¬ J j} => θ)
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Y) J
  have split : MeasurePreserving E μ (α.prod γ) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => θ) J
  let read (x : Subtype J → Y) (i : {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)}) : Y :=
    if h : i.val.val = 0 then p else
      x ⟨i.val.pred (fun hz => h (congrArg Fin.val hz)), by
        have e := Fin.succ_pred i.val (fun hz => h (congrArg Fin.val hz))
        change ¬ (s.val < (i.val.pred _).succ.val ∧ (i.val.pred _).succ.val ≤ t.val)
        rw [e]
        exact i.property⟩
  have readM : Measurable read := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i.val.val = 0
    · simp only [read,dif_pos h]
      exact measurable_const
    · simp only [read,dif_neg h]
      exact measurable_pi_apply _
  have readE (q : Fin N → Y) : read (E q).1 = (fun i => Fin.cons (α := fun _ => Y) p q i.1) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i.val with hz | ⟨j,hj⟩
    · have h : i.val.val = 0 := congrArg Fin.val hz
      simp only [read,dif_pos h,hz,Fin.cons_zero]
    · have h : i.val.val ≠ 0 := by rw [hj]; simp
      simp only [read,dif_neg h,hj,Fin.cons_succ,Fin.pred_succ]
      rfl
  let F (x : Subtype J → Y) (v : {j // ¬ J j} → Y) := fun j : {j // ¬ J j} =>
    F₀ j.val (U (read x)) (v j)
  have Fm : Measurable (fun z : (Subtype J → Y) × ({j // ¬ J j} → Y) => F z.1 z.2) := by
    apply measurable_pi_lambda
    intro j
    exact (Fm₀ j.val).comp (((Um.comp readM).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have Fp (x : Subtype J → Y) : MeasurePreserving (F x) γ γ :=
    measurePreserving_pi _ _ fun j : {j // ¬ J j} => Fp₀ j.val (U (read x))
  have skew : MeasurePreserving (fun z => (z.1, F z.1 z.2)) (α.prod γ) (α.prod γ) :=
    (MeasurePreserving.id α).skew_product (g := F) Fm (Eventually.of_forall fun x => (Fp x).map_eq)
  let T (q : Fin N → Y) (j : Fin N) :=
    if s.val < j.succ.val ∧ j.succ.val ≤ t.val then F₀ j (U (read (E q).1)) (q j) else q j
  have eq (q : Fin N → Y) : E (T q) = ((E q).1, F (E q).1 (E q).2) := by
    apply Prod.ext
    · funext j
      change T q j.val = q j.val
      exact if_neg j.property
    · funext j
      change T q j.val = F₀ j.val (U (read (E q).1)) (q j.val)
      exact if_pos (not_not.mp j.property)
  have preserve := (split.symm.comp skew).comp split
  have formula (q : Fin N → Y) :
      E.symm ((E q).1, F (E q).1 (E q).2) = fun j =>
        if s.val < j.succ.val ∧ j.succ.val ≤ t.val then
          F₀ j (U (fun i => Fin.cons (α := fun _ => Y) p q i.1)) (q j) else q j := by
    rw [← eq, MeasurableEquiv.symm_apply_apply]
    funext j
    simp only [T,readE]
  exact (funext formula) ▸ preserve

/-- An exterior-dependent gauge is constant on each free-history
fibre. The conditional Haar law on that fibre is preserved exactly. -/
theorem exterior_selected_strip_preserving (p : WilsonSlicePair a n) (s t : Fin N)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Thread SUtwo a n) (Um : Measurable U) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    MeasurePreserving (fun q => exchangeTransportedPinnedStrip
      (U (pinnedTimeStripExterior p s t q)) s t q) μ μ := by
  intro μ
  have h := exterior_selected_pi_preserving ((trans n SUtwo a).prod (trans n SUtwo a)) p s t U Um
    (fun _ => exchangeFramedLeaf) (fun _ => exchange_framed_leaf_continuous.measurable)
    (fun _ => exchange_framed_leaf_preserving)
  have formula : (fun q => exchangeTransportedPinnedStrip (U (pinnedTimeStripExterior p s t q)) s t q) =
      (fun q j => if s.val < j.succ.val ∧ j.succ.val ≤ t.val then
        exchangeFramedLeaf (U (pinnedTimeStripExterior p s t q)) (q j) else q j) := by
    funext q j
    exact exchange_transported_pinned_strip_apply _ s t q j
  rw [formula]
  exact h



/-- Exchanging both ends of a connector in the same frame preserves
its normalized two-sheet row. -/
theorem wilson_pair_row_framed_exchange_both {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (x y : WilsonSlicePair a n) :
    wilsonDirectPairRow β (exchangeFramedLeaf u x) (exchangeFramedLeaf u y) =
      wilsonDirectPairRow β x y := by
  unfold wilsonDirectPairRow exchangeFramedLeaf
  dsimp only
  rw [temporal_row_common_frame hβ,temporal_row_common_frame hβ,mul_comm]

/-- A seam carries the crossing action in the frame in which the
two sheets are compared. -/
def framedConnectorAction (β : ℝ) (u : Thread SUtwo a n) (x y : WilsonSlicePair a n) : ℝ :=
  β*stripContact x.1 (repaint a x.2 u⁻¹) y.1 (repaint a y.2 u⁻¹)

theorem wilson_pair_row_framed_exchange_right {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (x y : WilsonSlicePair a n) :
    wilsonDirectPairRow β x (exchangeFramedLeaf u y) =
      Real.exp (-framedConnectorAction β u x y)*wilsonDirectPairRow β x y := by
  have moved (w z : Leaf SUtwo a n) : temporalRow β w (repaint a z u) =
      temporalRow β (repaint a w u⁻¹) z := by
    have h := temporal_row_common_frame hβ w (repaint a z u) u⁻¹
    simpa only [repaint_split,inv_mul_cancel,repaint_one] using h.symm
  unfold wilsonDirectPairRow exchangeFramedLeaf framedConnectorAction
  dsimp only
  rw [moved x.2 y.1,← neg_mul,temporal_cross_cost,temporal_row_common_frame hβ]

theorem wilson_pair_row_framed_exchange_left {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (x y : WilsonSlicePair a n) :
    wilsonDirectPairRow β (exchangeFramedLeaf u x) y =
      Real.exp (-framedConnectorAction β u x y)*wilsonDirectPairRow β x y := by
  rw [← wilson_pair_row_framed_exchange_both hβ u (exchangeFramedLeaf u x) y,
    exchange_framed_leaf_involutive]
  exact wilson_pair_row_framed_exchange_right hβ u x y

/-- A change of frame leaves the connector free when both frames
induce the same exchange on either shared face. -/
theorem wilson_pair_row_framed_join_of_face_agreement {β : ℝ} (hβ : 0 ≤ β)
    (u v : Thread SUtwo a n) (x y : WilsonSlicePair a n)
    (agree : exchangeFramedLeaf u x = exchangeFramedLeaf v x ∨
      exchangeFramedLeaf u y = exchangeFramedLeaf v y) :
    wilsonDirectPairRow β (exchangeFramedLeaf u x) (exchangeFramedLeaf v y) =
      wilsonDirectPairRow β x y := by
  rcases agree with h|h
  · rw [h, wilson_pair_row_framed_exchange_both hβ]
  · rw [← h, wilson_pair_row_framed_exchange_both hβ]

set_option maxHeartbeats 1000000 in
/-- Glue two exchanged slabs at their actual temporal connector.
The product keeps just the outer contacts and the mixed connector
row. Original row normalization stays in the original history law. -/
theorem chronological_framed_slab_glue {β : ℝ} (hβ : 0 ≤ β)
    (u v : Thread SUtwo a n) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    {s t r : Fin N} (hst : s < t) (htr : t < r) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    let glued := exchangeTransportedPinnedStrip v t r (exchangeTransportedPinnedStrip u s t q)
    wilsonHistoryDensity (wilsonDirectPairRow β) p glued *
      wilsonDirectPairRow β (X t.castSucc) (X t.succ) =
    Real.exp (-(framedConnectorAction β u (X s.castSucc) (X s.succ) +
        framedConnectorAction β v (X r.castSucc) (X r.succ))) *
      wilsonHistoryDensity (wilsonDirectPairRow β) p q *
        wilsonDirectPairRow β (exchangeFramedLeaf u (X t.castSucc)) (exchangeFramedLeaf v (X t.succ)) := by
  intro X glued
  let q' := exchangeTransportedPinnedStrip u s t q
  let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q'
  have node (i : Fin (N+1)) : Y i = if s.val < i.val ∧ i.val ≤ t.val then
      exchangeFramedLeaf u (X i) else X i := by
    induction i using Fin.cases with
    | zero => exact (if_neg (fun h => Nat.not_lt_zero _ h.1)).symm
    | succ j => exact exchange_transported_pinned_strip_apply u s t q j
  have atLeft : Y t.castSucc = exchangeFramedLeaf u (X t.castSucc) := by
    rw [node,if_pos ⟨hst,le_rfl⟩]
  have atRight : Y t.succ = X t.succ := by
    rw [node,if_neg (by simp)]
  have farLeft : Y r.castSucc = X r.castSucc := by
    rw [node,if_neg (fun h => not_le_of_gt htr h.2)]
  have farRight : Y r.succ = X r.succ := by
    rw [node,if_neg (fun h => by simp only [Fin.val_succ] at h; omega)]
  have slabAction (f : Thread SUtwo a n) (b : Fin N → WilsonSlicePair a n) (i j : Fin N) :
      pinnedTimeStripAction β (pinnedStripRepaintPair f⁻¹ p) (pinnedStripRepaint f⁻¹ b) i j =
        framedConnectorAction β f
          (Fin.cons (α := fun _ => WilsonSlicePair a n) p b i.castSucc)
          (Fin.cons (α := fun _ => WilsonSlicePair a n) p b i.succ) +
        framedConnectorAction β f
          (Fin.cons (α := fun _ => WilsonSlicePair a n) p b j.castSucc)
          (Fin.cons (α := fun _ => WilsonSlicePair a n) p b j.succ) := by
    unfold pinnedTimeStripAction
    simp_rw [pinned_strip_repaint_node]
    unfold framedConnectorAction pinnedStripRepaintPair
    exact mul_add _ _ _
  have first := exchange_transported_pinned_strip_density hβ u p q hst
  have second := exchange_transported_pinned_strip_density hβ v p q' htr
  rw [slabAction] at first second
  change _ = Real.exp (-(framedConnectorAction β u (X s.castSucc) (X s.succ)+
    framedConnectorAction β u (X t.castSucc) (X t.succ)))*_ at first
  change _ = Real.exp (-(framedConnectorAction β v (Y t.castSucc) (Y t.succ)+
    framedConnectorAction β v (Y r.castSucc) (Y r.succ)))*_ at second
  rw [atLeft,atRight,farLeft,farRight] at second
  have connector := wilson_pair_row_framed_exchange_right hβ v
    (exchangeFramedLeaf u (X t.castSucc)) (X t.succ)
  rw [wilson_pair_row_framed_exchange_left hβ u (X t.castSucc) (X t.succ)] at connector
  change wilsonHistoryDensity (wilsonDirectPairRow β) p (exchangeTransportedPinnedStrip v t r q')*_ = _
  rw [second,first,connector]
  simp only [neg_add,Real.exp_add]
  ring

private theorem temporal_row_repaint_price {β : ℝ} (hβ : 0 ≤ β)
    (X Y : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    temporalRow β (repaint a X u) (repaint a Y v) =
      Real.exp (-(β * (transition a (repaint a X u) (repaint a Y v) 1 -
        transition a X Y 1))) * temporalRow β X Y := by
  let μ := trans n SUtwo a
  let K (X Y : Leaf SUtwo a n) := Slice.weight a β X Y 1
  let h := top μ (heatR a β)
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  have eigen (Z : Leaf SUtwo a n) : op μ K h Z = lam μ (heatR a β) * h Z :=
    G.eigen Z
  have ground (Z : Leaf SUtwo a n) (q : Thread SUtwo a n) :
      h (repaint a Z q) = h Z := top_repaint hβ Z q
  have spatial (Z : Leaf SUtwo a n) (q : Thread SUtwo a n) :
      evenPart a β (repaint a Z q) = evenPart a β Z := by
    unfold evenPart
    rw [Slice.cost_same]
  have weight : K (repaint a X u) (repaint a Y v) =
      Real.exp (-(β * (transition a (repaint a X u) (repaint a Y v) 1 -
        transition a X Y 1))) * K X Y := by
    unfold K Slice.weight
    rw [spatial, spatial]
    have split : Real.exp (-β * transition a (repaint a X u) (repaint a Y v) 1) =
        Real.exp (-(β * (transition a (repaint a X u) (repaint a Y v) 1 -
          transition a X Y 1))) * Real.exp (-β * transition a X Y 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [split]
    ring
  simp only [temporal_row_ground_density, rowDensity]
  change K (repaint a X u) (repaint a Y v) * h (repaint a Y v) /
    op μ K h (repaint a X u) = _ * (K X Y * h Y / op μ K h X)
  rw [eigen, eigen, ground, ground, weight]
  ring

/-- The two temporal plaquettes carried by one spatial link in the paired row. -/
def pairedTemporalLinkPrice (x y : WilsonSlicePair a n) (e : Tile a n) : ℝ :=
  SUtwo.price (x.1 e * (y.1 e)⁻¹) + SUtwo.price (x.2 e * (y.2 e)⁻¹)

private theorem paired_temporal_price_sum (x y : WilsonSlicePair a n) :
    ∑ e, pairedTemporalLinkPrice x y e =
      transition a x.1 y.1 1 + transition a x.2 y.2 1 := by
  unfold pairedTemporalLinkPrice transition
  rw [Finset.sum_add_distrib]
  simp [connect]

private theorem paired_temporal_link_price_same_frame (u : Thread SUtwo a n)
    (x y : WilsonSlicePair a n) (e : Tile a n) :
    pairedTemporalLinkPrice (exchangeFramedLeaf u x) (exchangeFramedLeaf u y) e =
      pairedTemporalLinkPrice x y e := by
  have repaint_price (w z : Leaf SUtwo a n) (f : Thread SUtwo a n) :
      SUtwo.price (repaint a w f e * (repaint a z f e)⁻¹) =
        SUtwo.price (w e * (z e)⁻¹) := by
    have h : repaint a w f e * (repaint a z f e)⁻¹ =
        f e.1 * (w e * (z e)⁻¹) * (f e.1)⁻¹ := by
      simp only [repaint]
      group
    rw [h, SUtwo.price_conj]
  simp only [pairedTemporalLinkPrice, exchangeFramedLeaf, repaint_price]
  exact add_comm _ _

/-- Frame mismatch is measured by the signed, undivided action of the
temporal plaquettes at the shared connector. -/
def mixedFramedConnectorAction (β : ℝ) (u v : Thread SUtwo a n)
    (x y : WilsonSlicePair a n) : ℝ :=
  β * ∑ e, (pairedTemporalLinkPrice (exchangeFramedLeaf u x) (exchangeFramedLeaf v y) e -
    pairedTemporalLinkPrice x y e)

theorem wilson_pair_row_mixed_framed_exchange {β : ℝ} (hβ : 0 ≤ β)
    (u v : Thread SUtwo a n) (x y : WilsonSlicePair a n) :
    wilsonDirectPairRow β (exchangeFramedLeaf u x) (exchangeFramedLeaf v y) =
      Real.exp (-mixedFramedConnectorAction β u v x y) * wilsonDirectPairRow β x y := by
  unfold mixedFramedConnectorAction wilsonDirectPairRow
  rw [Finset.sum_sub_distrib, paired_temporal_price_sum, paired_temporal_price_sum]
  simp only [exchangeFramedLeaf, temporal_row_repaint_price hβ]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  have signed :
      -(β * (transition a (repaint a x.2 u⁻¹) (repaint a y.2 v⁻¹) 1 - transition a x.2 y.2 1)) +
        -(β * (transition a (repaint a x.1 u) (repaint a y.1 v) 1 - transition a x.1 y.1 1)) =
      -(β * ((transition a (repaint a x.2 u⁻¹) (repaint a y.2 v⁻¹) 1 +
        transition a (repaint a x.1 u) (repaint a y.1 v) 1) -
        (transition a x.1 y.1 1 + transition a x.2 y.2 1))) := by ring
  rw [signed, mul_comm (temporalRow β x.2 y.2) (temporalRow β x.1 y.1)]

theorem mixed_framed_connector_action_zero_of_link_agreement (β : ℝ)
    (u v : Thread SUtwo a n) (x y : WilsonSlicePair a n)
    (agree : ∀ e : Tile a n,
      ((exchangeFramedLeaf u x).1 e, (exchangeFramedLeaf u x).2 e) =
        ((exchangeFramedLeaf v x).1 e, (exchangeFramedLeaf v x).2 e) ∨
      ((exchangeFramedLeaf u y).1 e, (exchangeFramedLeaf u y).2 e) =
        ((exchangeFramedLeaf v y).1 e, (exchangeFramedLeaf v y).2 e)) :
    mixedFramedConnectorAction β u v x y = 0 := by
  unfold mixedFramedConnectorAction
  suffices total : ∑ e, (pairedTemporalLinkPrice (exchangeFramedLeaf u x)
      (exchangeFramedLeaf v y) e - pairedTemporalLinkPrice x y e) = 0 by simp [total]
  apply Finset.sum_eq_zero
  intro e _
  apply sub_eq_zero.mpr
  rcases agree e with left | right
  · calc
      _ = pairedTemporalLinkPrice (exchangeFramedLeaf v x) (exchangeFramedLeaf v y) e := by
        unfold pairedTemporalLinkPrice
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj left
        rw [h₁,h₂]
      _ = _ := paired_temporal_link_price_same_frame v x y e
  · calc
      _ = pairedTemporalLinkPrice (exchangeFramedLeaf u x) (exchangeFramedLeaf u y) e := by
        unfold pairedTemporalLinkPrice
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj right
        rw [← h₁,← h₂]
      _ = _ := paired_temporal_link_price_same_frame u x y e

/-- Pay the actual undivided two-slab action. The shared seam is
counted once, with the frames of its incident slabs. -/
theorem chronological_framed_slab_density {β : ℝ} (hβ : 0 ≤ β)
    (u v : Thread SUtwo a n) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    {s t r : Fin N} (hst : s < t) (htr : t < r) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    wilsonHistoryDensity (wilsonDirectPairRow β) p
      (exchangeTransportedPinnedStrip v t r (exchangeTransportedPinnedStrip u s t q)) =
    Real.exp (-(framedConnectorAction β u (X s.castSucc) (X s.succ) +
      mixedFramedConnectorAction β u v (X t.castSucc) (X t.succ) +
      framedConnectorAction β v (X r.castSucc) (X r.succ))) *
      wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  intro X
  have h := chronological_framed_slab_glue hβ u v p q hst htr
  dsimp only at h
  rw [wilson_pair_row_mixed_framed_exchange hβ, mul_mul_mul_comm, ← Real.exp_add, ← mul_assoc] at h
  rw [show - (framedConnectorAction β u (X s.castSucc) (X s.succ) +
      framedConnectorAction β v (X r.castSucc) (X r.succ)) +
        -mixedFramedConnectorAction β u v (X t.castSucc) (X t.succ) =
      -(framedConnectorAction β u (X s.castSucc) (X s.succ) +
      mixedFramedConnectorAction β u v (X t.castSucc) (X t.succ) +
      framedConnectorAction β v (X r.castSucc) (X r.succ)) by ring] at h
  apply mul_right_cancel₀ ?_ h
  unfold wilsonDirectPairRow
  apply mul_ne_zero <;>
    rw [temporal_row_ground_density, rowDensity] <;>
    exact (div_pos (mul_pos ((temporal_kernel_bounds hβ).pos.trans_le ((temporal_kernel_bounds hβ).low _ _))
      ((temporal_kernel_ground hβ).weight.pos _)) ((temporal_kernel_bounds hβ).op_pos (temporal_kernel_ground hβ).weight _)).ne'

end
end Foundations.Substitutions.WilsonTick
