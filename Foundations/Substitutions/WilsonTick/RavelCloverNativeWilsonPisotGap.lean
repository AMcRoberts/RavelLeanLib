import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonEnergyCut
import Foundations.Substitutions.Model.NativeMass
import Foundations.Substitutions.Quantum.BonacciPisot

/-! # Connecting the Wilson conditioner to the Pisot native mass-gap theorem

The conditioner's `Target` already carries `PisotSpec.IsPisotPoly`, rational
irreducibility, nonsingularity, and `LengthVec`. For any `2 ≤ P.n`,
`NativeMass` supplies a nonzero offset-changing velocity and a strictly
positive spectral gap `0 < massGap (packet P.pisot P.nonsingular P.lengths)`.

In particular, `bonacci 4` (five letters, one dimension up from the four-letter
`d = 3` system driving the 3D tile field / 4D automata) instantiates `Target`
with an unconditional positive Pisot mass gap. -/

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
open UV.Recut UV.Recut.SpectralBalance GridProduct GridProduct.Block
open Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Model.NativeMass
open Foundations.Substitutions.Quantum
noncomputable section
open scoped Classical

/-- The `NativeMass` packet attached to any conditioner target `P`. -/
def targetPacket (P : Target) :=
  letI := nodeFintype P.pisot P.nonsingular P.lengths
  letI := Classical.decEq (Node P.sigma P.beta P.ell)
  packet P.pisot P.nonsingular P.lengths

/-- For any conditioner target on at least two letters, the native Pisot
velocity is nonzero, ruling out the zero-offset / still sector. -/
theorem target_velocity_ne_zero (P : Target) (size : 2 ≤ P.n) :
    letI := nodeFintype P.pisot P.nonsingular P.lengths
    letI := Classical.decEq (Node P.sigma P.beta P.ell)
    velocity (packet P.pisot P.nonsingular P.lengths) ≠ 0 :=
  velocity_ne_zero P.pisot P.nonsingular P.lengths size

/-- For any conditioner target on at least two letters, the native Pisot
mass gap is strictly positive. -/
theorem target_massGap_pos (P : Target) (size : 2 ≤ P.n) :
    letI := nodeFintype P.pisot P.nonsingular P.lengths
    letI := Classical.decEq (Node P.sigma P.beta P.ell)
    ∃ _ : Nonempty (packet P.pisot P.nonsingular P.lengths).NC,
      0 < massGap (packet P.pisot P.nonsingular P.lengths) :=
  massGap_pos P.pisot P.nonsingular P.lengths size

/-- Construct a conditioner `Target` from `bonacci d` (`1 ≤ d`).
For `d = 3` this is the 4-letter system; for `d = 4` this is the 5-letter
system one dimension up. -/
def bonacciTarget (d : ℕ) (hd : 1 ≤ d) : Target :=
  let hσ := bonacci_irredPisot d hd
  let det := hσ.1
  let β := hσ.2.choose
  let pisot := hσ.2.choose_spec
  let ℓ := (Resolution.exists_lengthVec det pisot).choose
  let lengths := (Resolution.exists_lengthVec det pisot).choose_spec
  { n := d + 1
    sigma := bonacci d
    beta := β
    ell := ℓ
    pisot := pisot
    irreducible := Resolution.rational_irreducible det pisot
    nonsingular := det
    lengths := lengths }

/-- Five-letter bonacci target (one dimension up from the `d = 3` tile field). -/
def bonacci4Target : Target := bonacciTarget 4 (by norm_num)

theorem bonacciTarget_massGap_pos (d : ℕ) (hd : 1 ≤ d) :
    let P := bonacciTarget d hd
    letI := nodeFintype P.pisot P.nonsingular P.lengths
    letI := Classical.decEq (Node P.sigma P.beta P.ell)
    ∃ _ : Nonempty (packet P.pisot P.nonsingular P.lengths).NC,
      0 < massGap (packet P.pisot P.nonsingular P.lengths) :=
  target_massGap_pos (bonacciTarget d hd) (by unfold bonacciTarget; dsimp; omega)

/-- Every `Target` on at least two letters has a realized noncoincident parent/child
pair whose offset strictly changes. -/
theorem target_offset_jump (P : Target) (size : 2 ≤ P.n) :
    ∃ o c : Overlap P.n, P.sigma.RealOverlap P.beta P.ell o ∧ ¬ coincident o ∧
      P.sigma.IsChild P.beta P.ell o c ∧ ¬ coincident c ∧ c.2.2 ≠ o.2.2 := by
  have h := OffsetMotion.not_still size P.pisot P.irreducible P.nonsingular P.lengths
  unfold OffsetMotion.Still at h
  push Not at h
  exact h

/-- Lifting a `d`-letter bonacci supertile (`k ≤ d`) into `bonacci (d + 1)`
preserves the entire tile word verbatim via `Fin.castSucc`. -/
theorem bonacci_iter_lift (d k j : ℕ) (hjk : j + k ≤ d) :
    ((bonacci d).iter k ⟨j, by omega⟩).map Fin.castSucc =
      (bonacci (d + 1)).iter k ⟨j, by omega⟩ := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [iter_step (d := d) k j (by omega), iter_step (d := d + 1) k j (by omega),
      List.map_append]
    congr 1
    · simpa [tower] using ih 0 (by omega)
    · simpa using ih (j + 1) (by omega)

theorem tower_lift (d k : ℕ) (hk : k ≤ d) :
    (tower d k).map Fin.castSucc = tower (d + 1) k := by
  simpa [tower] using bonacci_iter_lift d k 0 (by omega)

/-- The `(d + 2)`-th letter (for `d = 3`, the fifth letter `4 : Fin 5`) does not
appear in `tower (d + 1) k` for `k ≤ d`, and first enters at depth `d + 1`. -/
theorem fifth_letter_not_mem (d k : ℕ) (hk : k ≤ d) :
    (⟨d + 1, by omega⟩ : Fin (d + 2)) ∉ tower (d + 1) k := by
  rw [← tower_lift d k hk]
  intro hmem
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
  have := congrArg Fin.val ha
  dsimp [Fin.castSucc] at this
  omega

theorem fifth_letter_enters (d : ℕ) :
    (⟨d + 1, by omega⟩ : Fin (d + 2)) ∈ tower (d + 1) (d + 1) := by
  obtain ⟨w, _, hw⟩ := tower_succ (d := d + 1) d (by omega)
  rw [hw]
  simp

/-- Every `Target` on at least two letters has an explicit offset-changing
transition with strictly positive survival weight in `targetPacket P`. -/
theorem target_offset_edge_pos (P : Target) (size : 2 ≤ P.n) :
    letI := nodeFintype P.pisot P.nonsingular P.lengths
    letI := Classical.decEq (Node P.sigma P.beta P.ell)
    let C := packet P.pisot P.nonsingular P.lengths
    ∃ a b : C.NC,
      b.val.1.2.2 ≠ a.val.1.2.2 ∧ 0 < C.neutralSurvival a b := by
  let _ := nodeFintype P.pisot P.nonsingular P.lengths
  let _ := Classical.decEq (Node P.sigma P.beta P.ell)
  let C := packet P.pisot P.nonsingular P.lengths
  have hb := zero_lt_one.trans P.pisot.2.1
  have no (x : Node P.sigma P.beta P.ell) : C.coincidence x = false ↔ ¬ coincident x.1 := by
    rw [← coincidence_iff P.pisot P.nonsingular P.lengths x, Bool.not_eq_true]
  obtain ⟨o, c, ro, no', child, nc, diff⟩ := target_offset_jump P size
  have rc := realOverlap_child_realized P.sigma P.beta hb P.ell P.lengths ro child
  let a : C.NC := ⟨⟨o, ro⟩, (no _).mpr no'⟩
  let b : C.NC := ⟨⟨c, rc⟩, (no _).mpr nc⟩
  obtain ⟨e, he, eq⟩ := mem_of_child child
  have hit : C.target a.val e.1 = b.val :=
    C.state_injective ((C.child_normalises a.val e he).symm.trans eq)
  exact ⟨a, b, diff, C.full_entry_positive_of_child a.val b.val ⟨e, he, hit⟩⟩

/-- Discharging `tailCharge` in `EnergyCut` directly supplies `visible`, `prices`,
and `Calibrated` for `JointExistence.Row`. -/
theorem estimates_of_tailCharge {g : YangMills.GaugeGroup} {slope : ℝ} {i : ℕ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} {S : CloverNative.Assembly.Row g slope m o hm X}
    {A : History.Family g slope}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {P : Target} (F : Forest P) (b : Fin F.roots)
    (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) {a D c : ℝ} (an : 0 ≤ a)
    (rate : c + 8 * a < 43 / 192)
    (high : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      EnergyEntry.tailCharge S.spectrum i L a ≤ D + c * bill i L) :
    (S.VisiblePair ∨ anchored g slope m o) ∧ S.Prices ∧ (∃ x, S.Calibrated x) := by
  obtain ⟨hanc, _, _, hexcess, _, hcal⟩ :=
    EnergyEntry.tail_transfer F b hg hs C fit nc an rate high
  exact ⟨.inr hanc, .inl ⟨i, fit, hexcess⟩, hcal⟩

/-- Discharging `tailCharge` reduces full `Hierarchy` existence (`T.Properties o`)
on a selected `Row` to `MobileFailure → S.Wilson` and `Calibrated → Realized`. -/
theorem hierarchy_of_tailCharge {g : YangMills.GaugeGroup} {slope : ℝ} {i : ℕ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} {S : CloverNative.Assembly.Row g slope m o hm X}
    {A : History.Family g slope}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {P : Target} (F : Forest P) (b : Fin F.roots)
    (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) {a D c : ℝ} (an : 0 ≤ a)
    (rate : c + 8 * a < 43 / 192)
    (high : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      EnergyEntry.tailCharge S.spectrum i L a ≤ D + c * bill i L)
    (words : Bands.Wordwise.MobileFailure g slope m o → S.Wilson)
    (build : S.Wilson → (∃ x, S.Calibrated x) → ∃ x, S.Calibrated x ∧ S.Realized x) :
    ∃ T : YangMills.Hierarchy (CloverNative.Assembly.model g slope m hm),
      T.Properties o := by
  have hcal := (estimates_of_tailCharge F b hg hs C fit nc an rate high).2.2
  exact CloverNative.Assembly.complete_row hg hs S
    { words := words
      flat := fun _ _ => hcal
      drift := fun _ _ => hcal
      build := build }

/-- Canonical single-root `Forest` for any `Target` with `2 ≤ P.n`, seeded by
a realized noncoincident overlap from `target_offset_jump`. -/
noncomputable def canonicalForest (P : Target) (size : 2 ≤ P.n) : Forest P where
  roots := 1
  seed := fun _ => (target_offset_jump P size).choose
  realized := fun _ => (target_offset_jump P size).choose_spec.choose_spec.1

theorem canonicalForest_noncoincident (P : Target) (size : 2 ≤ P.n) :
    ¬ coincident ((canonicalForest P size).seed ⟨0, Nat.zero_lt_one⟩) :=
  (target_offset_jump P size).choose_spec.choose_spec.2.1

/-- Explicit `Forest` on `bonacci4Target` (the 5-letter system one dimension up
from the `d = 3` tile field). -/
noncomputable def bonacci4Forest : Forest bonacci4Target :=
  canonicalForest bonacci4Target (by unfold bonacci4Target bonacciTarget; dsimp; omega)

/-- Specialization of `hierarchy_of_tailCharge` to `bonacci4Target` and
`bonacci4Forest`, eliminating all `Target` and `Forest` parameters. -/
theorem bonacci4_hierarchy_of_tailCharge {g : YangMills.GaugeGroup} {slope : ℝ} {i : ℕ}
    {m o : ℕ → ℕ} {hm : StrictMono m}
    {X : ℕ → ℝ → ℝ} {S : CloverNative.Assembly.Row g slope m o hm X}
    {A : History.Family g slope}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {a D c : ℝ} (an : 0 ≤ a) (rate : c + 8 * a < 43 / 192)
    (high : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      EnergyEntry.tailCharge S.spectrum i L a ≤ D + c * bill i L)
    (words : Bands.Wordwise.MobileFailure g slope m o → S.Wilson)
    (build : S.Wilson → (∃ x, S.Calibrated x) → ∃ x, S.Calibrated x ∧ S.Realized x) :
    ∃ T : YangMills.Hierarchy (CloverNative.Assembly.model g slope m hm),
      T.Properties o :=
  hierarchy_of_tailCharge bonacci4Forest ⟨0, Nat.zero_lt_one⟩ hg hs C fit
    (canonicalForest_noncoincident bonacci4Target (by unfold bonacci4Target bonacciTarget; dsimp; omega))
    an rate high words build

/-- Every indexed occurrence `F.node d b j` in a `Forest P` is a realized overlap
of `P.sigma`, hence defines a node in `targetPacket P`. -/
theorem forest_node_realized {P : Target} (F : Forest P) (d : ℕ)
    (b : Fin F.roots) (j : F.Index d b) :
    P.sigma.RealOverlap P.beta P.ell (F.node d b j) := by
  have hb : 0 < P.beta := zero_lt_one.trans P.pisot.2.1
  induction d with
  | zero =>
    have hmem : F.node 0 b j ∈ [F.seed b] := by
      change (F.row 0 b).get j ∈ _
      exact List.get_mem _ j
    rw [List.mem_singleton.mp hmem]
    exact F.realized b
  | succ d ih =>
    let expand := P.sigma.trapSub P.beta P.ell
    have hmem : F.node (d + 1) b j ∈ (F.row d b).flatMap expand := by
      change (F.row (d + 1) b).get j ∈ _
      have heq : F.row (d + 1) b = (F.row d b).flatMap expand := rfl
      rw [← heq]
      exact List.get_mem _ j
    obtain ⟨o, ho, hchild⟩ := List.mem_flatMap.mp hmem
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ho
    have hro : P.sigma.RealOverlap P.beta P.ell (F.node d b k) := ih k
    rw [← hk] at hchild
    have hov : IsOverlap P.ell (F.node d b k) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hro
      exact h
    exact PisotSpec.realOverlap_child_realized P.sigma P.beta hb P.ell P.lengths hro
      (P.sigma.trapSub_mem P.lengths hb hov hchild)

/-- Pull an observable on the noncoincident nodes `(targetPacket P).NC` of `NativeMass`
back to the Wilson tick `t : G.Tick` through `p : Plan P clock G`. -/
noncomputable def planNcPull {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (d : ℕ) (t : G.Tick)
    (f : letI := nodeFintype P.pisot P.nonsingular P.lengths
         letI := Classical.decEq (Node P.sigma P.beta P.ell)
         (packet P.pisot P.nonsingular P.lengths).NC → ℝ) : ℝ :=
  letI := nodeFintype P.pisot P.nonsingular P.lengths
  letI := Classical.decEq (Node P.sigma P.beta P.ell)
  let C := packet P.pisot P.nonsingular P.lengths
  p.pull d t fun b j =>
    if hnc : coincident (p.forest.node d b j) then 0
    else
      let x : Node P.sigma P.beta P.ell := ⟨p.forest.node d b j, forest_node_realized p.forest d b j⟩
      have hco : C.coincidence x = false :=
        (Bool.not_eq_true _).mp ((coincidence_iff P.pisot P.nonsingular P.lengths x).not.mpr hnc)
      f ⟨x, hco⟩

theorem planNcPull_one {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (d : ℕ) (t : G.Tick) :
    planNcPull p d t (fun _ => 1) = p.openMass d t := by
  unfold planNcPull Plan.openMass Plan.pull
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : coincident (p.forest.node d b j) <;> simp [h]

theorem planNcPull_payment {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (s : G.State) :
    planNcPull p (clock.depth s.rank) s.time (fun _ => 1) =
      if s.paid then 0 else 1 := by
  rw [planNcPull_one, p.payment_read s]

/-- Push any `NativeMass` noncoincident-node observable `f` from `WilsonConditioner.Plan`
to the `ovLen`-weighted geometric sum over `p.forest.Index d b`. -/
theorem planNcPull_push {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (d : ℕ)
    (f : letI := nodeFintype P.pisot P.nonsingular P.lengths
         letI := Classical.decEq (Node P.sigma P.beta P.ell)
         (packet P.pisot P.nonsingular P.lengths).NC → ℝ) :
    letI := nodeFintype P.pisot P.nonsingular P.lengths
    letI := Classical.decEq (Node P.sigma P.beta P.ell)
    let C := packet P.pisot P.nonsingular P.lengths
    P.beta ^ d * ∑ t, planNcPull p d t f =
      ∑ b, p.scale b * ∑ j : p.forest.Index d b,
        ovLen P.ell (p.forest.node d b j) *
          if hnc : coincident (p.forest.node d b j) then 0
          else
            let x : Node P.sigma P.beta P.ell :=
              ⟨p.forest.node d b j, forest_node_realized p.forest d b j⟩
            have hco : C.coincidence x = false :=
              (Bool.not_eq_true _).mp
                ((coincidence_iff P.pisot P.nonsingular P.lengths x).not.mpr hnc)
            f ⟨x, hco⟩ := by
  exact p.push d _

/-- Pulled-back Pisot offset/separation observable on Wilson ticks `G.Tick`. -/
noncomputable def planOffsetPull {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (d : ℕ) (t : G.Tick) : ℝ :=
  planNcPull p d t (fun x => x.val.1.2.2)

theorem planNcPull_nonneg {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (d : ℕ) (t : G.Tick)
    {f : letI := nodeFintype P.pisot P.nonsingular P.lengths
         letI := Classical.decEq (Node P.sigma P.beta P.ell)
         (packet P.pisot P.nonsingular P.lengths).NC → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ planNcPull p d t f := by
  unfold planNcPull Plan.pull
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro j _
  dsimp only
  split_ifs
  · exact mul_nonneg (p.nonneg d t b j) le_rfl
  · exact mul_nonneg (p.nonneg d t b j) (hf _)

theorem planNcPull_abs_le {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (d : ℕ) (t : G.Tick)
    {f : letI := nodeFintype P.pisot P.nonsingular P.lengths
         letI := Classical.decEq (Node P.sigma P.beta P.ell)
         (packet P.pisot P.nonsingular P.lengths).NC → ℝ}
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |planNcPull p d t f| ≤ M * p.openMass d t := by
  unfold planNcPull Plan.openMass Plan.pull
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hm : 0 ≤ p.mass d t b j := p.nonneg d t b j
  dsimp only
  split_ifs with hnc
  · simp
  · rw [abs_mul, abs_of_nonneg hm]
    calc p.mass d t b j * |f _| ≤ p.mass d t b j * M :=
          mul_le_mul_of_nonneg_left (hf _) hm
      _ = M * (p.mass d t b j * 1) := by ring

theorem planNcPull_layer_le {P : Target} {clock : Clock} {G : Grid}
    (p : Plan P clock G) (fit : radius G.start ≤ traceRadius)
    (K r : ℕ) (hk : K ≤ G.horizon) :
    G.layer K r ≤ ∑ t, planNcPull p (clock.depth r) t (fun _ => 1) := by
  simp_rw [planNcPull_one]
  exact p.layer_le fit K r hk

private theorem flat_sum_gap {α : Type*} (w : List α) (f : α → List α) (g : α → ℝ) :
    ((w.flatMap f).map g).sum = (w.map fun a => ((f a).map g).sum).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.flatMap_cons, ih]

private theorem scale_sum_gap {α : Type*} (w : List α) (f : α → ℝ) (s : ℝ) :
    (w.map fun a => s * f a).sum = s * (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_add]

private theorem legal_row_gap {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (k : ℕ) :
    ∀ c ∈ wordIter (σ.trapSub β ℓ) k o, σ.RealOverlap β ℓ c := by
  induction k with
  | zero =>
    intro c hc
    have eq : c = o := by simpa [wordIter] using hc
    exact eq.symm ▸ real
  | succ k ih =>
    intro c hc
    obtain ⟨p, hp, edge⟩ := List.mem_flatMap.mp hc
    have actual := ih p hp
    have hov : IsOverlap ℓ p := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := actual
      exact h
    exact PisotSpec.realOverlap_child_realized σ β hb ℓ lengths actual
      (σ.trapSub_mem lengths hb hov edge)

private theorem row_length_gap {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (k : ℕ) :
    ((wordIter (σ.trapSub β ℓ) k o).map (ovLen ℓ)).sum = β ^ k * ovLen ℓ o := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter, flat_sum_gap]
    calc
      _ = ((wordIter (σ.trapSub β ℓ) k o).map (fun p => β * ovLen ℓ p)).sum := by
        congr 1
        apply List.map_congr_left
        intro p hp
        have hov : IsOverlap ℓ p := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := legal_row_gap lengths hb real k p hp
          exact h
        exact σ.trapSub_len lengths hb hov
      _ = β * (((wordIter (σ.trapSub β ℓ) k o).map (ovLen ℓ)).sum) := scale_sum_gap _ _ _
      _ = β ^ (k + 1) * ovLen ℓ o := by rw [ih, pow_succ']; ring

private theorem arbitrary_depth_gap {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {L : ℕ} {q : ℝ}
    (decay : ∀ o, σ.RealOverlap β ℓ o → ∀ b : ℕ,
      unmatchedWidth σ β ℓ (b * L) o ≤ q ^ b * (β ^ (b * L) * ovLen ℓ o))
    {o : Overlap n} (real : σ.RealOverlap β ℓ o) (d : ℕ) :
    unmatchedWidth σ β ℓ d o ≤ q ^ (d / L) * (β ^ d * ovLen ℓ o) := by
  let r := d % L
  let b := d / L
  have e : r + b * L = d := by
    unfold r b
    rw [Nat.mul_comm, Nat.mod_add_div]
  let w := wordIter (σ.trapSub β ℓ) r o
  calc
    _ = (w.map fun a => unmatchedWidth σ β ℓ (b * L) a).sum := by
      conv_lhs => rw [← e, unmatchedWidth, wordIter_add, flat_sum_gap]
      rfl
    _ ≤ (w.map fun a => (q ^ b * β ^ (b * L)) * ovLen ℓ a).sum := by
      apply List.sum_le_sum
      intro a ha
      exact (decay a (legal_row_gap lengths hb real r a ha) b).trans_eq (mul_assoc _ _ _).symm
    _ = (q ^ b * β ^ (b * L)) * (β ^ r * ovLen ℓ o) := by
      rw [scale_sum_gap]
      exact congrArg (fun z => q ^ b * β ^ (b * L) * z) (row_length_gap lengths hb real r)
    _ = _ := by
      have ep : β ^ d = β ^ r * β ^ (b * L) := by rw [← pow_add, e]
      rw [ep]
      unfold b
      ring

/-- Every `M`-bounded `NativeMass` noncoincident-node observable pulled back to
Wilson ticks via `Plan` decays geometrically at the Pisot `unmatched_decay` rate
for any `clock : Clock` and rank `r` (at `clock.depth r`), matching `Target.all_ranks`. -/
theorem planNcPull_decay (P : Target) :
    ∃ (L : ℕ) (q : ℝ), 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ {G : Grid} {clock : Clock} (p : Plan P clock G) (r : ℕ)
        {f : letI := nodeFintype P.pisot P.nonsingular P.lengths
             letI := Classical.decEq (Node P.sigma P.beta P.ell)
             (packet P.pisot P.nonsingular P.lengths).NC → ℝ}
        {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M),
        ∑ t : G.Tick, |planNcPull p (clock.depth r) t f| ≤
          M * (q ^ (clock.depth r / L) * (G.denominator : ℝ)) := by
  obtain ⟨L, q, lp, qn, lt, decay⟩ := unmatched_decay P.pisot P.irreducible P.nonsingular P.lengths
  refine ⟨L, q, lp, qn, lt, fun {G clock} p r {f M} hM hf => ?_⟩
  have hb := zero_lt_one.trans P.pisot.2.1
  have hsum : ∑ t : G.Tick, |planNcPull p (clock.depth r) t f| ≤
      M * ∑ t : G.Tick, p.openMass (clock.depth r) t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => planNcPull_abs_le p (clock.depth r) t hf
  have hopen : ∑ t : G.Tick, p.openMass (clock.depth r) t ≤
      q ^ (clock.depth r / L) * (G.denominator : ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos hb (clock.depth r))
    rw [p.open_mass_eq, ← p.root_mass, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    exact (mul_le_mul_of_nonneg_left
      (arbitrary_depth_gap P.lengths hb decay (p.forest.realized b) (clock.depth r))
      (p.scale_nonneg b)).trans (le_of_eq (by ring))
  exact hsum.trans (mul_le_mul_of_nonneg_left hopen hM)

/-- The pulled-back Pisot offset observable `planOffsetPull` decays geometrically
at `clock.depth r`, bounded by the total tile length `∑ a, P.ell a`. -/
theorem planOffsetPull_decay (P : Target) :
    ∃ (L : ℕ) (q : ℝ), 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ {G : Grid} {clock : Clock} (p : Plan P clock G) (r : ℕ),
        ∑ t : G.Tick, |planOffsetPull p (clock.depth r) t| ≤
          (∑ a, P.ell a) * (q ^ (clock.depth r / L) * (G.denominator : ℝ)) := by
  obtain ⟨L, q, lp, qn, lt, hdec⟩ := planNcPull_decay P
  refine ⟨L, q, lp, qn, lt, fun {G clock} p r => ?_⟩
  have hM : 0 ≤ ∑ a, P.ell a := Finset.sum_nonneg fun a _ => (P.lengths.1 a).le
  refine hdec p r hM fun x => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hov⟩ := x.val.2
  have hc1 : P.ell x.val.1.1 ≤ ∑ a, P.ell a :=
    Finset.single_le_sum (fun a _ => (P.lengths.1 a).le) (Finset.mem_univ x.val.1.1)
  have hc2 : P.ell x.val.1.2.1 ≤ ∑ a, P.ell a :=
    Finset.single_le_sum (fun a _ => (P.lengths.1 a).le) (Finset.mem_univ x.val.1.2.1)
  rw [abs_le]
  exact ⟨by linarith [hov.2], by linarith [hov.1]⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
