import Foundations.Substitutions.WilsonTick.Orientation
import YM.Wilson.Symmetry

/-! Common-tree gauge fixing of the actual Wilson law.

A rooted forest on the sites: every non-root site `x` has a parent link `up x` and a parent site
`parent x` of smaller depth. Its tree links are `T`. The prefix gauge product `tau U x` is the
product of the tree link values from the root down to `x`, in parent order. Then
(`tree_fixes`) the gauge transform by `tau U` sets every tree link to `1`, and `tau U` depends only
on the tree links (`tau_congr`).

`tree_disintegration`: for every bounded measurable gauge-invariant `H`,
`∫ H dprior = ∫ H (fixT T U) dprior`, where `fixT T U` sets the tree links to `1` and keeps the
non-tree links. So under a common prescribed tree, the non-tree links of the two replicas are Haar
before the Wilson weight. The proof mixes the tree links of `U` with the non-tree links of an
independent `V` (one half of `exch T`, which preserves the product prior), gauge-fixes by the
prefix products of `U` alone, and uses Haar translation on the non-tree links for fixed `U`.
`wilson_tree` specializes this to `H = F · bare β`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset MeasureTheory YM YM.Lattice YM.Wilson

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side}

/-- A rooted forest on the sites, with parent links. -/
structure Forest (n : Side) where
  depth : Site n → ℕ
  /-- The parent link of a non-root site. -/
  up : Site n → Edge (Site n)
  /-- `true` when `x` is the head of its parent link (parent = tail), `false` when it is the tail. -/
  head : Site n → Bool
  up_end : ∀ x, depth x ≠ 0 →
    (head x = true → (up x).1 + step (up x).2 = x) ∧ (head x = false → (up x).1 = x)
  parent_lt : ∀ x, depth x ≠ 0 →
    depth (if head x then (up x).1 else (up x).1 + step (up x).2) < depth x

namespace Forest

variable (R : Forest n)

/-- The parent site. -/
def parent (x : Site n) : Site n := if R.head x then (R.up x).1 else (R.up x).1 + step (R.up x).2

/-- The tree links. -/
def T [DecidableEq (Edge (Site n))] : Finset (Edge (Site n)) :=
  (univ.filter fun x => R.depth x ≠ 0).image R.up

/-- Prefix gauge product, from the root down to `x`, in parent order. -/
def tau (U : Config G n) (x : Site n) : G.El :=
  if h : R.depth x = 0 then 1
  else tau U (R.parent x) * (if R.head x then U (R.up x) else (U (R.up x))⁻¹)
termination_by R.depth x
decreasing_by exact R.parent_lt x h

lemma tau_root (U : Config G n) (x : Site n) (h : R.depth x = 0) : R.tau U x = 1 := by
  rw [tau]; simp [h]

lemma tau_step (U : Config G n) (x : Site n) (h : R.depth x ≠ 0) :
    R.tau U x = R.tau U (R.parent x) * (if R.head x then U (R.up x) else (U (R.up x))⁻¹) := by
  rw [tau]; simp [h]

/-- The prefix products depend only on the tree links. -/
lemma tau_congr [DecidableEq (Edge (Site n))] (U V : Config G n) (hUV : ∀ l ∈ R.T, U l = V l) :
    ∀ x, R.tau U x = R.tau V x := by
  intro x
  induction hd : R.depth x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases h : R.depth x = 0
    · rw [R.tau_root U x h, R.tau_root V x h]
    · have hT : R.up x ∈ R.T := mem_image.2 ⟨x, by simp [h], rfl⟩
      rw [R.tau_step U x h, R.tau_step V x h, hUV _ hT,
        ih _ (hd ▸ R.parent_lt x h) (R.parent x) rfl]

/-- **Gauge fixing**: the prefix products send every tree link to `1`. -/
theorem tree_fixes [DecidableEq (Edge (Site n))] (U : Config G n) :
    ∀ l ∈ R.T, Lattice.gauge (R.tau U) U l = 1 := by
  intro l hl
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
  have h : R.depth x ≠ 0 := by simpa using hx
  obtain ⟨hh, ht⟩ := R.up_end x h
  unfold Lattice.gauge
  have hs := R.tau_step U x h
  cases hb : R.head x
  · -- `x` is the tail; the parent is the head
    have hx' : (R.up x).1 = x := ht hb
    have hp : (R.up x).1 + step (R.up x).2 = R.parent x := by simp [parent, hb]
    rw [hb] at hs
    simp only [Bool.false_eq_true, if_false] at hs
    rw [hp, hx', hs]
    group
  · -- `x` is the head; the parent is the tail
    have hx' : (R.up x).1 + step (R.up x).2 = x := hh hb
    have hp : (R.up x).1 = R.parent x := by simp [parent, hb]
    rw [hb] at hs
    simp only [if_true] at hs
    rw [hx', hp, hs]
    group

end Forest

/-- Set the tree links to `1`. -/
def fixT [DecidableEq (Edge (Site n))] (T : Finset (Edge (Site n))) (U : Config G n) : Config G n :=
  fun l => if l ∈ T then 1 else U l

/-- **Common-tree disintegration** of the Haar prior, for gauge-invariant integrands. -/
theorem tree_disintegration [DecidableEq (Edge (Site n))] (R : Forest n) (H : Config G n → ℝ)
    (hH : GaugeInvariant H) (hm : Measurable H) {C : ℝ} (hb : ∀ U, |H U| ≤ C) :
    ∫ U, H U ∂(prior G n) = ∫ U, H (fixT R.T U) ∂(prior G n) := by
  classical
  set P := prior G n
  have hex := Replica.exch_preserving (ι := Edge (Site n)) G.probHaar R.T
  have hP : (Measure.pi fun _ : Edge (Site n) => G.probHaar) = P := rfl
  rw [hP] at hex
  have hem : Measurable (Replica.exch (E := G.El) R.T) := hex.measurable
  -- `∫ H dP = ∫ H ((exch T q).1) d(P⊗P)`
  have hbd : ∀ (f : Config G n × Config G n → Config G n), Measurable f →
      Integrable (fun q => H (f q)) (P.prod P) := fun f hf =>
    Integrable.of_bound (hm.comp hf).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hb _)
  have h1 : ∫ U, H U ∂P = ∫ q, H (Replica.exch R.T q).1 ∂(P.prod P) := by
    have hfst : ∫ q, H q.1 ∂(P.prod P) = ∫ U, H U ∂P := by
      rw [integral_prod _ (hbd Prod.fst measurable_fst)]
      simp
    rw [← hfst]
    calc ∫ q, H q.1 ∂(P.prod P) = ∫ q, H q.1 ∂(Measure.map (Replica.exch R.T) (P.prod P)) := by
          rw [hex.map_eq]
      _ = ∫ q, H (Replica.exch R.T q).1 ∂(P.prod P) :=
          integral_map hem.aemeasurable (hm.comp measurable_fst).aestronglyMeasurable
  -- the mixed configuration, gauge-fixed by the prefix products of `U` alone
  have hmix : ∀ U V : Config G n, H (Replica.exch R.T (U, V)).1 = H (fixT R.T (Lattice.gauge (R.tau U) V)) := by
    intro U V
    set M := (Replica.exch R.T (U, V)).1
    have hMT : ∀ l ∈ R.T, M l = U l := fun l hl => by simp [M, Replica.exch, hl]
    have hτ : R.tau M = R.tau U := funext (R.tau_congr M U hMT)
    rw [← hH (R.tau M) M, hτ]
    congr 1
    funext l
    by_cases hl : l ∈ R.T
    · rw [show fixT R.T (Lattice.gauge (R.tau U) V) l = 1 by simp [fixT, hl], ← hτ]
      exact R.tree_fixes M l hl
    · simp [fixT, hl, Lattice.gauge, M, Replica.exch]
  have hint : Integrable (fun q => H (Replica.exch R.T q).1) (P.prod P) :=
    hbd (fun q => (Replica.exch R.T q).1) (measurable_fst.comp hem)
  rw [h1, integral_prod _ hint]
  simp only [hmix]
  -- for fixed `U`, Haar translation on the links removes `tau U`
  have h2 : ∀ U : Config G n, ∫ V, H (fixT R.T (Lattice.gauge (R.tau U) V)) ∂P = ∫ V, H (fixT R.T V) ∂P := by
    intro U
    have hg : MeasurePreserving (Lattice.gauge (R.tau U)) P P := prior_gauge (R.tau U)
    have hfm : Measurable fun V : Config G n => H (fixT R.T V) := by
      refine hm.comp (measurable_pi_lambda _ fun l => ?_)
      by_cases hl : l ∈ R.T
      · simp only [fixT, hl, if_true]; exact measurable_const
      · simp only [fixT, hl, if_false]; exact measurable_pi_apply l
    rw [← hg.map_eq, integral_map hg.measurable.aemeasurable hfm.aestronglyMeasurable, hg.map_eq]
  simp only [h2]
  try simp

/-- The tree disintegration for the Wilson weight times a gauge-invariant observable. -/
theorem wilson_tree [DecidableEq (Edge (Site n))] (R : Forest n) (β : ℝ) (F : Config G n → ℝ)
    (hF : GaugeInvariant F) (hm : Measurable F) {C : ℝ} (hb : ∀ U, |F U| ≤ C) :
    ∫ U, F U * bare β U ∂(prior G n) = ∫ U, F (fixT R.T U) * bare β (fixT R.T U) ∂(prior G n) := by
  obtain ⟨CW, hCW⟩ := isCompact_univ.exists_bound_of_continuousOn
    (bare_cont β (G := G) (n := n)).continuousOn
  refine tree_disintegration R (fun U => F U * bare β U) (fun t U => by simp [hF t U])
    (hm.mul (measurable_bare β)) (C := C * CW) fun U => ?_
  rw [abs_mul]
  have h1 := hCW U (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h1
  exact mul_le_mul (hb U) h1 (abs_nonneg _) ((abs_nonneg _).trans (hb U))

end

end Foundations.Substitutions.WilsonTick.Orient
