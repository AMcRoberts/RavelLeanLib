import Foundations.Spectral.MixedWordBound
import Foundations.Substitutions.WilsonTick.ClusterExchange
import Foundations.Substitutions.WilsonTick.Block

/-! Close replica profiles give a quadratic, rather than a linear, bound
on the orientation dependence of a Wilson plaquette pair. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Spectral.MixedWordBound
open Foundations.Spectral.ReplicaCluster (expansionWeight required_interaction_weight)
open scoped Quaternion

noncomputable section

variable {n : Side}

private abbrev Colors (n : Side) := Edge (Site n) → Bool

private def mixedColor (η θ : Colors n) (s : Bool → Bool) : Colors n :=
  fun e => if s (xor (η e) (θ e)) then !η e else η e

private def entry4 (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n)
    (j : Fin 4) : Entry ℍ[ℝ] :=
  ⟨qread (pickReplica U V η) p j, qread (pickReplica U V (fun e => !η e)) p j,
    xor (η (flink p j)) (θ (flink p j))⟩

private lemma entry_pick (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n)
    (s : Bool → Bool) (j : Fin 4) :
    pick (entry4 U V p η θ j) s = qread (pickReplica U V (mixedColor η θ s)) p j := by
  unfold pick entry4 mixedColor
  dsimp only
  split <;> simp_all [qread, pickReplica]

private lemma word_face (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n) (s : Bool → Bool) :
    word s [entry4 U V p η θ 0, entry4 U V p η θ 1, entry4 U V p η θ 2, entry4 U V p η θ 3] =
      fq (pickReplica U V (mixedColor η θ s)) p := by
  simp only [word, entry_pick, mul_one, fq, mul_assoc]

private lemma colors00 (η θ : Colors n) : mixedColor η θ (bits false false) = η := by
  funext e
  cases h : (xor (η e) (θ e)) <;> simp [mixedColor, bits, h]

private lemma colors11 (η θ : Colors n) : mixedColor η θ (bits true true) = fun e => !η e := by
  funext e
  cases h : (xor (η e) (θ e)) <;> simp [mixedColor, bits, h]

private lemma colors10 (η θ : Colors n) : mixedColor η θ (bits true false) = θ := by
  funext e
  cases h : η e <;> cases h' : θ e <;> simp [mixedColor, bits, h, h']

private lemma colors01 (η θ : Colors n) : mixedColor η θ (bits false true) = fun e => !θ e := by
  funext e
  cases h : η e <;> cases h' : θ e <;> simp [mixedColor, bits, h, h']

private lemma entry_discrepancy (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n) (j : Fin 4) :
    ‖(entry4 U V p η θ j).left - (entry4 U V p η θ j).right‖ = dq U V p j := by
  cases h : η (flink p j) <;> simp [entry4, qread, pickReplica, dq, h, norm_sub_rev]

private lemma cost_re (U : Config SUtwo n) (p : Face (Per n)) :
    SUtwo.price (faceValue U p) = 1 - (fq U p).re := by
  have h : (SUtwo.mat (faceValue U p)).trace.re = 2 * (fq U p).re := by
    rw [mat_face]
    exact SU2.φ_trace _
  unfold Gauge.price
  rw [h, repDim_two]
  ring

private def crossWord (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n) :
    List (Entry ℍ[ℝ]) :=
  [entry4 U V p η θ 0, entry4 U V p η θ 1, entry4 U V p η θ 2, entry4 U V p η θ 3]

def plaidPrice (U V : Config SUtwo n) (p : Face (Per n)) (η : Colors n) : ℝ :=
  SUtwo.price (faceValue (pickReplica U V η) p) +
    SUtwo.price (faceValue (pickReplica U V (fun e => !η e)) p)

private lemma price_diff_le_word (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n) :
    |plaidPrice U V p η - plaidPrice U V p θ| ≤ ‖mixed (crossWord U V p η θ)‖ := by
  have hword (s : Bool → Bool) :
      word s (crossWord U V p η θ) = fq (pickReplica U V (mixedColor η θ s)) p :=
    word_face U V p η θ s
  have hreal : |(mixed (crossWord U V p η θ)).re| ≤ ‖mixed (crossWord U V p η θ)‖ := by
    simpa [Quaternion.inner_def] using
      abs_real_inner_le_norm (mixed (crossWord U V p η θ)) (1 : ℍ[ℝ])
  refine (le_of_eq ?_).trans hreal
  simp only [plaidPrice, cost_re, mixed, hword, colors00, colors01, colors10, colors11,
    Quaternion.re_add, Quaternion.re_sub]
  rw [← abs_neg]
  congr 1
  ring

private lemma cross_word_units (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n) :
    ∀ e ∈ crossWord U V p η θ, ‖e.left‖ ≤ 1 ∧ ‖e.right‖ ≤ 1 := by
  intro e he
  simp only [crossWord, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [entry4, qread_norm]

/-- The mixed cost only charges a discrepancy on each side of the exchange.
Either side can agree exactly even when the other side has large differences. -/
theorem paired_plaquette_cut_budget (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n) :
    |plaidPrice U V p η - plaidPrice U V p θ| ≤
      (∑ j : Fin 4, if η (flink p j) ≠ θ (flink p j) then dq U V p j else 0) *
      (∑ j : Fin 4, if η (flink p j) = θ (flink p j) then dq U V p j else 0) := by
  have hc := (price_diff_le_word U V p η θ).trans (mixed_bound _ (cross_word_units U V p η θ))
  have ht (j : Fin 4) : ((entry4 U V p η θ j).side = true) ↔ η (flink p j) ≠ θ (flink p j) := by
    unfold entry4
    cases h : η (flink p j) <;> cases h' : θ (flink p j) <;> simp
  have hf (j : Fin 4) : ((entry4 U V p η θ j).side = false) ↔ η (flink p j) = θ (flink p j) := by
    unfold entry4
    cases h : η (flink p j) <;> cases h' : θ (flink p j) <;> simp
  simpa only [crossWord, budget, ht, hf, entry_discrepancy, add_zero, add_assoc, Fin.sum_univ_four] using hc

/-- Exact paired plaquette estimate. Every term linear in the discrepancy
cancels, for every choice of crossed colors. -/
theorem paired_plaquette_quadratic (U V : Config SUtwo n) (p : Face (Per n))
    (η θ : Colors n) {r : ℝ} (close : ∀ j : Fin 4, dq U V p j ≤ r) :
    |(SUtwo.price (faceValue (pickReplica U V η) p) +
        SUtwo.price (faceValue (pickReplica U V (fun e => !η e)) p)) -
      (SUtwo.price (faceValue (pickReplica U V θ) p) +
        SUtwo.price (faceValue (pickReplica U V (fun e => !θ e)) p))| ≤ 4 * r ^ 2 := by
  let es := crossWord U V p η θ
  have hnorm : ∀ e ∈ es, ‖e.left‖ ≤ 1 ∧ ‖e.right‖ ≤ 1 := cross_word_units U V p η θ
  have hsum : budget false es + budget true es ≤ 4 * r := by
    rw [budget_total]
    simp only [es, crossWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, entry_discrepancy]
    linarith only [close 0, close 1, close 2, close 3]
  have hp : budget true es * budget false es ≤ 4 * r ^ 2 := by
    have h := budget_nonneg false es
    have hk := budget_nonneg true es
    have hs : (budget false es + budget true es) ^ 2 ≤ (4 * r) ^ 2 := by
      gcongr
    nlinarith only [hs, sq_nonneg (budget false es - budget true es)]
  have hm : ‖mixed es‖ ≤ 4 * r ^ 2 := (mixed_bound es hnorm).trans hp
  exact (price_diff_le_word U V p η θ).trans hm

/-- For close histories the common plaquette factor is at least
`exp (-4 β r²)` of the weight, for every crossing pattern. -/
theorem paired_plaquette_close_match {β r : ℝ} (hβ : 0 ≤ β)
    (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n)
    (close : ∀ j : Fin 4, dq U V p j ≤ r) :
    Real.exp (-4 * β * r ^ 2) * pairedPlaquetteWeight β U V p η ≤
      pairedPlaquetteWeight β U V p θ := by
  have h := (abs_le.mp (paired_plaquette_quadratic U V p η θ close)).1
  unfold pairedPlaquetteWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left h hβ]

/-- The common part can be chosen as the minimum over all local colorings.
The remaining activation probability is quadratic in the link discrepancy. -/
theorem close_activation_bound {β r : ℝ} (hβ : 0 ≤ β)
    (U V : Config SUtwo n) (p : Face (Per n)) (η θ : Colors n)
    (close : ∀ j : Fin 4, dq U V p j ≤ r) :
    (pairedPlaquetteWeight β U V p η - pairedPlaquetteWeight β U V p θ) /
        pairedPlaquetteWeight β U V p η ≤ 4 * β * r ^ 2 := by
  have hw : 0 < pairedPlaquetteWeight β U V p η := Real.exp_pos _
  have hm := paired_plaquette_close_match hβ U V p η θ close
  have hm' := (le_div_iff₀ hw).mpr hm
  rw [sub_div, div_self hw.ne']
  linarith only [hm', Real.add_one_le_exp (-4 * β * r ^ 2)]

/-- A prescribed connecting chain pays its actual local quadratic costs
once per plaquette. All interactions off the prescribed set sum out. -/
theorem required_wilson_contacts {β : ℝ} (hβ : 0 ≤ β)
    (U V : Config SUtwo n) (η : Colors n) (S : Finset (Face (Per n)))
    (r : Face (Per n) → ℝ) (close : ∀ p ∈ S, ∀ j : Fin 4, dq U V p j ≤ r p) :
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter (fun A => S ⊆ A),
      expansionWeight (pairedPlaquetteWeight β U V) (pairedPlaquetteCommon β U V)
        Finset.univ A η) ≤
      (∏ p, pairedPlaquetteWeight β U V p η) * ∏ p ∈ S, (4 * β * (r p) ^ 2) := by
  classical
  let w := pairedPlaquetteWeight β U V
  let b := pairedPlaquetteCommon β U V
  have small (p : Face (Per n)) (hp : p ∈ S) :
      w p η - b p ≤ w p η * (4 * β * (r p) ^ 2) := by
    have hb : Real.exp (-4 * β * (r p) ^ 2) * w p η ≤ b p := by
      unfold b pairedPlaquetteCommon
      exact Finset.le_inf' _ _ fun θ _ => paired_plaquette_close_match hβ U V p η θ (close p hp)
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-4 * β * (r p) ^ 2))
      (show 0 ≤ w p η from (Real.exp_pos _).le)
    nlinarith only [e, hb]
  rw [required_interaction_weight w b Finset.univ S (Finset.subset_univ S)]
  calc
    _ ≤ (∏ p ∈ S, w p η * (4 * β * (r p) ^ 2)) * ∏ p ∈ Finset.univ \ S, w p η :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun p _ => sub_nonneg.mpr (paired_common_le β U V p η)) small)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ S) (f := fun p => w p η)]
      ring

/-- If a plaquette has just one differing boundary link, its paired
weight is independent of all color choices. -/
theorem one_exposed_link_paired_weight (β : ℝ) (U V : Config SUtwo n) (p : Face (Per n))
    (e : Edge (Site n)) (agree : ∀ d ∈ plaquetteSupport p, d ≠ e → U d = V d)
    (η : Colors n) :
    pairedPlaquetteWeight β U V p η =
      Real.exp (-β * (SUtwo.price (faceValue U p) + SUtwo.price (faceValue V p))) := by
  have left (s : Colors n) (hs : s e = false) :
      faceValue (pickReplica U V s) p = faceValue U p := by
    apply faceValue_of_agree
    intro d hd
    by_cases he : d = e
    · subst d; simp [pickReplica, hs]
    · simp [pickReplica, ← agree d hd he]
  have right (s : Colors n) (hs : s e = true) :
      faceValue (pickReplica U V s) p = faceValue V p := by
    apply faceValue_of_agree
    intro d hd
    by_cases he : d = e
    · subst d; simp [pickReplica, hs]
    · simp [pickReplica, agree d hd he]
  unfold pairedPlaquetteWeight
  cases hη : η e
  · rw [left η hη, right _ (by simp [hη])]
  · rw [right η hη, left _ (by simp [hη]), add_comm]

/-- A single mismatched link cannot insert a plaquette into the active
component. Its active weight vanishes in every coloring. -/
theorem isolated_mismatch_inactive (β : ℝ) (U V : Config SUtwo n) (p : Face (Per n))
    (e : Edge (Site n)) (agree : ∀ d ∈ plaquetteSupport p, d ≠ e → U d = V d)
    (η : Colors n) :
    pairedPlaquetteWeight β U V p η - pairedPlaquetteCommon β U V p = 0 := by
  apply sub_eq_zero.mpr
  apply le_antisymm _ (paired_common_le β U V p η)
  unfold pairedPlaquetteCommon
  refine Finset.le_inf' _ _ fun θ _ => ?_
  rw [one_exposed_link_paired_weight β U V p e agree η,
    one_exposed_link_paired_weight β U V p e agree θ]

end

end Foundations.Substitutions.WilsonTick.Orient
