import Mathlib

/-!
# Integrating out private coordinates

A product of factors `F p`, each depending on its own private coordinate `π p` and on no other
private coordinate, integrates under a product probability measure to `z ^ |P|`, when integrating
each factor over its private coordinate always gives `z`. This is the step that turns the Wilson
partition function, restricted to temporal plaquettes with private top links, into a power of the
single-group integral.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {G : Type*} [MeasurableSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

theorem lmarginal_const_mul' (s : Finset δ) (c : ℝ≥0∞) (f : (δ → G) → ℝ≥0∞) (hf : Measurable f)
    (x : δ → G) :
    (∫⋯∫⁻_s, (fun y => c * f y) ∂(fun _ => μ)) x = c * (∫⋯∫⁻_s, f ∂(fun _ => μ)) x := by
  simp only [lmarginal]
  exact lintegral_const_mul c (hf.comp (measurable_updateFinset))

theorem lmarginal_const' (s : Finset δ) (c : ℝ≥0∞) (x : δ → G) :
    (∫⋯∫⁻_s, (fun _ => c) ∂(fun _ => μ)) x = c := by
  simp only [lmarginal, lintegral_const, measure_univ, mul_one]

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Integrate the maximal rank first. Its private coordinate may occur
in factors that have already been integrated out. -/
theorem lintegral_ordered_private_product (π : P → δ) (hπ : Function.Injective π)
    (rank : P → ℕ)
    (F : P → (δ → G) → ℝ≥0∞) (hF : ∀ p, Measurable (F p))
    (hloc : ∀ p q, q ≠ p → rank p ≤ rank q →
      ∀ (U : δ → G) (v : G), F p (Function.update U (π q) v) = F p U)
    (z : ℝ≥0∞) (hz : ∀ p (U : δ → G), ∫⁻ v, F p (Function.update U (π p) v) ∂μ = z) :
    ∫⁻ U, ∏ p, F p U ∂(Measure.pi fun _ : δ => μ) = z ^ Fintype.card P := by
  have hG : ∀ s : Finset P, Measurable fun U : δ → G => ∏ p ∈ s, F p U :=
    fun s => Finset.measurable_prod _ fun p _ => hF p
  have claim : ∀ s : Finset P, ∀ U : δ → G,
      (∫⋯∫⁻_(s.image π), (fun U => ∏ p ∈ s, F p U) ∂(fun _ => μ)) U = z ^ s.card := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro S ih U
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S rank hS
    let s := S.erase p
    have hs : s ⊂ S := Finset.erase_ssubset hp
    have hps : p ∉ s := Finset.notMem_erase p S
    have eS : insert p s = S := Finset.insert_erase hp
    rw [← eS]
    have hpi : π p ∉ s.image π := fun h => by
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp h
      exact hps (hπ hqp ▸ hq)
    rw [Finset.image_insert, lmarginal_insert' _ (hG _) hpi]
    have inner : ∀ x : δ → G, ∫⁻ y, (∏ q ∈ insert p s, F q (Function.update x (π p) y)) ∂μ =
        z * ∏ q ∈ s, F q x := by
      intro x
      have hfac : ∀ y, ∏ q ∈ insert p s, F q (Function.update x (π p) y) =
          F p (Function.update x (π p) y) * ∏ q ∈ s, F q x := fun y => by
        rw [Finset.prod_insert hps]
        congr 1
        exact Finset.prod_congr rfl fun q hq => hloc q p (fun h => hps (h ▸ hq))
          (hmax q (Finset.mem_of_mem_erase hq)) x y
      simp_rw [hfac]
      have hm := lintegral_mul_const (μ := μ) (∏ q ∈ s, F q x)
        ((hF p).comp (measurable_update x (a := π p)))
      simp only [Function.comp_apply] at hm
      rw [hm, hz p x]
    simp_rw [inner]
    rw [lmarginal_const_mul' μ _ z _ (hG s), ih s hs, Finset.card_insert_of_notMem hps, pow_succ]
    ring
  have huniv : (Finset.univ : Finset δ) = Finset.univ.image π ∪ (Finset.univ \ Finset.univ.image π) := by
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hne : Nonempty G := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
    exact zero_ne_one this
  rw [lintegral_eq_lmarginal_univ (fun _ => Classical.arbitrary G), huniv,
    lmarginal_union' _ _ (hG Finset.univ) Finset.disjoint_sdiff]
  have hconst : (∫⋯∫⁻_(Finset.univ.image π), (fun U => ∏ p ∈ Finset.univ, F p U) ∂(fun _ => μ)) =
      fun _ => z ^ Fintype.card P := by
    funext U; rw [claim, Finset.card_univ]
  rw [hconst,
    lmarginal_const']

/-- Integrate a product whose private coordinates are disjoint from every
other retained factor. -/
theorem lintegral_private_product (π : P → δ) (hπ : Function.Injective π)
    (F : P → (δ → G) → ℝ≥0∞) (hF : ∀ p, Measurable (F p))
    (hloc : ∀ p q, q ≠ p → ∀ (U : δ → G) (v : G), F p (Function.update U (π q) v) = F p U)
    (z : ℝ≥0∞) (hz : ∀ p (U : δ → G), ∫⁻ v, F p (Function.update U (π p) v) ∂μ = z) :
    ∫⁻ U, ∏ p, F p U ∂(Measure.pi fun _ : δ => μ) = z ^ Fintype.card P :=
  lintegral_ordered_private_product μ π hπ (fun _ => 0) F hF
    (fun p q hqp _ => hloc p q hqp) z hz

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.lintegral_private_product
#print axioms Foundations.Substitutions.WilsonTick.lintegral_ordered_private_product
