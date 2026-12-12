import Mathlib

/-!
# `Foundations.Ergodic`

Small general ergodic-theory facts the `Sources/*` transcriptions cite and that
Mathlib does not package directly.

`poincare_recurrence_frequently` is the ergodic strengthening of the Poincaré
recurrence theorem: for an ergodic finite-measure-preserving system and a set
of positive measure, *almost every* point (not merely a.e. point of the set)
returns to the set infinitely often.  It is proved here from Mathlib's
conservative-system recurrence lemmas plus the zero–one law for pre-ergodic
maps.

The heavier classical equivalences (weak mixing ⇔ product ergodicity, cylinder
correlation ⇒ strong mixing) are transcribed inside the Walters source itself,
not here.
-/

namespace Foundations
namespace Ergodic

open MeasureTheory Filter Topology

/-- `∃ᶠ` along `atTop` on `ℕ` is insensitive to an index shift by one. -/
private theorem frequently_atTop_succ_iff (P : ℕ → Prop) :
    (∃ᶠ n in atTop, P (n + 1)) ↔ (∃ᶠ n in atTop, P n) := by
  rw [Filter.frequently_atTop, Filter.frequently_atTop]
  constructor
  · intro h a
    obtain ⟨b, hb, hPb⟩ := h a
    exact ⟨b + 1, by omega, hPb⟩
  · intro h a
    obtain ⟨b, hb, hPb⟩ := h (a + 1)
    refine ⟨b - 1, by omega, ?_⟩
    have hbb : b - 1 + 1 = b := by omega
    rwa [hbb]

/-- **Ergodic Poincaré recurrence, `∃ᶠ` form.**  If `Prod.map T T` is ergodic
for `μ.prod μ` (a probability measure) and `C ×ˢ C` has positive measure, then
for `μ.prod μ`-almost every point `p` the product orbit of `p` meets `C ×ˢ C`
infinitely often. -/
theorem poincare_recurrence_frequently
    {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (hprob : IsProbabilityMeasure μ)
    (_hmp : MeasurePreserving T μ μ)
    (herg : Ergodic (Prod.map T T) (μ.prod μ))
    (C : Set X) (hC : MeasurableSet C)
    (hprod : 0 < (μ.prod μ).real (C ×ˢ C)) :
    ∀ᵐ p ∂(μ.prod μ), ∃ᶠ n in atTop,
      (Prod.map T T)^[n] p ∈ C ×ˢ C := by
  classical
  haveI := hprob
  set g : X × X → X × X := Prod.map T T with hg
  set ν : Measure (X × X) := μ.prod μ with hν
  set s : Set (X × X) := C ×ˢ C with hs
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hmp_g : MeasurePreserving g ν ν := herg.toMeasurePreserving
  have hcons : Conservative g ν := hmp_g.conservative
  have hsm : MeasurableSet s := hC.prod hC
  -- `C ×ˢ C` has nonzero measure.
  have hs_ne : ν s ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hprod
    exact lt_irrefl _ hprod
  -- The recurrent set.
  set B : Set (X × X) := {x | ∃ᶠ n in atTop, g^[n] x ∈ s} with hB
  -- `B` is exactly `g`-invariant.
  have hBinv : g ⁻¹' B = B := by
    ext x
    simp only [hB, Set.mem_preimage, Set.mem_setOf_eq]
    have hrw : ∀ n, g^[n] (g x) = g^[n + 1] x := fun n =>
      (Function.iterate_succ_apply g n x).symm
    calc (∃ᶠ n in atTop, g^[n] (g x) ∈ s)
        ↔ (∃ᶠ n in atTop, g^[n + 1] x ∈ s) := by
          simp only [hrw]
      _ ↔ (∃ᶠ n in atTop, g^[n] x ∈ s) :=
          frequently_atTop_succ_iff (fun n => g^[n] x ∈ s)
  -- `B` is measurable.
  have hBmeas : MeasurableSet B := by
    have hiter : ∀ n, MeasurableSet {x : X × X | g^[n] x ∈ s} := fun n =>
      hsm.preimage (hmp_g.measurable.iterate n)
    have hset : B = ⋂ a : ℕ, ⋃ b : ℕ, ⋃ (_ : a ≤ b), {x : X × X | g^[b] x ∈ s} := by
      ext x
      simp only [hB, Set.mem_setOf_eq, Filter.frequently_atTop, Set.mem_iInter,
        Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    rw [hset]
    exact MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hiter b
  -- Poincaré recurrence: a.e. point of `s` lies in `B`, so `ν B ≠ 0`.
  have hae_eq : (s ∩ B : Set (X × X)) =ᵐ[ν] s :=
    hcons.inter_frequently_image_mem_ae_eq hsm.nullMeasurableSet
  have hSB_ne : ν (s ∩ B) ≠ 0 := by rw [measure_congr hae_eq]; exact hs_ne
  have hB_ne : ν B ≠ 0 := fun h =>
    hSB_ne (measure_mono_null Set.inter_subset_right h)
  -- Zero–one law: `ν Bᶜ = 0`.
  have hBinv_ae : g ⁻¹' B =ᵐ[ν] B := by
    rw [hBinv]
  have hzero : ν B = 0 ∨ ν Bᶜ = 0 :=
    herg.toPreErgodic.measure_self_or_compl_eq_zero hBmeas hBinv_ae
  have hBc : ν Bᶜ = 0 := hzero.resolve_left hB_ne
  rw [ae_iff]
  exact hBc

end Ergodic
end Foundations
