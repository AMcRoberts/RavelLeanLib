import Mathlib

/-!
# `Foundations.LatticeFinite`

Bounded sets of integer vectors are finite, and their images under an
injective real-linear map (pulled back along the canonical cast) are finite.
The boundary / contact / zero-expansion graphs of Siegel–Thuswaldner have node
sets of the form `{(i, γ, j) : … // ‖π (embed γ)‖ ≤ bound}`; finiteness of
those reduces to the lemmas here.
-/

namespace Foundations
namespace LatticeFinite

open scoped BigOperators NNReal

/-- The integer vectors of sup-norm `≤ R` form a finite set. -/
theorem finite_intVec_of_norm_le {ι : Type*} [Fintype ι] (R : ℝ) :
    {v : ι → ℤ | ‖(fun a => (v a : ℝ) : ι → ℝ)‖ ≤ R}.Finite := by
  classical
  -- each coordinate is bounded by ⌈R⌉₊
  set N : ℤ := (⌈R⌉₊ : ℤ) with hN
  apply Set.Finite.subset
    (Set.Finite.pi (fun _ : ι => Set.finite_Icc (-N : ℤ) N))
  intro v hv
  simp only [Set.mem_setOf_eq] at hv
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro a
  constructor <;>
  · have hcoord : |(v a : ℝ)| ≤ R := by
      refine le_trans ?_ hv
      have := norm_le_pi_norm (fun a => (v a : ℝ) : ι → ℝ) a
      simpa [Real.norm_eq_abs] using this
    have hRle : R ≤ (N : ℝ) := by
      rw [hN]; exact_mod_cast Nat.le_ceil R
    have hcast : |(v a : ℝ)| ≤ (N : ℝ) := le_trans hcoord hRle
    rw [← Int.cast_abs] at hcast
    have hz : |v a| ≤ N := by exact_mod_cast hcast
    rcases abs_le.1 hz with ⟨h1, h2⟩
    omega

/-- If `f : (ι → ℤ) → V` is `fun v => L (fun a => (v a : ℝ))` for a real-linear
`L` that is antilipschitz (bounded below), then the `f`-preimage of a bounded
set is finite. -/
theorem finite_preimage_of_antilipschitz {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (ι → ℝ) →ₗ[ℝ] V) {K : ℝ≥0} (hL : AntilipschitzWith K L)
    (R : ℝ) :
    {v : ι → ℤ | ‖L (fun a => (v a : ℝ))‖ ≤ R}.Finite := by
  classical
  refine Set.Finite.subset (finite_intVec_of_norm_le (K * R + K * ‖L 0‖ + 1)) ?_
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  have hdist : dist (fun a => (v a : ℝ) : ι → ℝ) 0
      ≤ (K : ℝ) * dist (L (fun a => (v a : ℝ))) (L 0) :=
    hL.le_mul_dist _ _
  have h1 : dist (L (fun a => (v a : ℝ))) (L 0) ≤ R + ‖L 0‖ := by
    rw [dist_eq_norm]
    calc ‖L (fun a => (v a : ℝ)) - L 0‖
        ≤ ‖L (fun a => (v a : ℝ))‖ + ‖L 0‖ := norm_sub_le _ _
      _ ≤ R + ‖L 0‖ := by gcongr
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := (K : ℝ≥0).coe_nonneg
  have h2 : dist (fun a => (v a : ℝ) : ι → ℝ) 0 ≤ (K : ℝ) * (R + ‖L 0‖) :=
    le_trans hdist (by gcongr)
  rw [dist_zero_right] at h2
  have : ‖(fun a => (v a : ℝ) : ι → ℝ)‖ ≤ (K : ℝ) * R + (K : ℝ) * ‖L 0‖ := by
    calc ‖(fun a => (v a : ℝ) : ι → ℝ)‖ ≤ (K : ℝ) * (R + ‖L 0‖) := h2
      _ = (K : ℝ) * R + (K : ℝ) * ‖L 0‖ := by ring
  linarith

/-- A bounded, uniformly `δ`-separated set in a proper metric space is finite.
This is how the boundary / contact / zero-expansion graph node sets of a Rauzy
fractal are shown finite: they are norm-bounded subsets of the (Delaunay,
hence uniformly discrete) self-replicating translation set. -/
theorem finite_of_bounded_of_uniformlyDiscrete {V : Type*} [PseudoMetricSpace V]
    [ProperSpace V] {s : Set V} (hb : Bornology.IsBounded s)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y) : s.Finite := by
  classical
  have htb : TotallyBounded s := (hb.isCompact_closure).totallyBounded.subset subset_closure
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, ht_fin, ht_cov⟩ := htb (δ / 2) (by linarith)
  haveI : Finite ↥t := ht_fin
  have hchoice : ∀ x : s, ∃ c, c ∈ t ∧ (x : V) ∈ Metric.ball c (δ / 2) := by
    intro x
    have := ht_cov x.2
    simpa [Set.mem_iUnion, exists_prop] using this
  choose g hg_mem hg_ball using hchoice
  have hinj : Function.Injective (fun x : s => (⟨g x, hg_mem x⟩ : t)) := by
    intro x y hxy
    have hgxy : g x = g y := congrArg Subtype.val hxy
    by_contra hne
    have hxlt : dist (x : V) (g x) < δ / 2 := hg_ball x
    have hylt : dist (y : V) (g y) < δ / 2 := hg_ball y
    have hdlt : dist (x : V) (y : V) < δ := by
      calc dist (x : V) (y : V)
          ≤ dist (x : V) (g x) + dist (g x) (y : V) := dist_triangle _ _ _
        _ = dist (x : V) (g x) + dist (y : V) (g y) := by rw [hgxy, dist_comm (g y) (y:V)]
        _ < δ / 2 + δ / 2 := add_lt_add hxlt hylt
        _ = δ := by ring
    exact absurd (hsep x x.2 y y.2 (fun h => hne (Subtype.ext h))) (not_le.2 hdlt)
  haveI : Finite s := Finite.of_injective _ hinj
  exact Set.finite_coe_iff.mp this

end LatticeFinite
end Foundations
