import Mathlib

/-!
# `Foundations.SelfAffine`

Paper-free measure facts about self-affine / graph-directed sets.

The workhorse is `volume_eq_zero_of_selfCover_contractionDeficit`: a compact
subset of `ι → ℝ` that is covered by the images of finitely many Lipschitz
maps of itself, whose Lipschitz constants raised to the ambient dimension sum
to `< 1`, is Lebesgue-null.  Every "the overlap / boundary of a Rauzy fractal
has measure zero" statement in the Siegel–Thuswaldner development reduces to
this once the overlap is exhibited as such a self-cover.
-/

namespace Foundations
namespace SelfAffine

open MeasureTheory
open scoped NNReal ENNReal

/-- **Contraction-deficit ⇒ Lebesgue-null.**  If a compact set `K ⊆ ι → ℝ`
satisfies `K ⊆ ⋃ e, φ e '' K` with each `φ e` `r e`-Lipschitz and
`∑ e, (r e) ^ (dim) < 1` (`dim = Fintype.card ι`, in `ℝ≥0∞`), then
`volume K = 0`. -/
theorem volume_eq_zero_of_selfCover_contractionDeficit
    {ι : Type*} [Fintype ι] {E : Type*} [Fintype E]
    (K : Set (ι → ℝ)) (hK : IsCompact K)
    (φ : E → (ι → ℝ) → (ι → ℝ)) (r : E → ℝ≥0)
    (hlip : ∀ e, LipschitzWith (r e) (φ e))
    (hcov : K ⊆ ⋃ e, φ e '' K)
    (hdef : (∑ e, (r e : ℝ≥0∞) ^ (Fintype.card ι)) < 1) :
    volume K = 0 := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : (0 : ℝ) ≤ d := by positivity
  -- each image scales volume by ≤ (r e)^dim
  have himg : ∀ e, volume (φ e '' K) ≤ (r e : ℝ≥0∞) ^ (Fintype.card ι) * volume K := by
    intro e
    have hle := (hlip e).hausdorffMeasure_image_le hd0 K
    -- rewrite μH[d] as volume on ι → ℝ
    rw [hd, hausdorffMeasure_pi_real] at hle
    calc volume (φ e '' K)
        ≤ (r e : ℝ≥0∞) ^ d * volume K := hle
      _ = (r e : ℝ≥0∞) ^ (Fintype.card ι) * volume K := by
          rw [hd, ENNReal.rpow_natCast]
  -- K's volume is bounded by the deficit factor times itself
  have hchain : volume K ≤ (∑ e, (r e : ℝ≥0∞) ^ (Fintype.card ι)) * volume K := by
    calc volume K
        ≤ volume (⋃ e, φ e '' K) := measure_mono hcov
      _ ≤ ∑ e, volume (φ e '' K) := by
          have h := measure_iUnion_le (μ := (volume : Measure (ι → ℝ)))
            (fun e => φ e '' K)
          rwa [tsum_fintype] at h
      _ ≤ ∑ e, (r e : ℝ≥0∞) ^ (Fintype.card ι) * volume K :=
          Finset.sum_le_sum (fun e _ => himg e)
      _ = (∑ e, (r e : ℝ≥0∞) ^ (Fintype.card ι)) * volume K := by
          rw [Finset.sum_mul]
  -- K compact ⇒ finite volume; deficit < 1 ⇒ volume must be 0
  have hfin : volume K ≠ ⊤ := hK.measure_ne_top
  by_contra hne
  have hlt : (∑ e, (r e : ℝ≥0∞) ^ (Fintype.card ι)) * volume K < 1 * volume K :=
    ENNReal.mul_lt_mul_left hne hfin hdef
  rw [one_mul] at hlt
  exact (not_lt.2 hchain) hlt

/-- Convenience form: the deficit hypothesis phrased over `ℝ≥0`. -/
theorem volume_eq_zero_of_selfCover_contractionDeficit_nnreal
    {ι : Type*} [Fintype ι] {E : Type*} [Fintype E]
    (K : Set (ι → ℝ)) (hK : IsCompact K)
    (φ : E → (ι → ℝ) → (ι → ℝ)) (r : E → ℝ≥0)
    (hlip : ∀ e, LipschitzWith (r e) (φ e))
    (hcov : K ⊆ ⋃ e, φ e '' K)
    (hdef : (∑ e, (r e) ^ (Fintype.card ι) : ℝ≥0) < 1) :
    volume K = 0 := by
  refine volume_eq_zero_of_selfCover_contractionDeficit K hK φ r hlip hcov ?_
  have : (∑ e, (r e : ℝ≥0∞) ^ (Fintype.card ι))
      = ((∑ e, (r e) ^ (Fintype.card ι) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofNNReal_finsetSum]
    simp [ENNReal.coe_pow]
  rw [this, ENNReal.coe_lt_one_iff]
  exact hdef

/-- **Graph-directed contraction-deficit ⇒ Lebesgue-null.**  A finite family of
compact sets `K i ⊆ n → ℝ`, each covered by the images of its outgoing edges'
Lipschitz maps applied to the target sets, with every row's Lipschitz-power sum
`≤ c < 1`, is Lebesgue-null in every coordinate. -/
theorem volume_eq_zero_of_graphSelfCover_rowDeficit
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : Type*} [Fintype n]
    (K : ι → Set (n → ℝ)) (hK : ∀ i, IsCompact (K i))
    {E : ι → Type*} [∀ i, Fintype (E i)]
    (tgt : ∀ i, E i → ι)
    (φ : ∀ i, E i → (n → ℝ) → (n → ℝ)) (r : ∀ i, E i → ℝ≥0)
    (hlip : ∀ i e, LipschitzWith (r i e) (φ i e))
    (hcov : ∀ i, K i ⊆ ⋃ e : E i, φ i e '' K (tgt i e))
    (c : ℝ≥0∞) (hc : c < 1)
    (hrow : ∀ i, (∑ e : E i, (r i e : ℝ≥0∞) ^ (Fintype.card n)) ≤ c) :
    ∀ i, volume (K i) = 0 := by
  classical
  set M : ℝ≥0∞ := Finset.univ.sup (fun j => volume (K j)) with hM
  have hMtop : M ≠ ⊤ := by
    rw [hM, Ne, Finset.sup_eq_top_iff]
    push_neg
    exact fun j _ => (hK j).measure_lt_top.ne
  have hle_M : ∀ j, volume (K j) ≤ M := by
    intro j; rw [hM]
    exact Finset.le_sup (f := fun j => volume (K j)) (Finset.mem_univ j)
  -- each row bound
  have hrow_vol : ∀ i, volume (K i) ≤ c * M := by
    intro i
    have himg : ∀ e : E i,
        volume (φ i e '' K (tgt i e)) ≤ (r i e : ℝ≥0∞) ^ (Fintype.card n) * M := by
      intro e
      have hle := (hlip i e).hausdorffMeasure_image_le
        (show (0:ℝ) ≤ (Fintype.card n : ℝ) by positivity) (K (tgt i e))
      rw [hausdorffMeasure_pi_real] at hle
      calc volume (φ i e '' K (tgt i e))
          ≤ (r i e : ℝ≥0∞) ^ (Fintype.card n : ℝ) * volume (K (tgt i e)) := hle
        _ = (r i e : ℝ≥0∞) ^ (Fintype.card n) * volume (K (tgt i e)) := by
            rw [ENNReal.rpow_natCast]
        _ ≤ (r i e : ℝ≥0∞) ^ (Fintype.card n) * M := by
            gcongr
            exact hle_M _
    calc volume (K i)
        ≤ volume (⋃ e : E i, φ i e '' K (tgt i e)) := measure_mono (hcov i)
      _ ≤ ∑ e : E i, volume (φ i e '' K (tgt i e)) := by
          have h := measure_iUnion_le (μ := (volume : Measure (n → ℝ)))
            (fun e : E i => φ i e '' K (tgt i e))
          rwa [tsum_fintype] at h
      _ ≤ ∑ e : E i, (r i e : ℝ≥0∞) ^ (Fintype.card n) * M :=
          Finset.sum_le_sum (fun e _ => himg e)
      _ = (∑ e : E i, (r i e : ℝ≥0∞) ^ (Fintype.card n)) * M := by rw [Finset.sum_mul]
      _ ≤ c * M := by gcongr; exact hrow i
  -- M ≤ c * M forces M = 0
  have hMle : M ≤ c * M := by
    rw [hM]
    exact Finset.sup_le (fun j _ => hrow_vol j)
  have hM0 : M = 0 := by
    by_contra hMne
    have hlt : M * c < M * 1 := ENNReal.mul_lt_mul_right hMne hMtop hc
    rw [mul_one, mul_comm] at hlt
    exact (not_lt.2 hMle) hlt
  intro i
  have : volume (K i) ≤ 0 := le_trans (hle_M i) hM0.le
  simpa using this

/-- **Graph-directed nullity via a contracting power.**  Same setup as
`volume_eq_zero_of_graphSelfCover_rowDeficit`, but the deficit hypothesis is
relaxed: it suffices that *some power* `M ^ N` of the measure-incidence matrix
`M i j = ∑_{e : i → j} (r i e) ^ dim` has all row sums `≤ c < 1`.  This is
equivalent to the spectral radius of `M` being `< 1`, and is the form the
Rauzy-fractal boundary / contact graphs actually satisfy. -/
theorem volume_eq_zero_of_graphSelfCover_specPower
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : Type*} [Fintype n]
    (K : ι → Set (n → ℝ)) (hK : ∀ i, IsCompact (K i))
    {E : ι → Type*} [∀ i, Fintype (E i)] [DecidableEq ι]
    (tgt : ∀ i, E i → ι)
    (φ : ∀ i, E i → (n → ℝ) → (n → ℝ)) (r : ∀ i, E i → ℝ≥0)
    (hlip : ∀ i e, LipschitzWith (r i e) (φ i e))
    (hcov : ∀ i, K i ⊆ ⋃ e : E i, φ i e '' K (tgt i e))
    (N : ℕ) (c : ℝ≥0∞) (hc : c < 1)
    (hMrow : ∀ i, (∑ j, ((Matrix.of fun a b : ι =>
        ∑ e ∈ Finset.univ.filter (fun e : E a => tgt a e = b),
          ((r a e : ℝ≥0∞)) ^ (Fintype.card n)) ^ N) i j) ≤ c) :
    ∀ i, volume (K i) = 0 := by
  classical
  set M : Matrix ι ι ℝ≥0∞ := Matrix.of fun a b : ι =>
      ∑ e ∈ Finset.univ.filter (fun e : E a => tgt a e = b),
        ((r a e : ℝ≥0∞)) ^ (Fintype.card n) with hMdef
  set v : ι → ℝ≥0∞ := fun i => volume (K i) with hvdef
  -- v ≤ M *ᵥ v
  have hstep : v ≤ M.mulVec v := by
    intro i
    have himg : ∀ e : E i,
        volume (φ i e '' K (tgt i e)) ≤ (r i e : ℝ≥0∞) ^ (Fintype.card n) * v (tgt i e) := by
      intro e
      have hle := (hlip i e).hausdorffMeasure_image_le
        (show (0:ℝ) ≤ (Fintype.card n : ℝ) by positivity) (K (tgt i e))
      rw [hausdorffMeasure_pi_real] at hle
      calc volume (φ i e '' K (tgt i e))
          ≤ (r i e : ℝ≥0∞) ^ (Fintype.card n : ℝ) * volume (K (tgt i e)) := hle
        _ = (r i e : ℝ≥0∞) ^ (Fintype.card n) * v (tgt i e) := by
            rw [ENNReal.rpow_natCast]
    calc v i
        ≤ ∑ e : E i, volume (φ i e '' K (tgt i e)) := by
          have h := measure_iUnion_le (μ := (volume : Measure (n → ℝ)))
            (fun e : E i => φ i e '' K (tgt i e))
          exact le_trans (measure_mono (hcov i)) (by rwa [tsum_fintype] at h)
      _ ≤ ∑ e : E i, (r i e : ℝ≥0∞) ^ (Fintype.card n) * v (tgt i e) :=
          Finset.sum_le_sum (fun e _ => himg e)
      _ = ∑ j, M i j * v j := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun e => tgt i e)
            (fun e _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hMdef, Matrix.of_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [Finset.mem_filter] at he
          rw [he.2]
      _ = M.mulVec v i := by simp [Matrix.mulVec, dotProduct]
  -- iterate: v ≤ M^k *ᵥ v
  have hMmono : ∀ (w z : ι → ℝ≥0∞), w ≤ z → M.mulVec w ≤ M.mulVec z := by
    intro w z hwz i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul' le_rfl (hwz j))
  have hiter : ∀ k, v ≤ (M ^ k).mulVec v := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
        have h1 : M.mulVec v ≤ M.mulVec ((M ^ k).mulVec v) := hMmono _ _ ih
        have hcomp : M.mulVec ((M ^ k).mulVec v) = (M ^ (k + 1)).mulVec v := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        rw [hcomp] at h1
        exact le_trans hstep h1
  -- bound at power N
  set MV : ℝ≥0∞ := Finset.univ.sup v with hMV
  have hMVtop : MV ≠ ⊤ := by
    rw [hMV, Ne, Finset.sup_eq_top_iff]; push_neg
    exact fun j _ => (hK j).measure_lt_top.ne
  have hvle : ∀ i, v i ≤ c * MV := by
    intro i
    calc v i ≤ (M ^ N).mulVec v i := hiter N i
      _ = ∑ j, (M ^ N) i j * v j := by rw [Matrix.mulVec]; rfl
      _ ≤ ∑ j, (M ^ N) i j * MV :=
          Finset.sum_le_sum (fun j _ => mul_le_mul' le_rfl
            (by rw [hMV]; exact Finset.le_sup (Finset.mem_univ j)))
      _ = (∑ j, (M ^ N) i j) * MV := by rw [Finset.sum_mul]
      _ ≤ c * MV := by
          gcongr
          have := hMrow i
          rwa [hMdef] at this
  have hMVle : MV ≤ c * MV := by
    rw [hMV]; exact Finset.sup_le (fun j _ => hvle j)
  have hMV0 : MV = 0 := by
    by_contra hne
    have hlt : MV * c < MV * 1 := ENNReal.mul_lt_mul_right hne hMVtop hc
    rw [mul_one, mul_comm] at hlt
    exact (not_lt.2 hMVle) hlt
  intro i
  have : v i ≤ 0 := le_trans (by rw [hMV]; exact Finset.le_sup (Finset.mem_univ i)) hMV0.le
  simpa [hvdef] using this

end SelfAffine
end Foundations
