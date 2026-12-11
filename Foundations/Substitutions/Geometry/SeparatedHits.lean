import Mathlib

/-! # Hitting times of separated sets

A `δ`-separated set of reals has at most `ℓ / δ + 1` points in any interval of length `ℓ`.
Consequently, for a `δ`-separated set `D`, the times `t ∈ [0, R]` at which some point of `D + t` lies in
`(-ε, ε]` form a set of Lebesgue measure at most `2 ε ((R + 2ε) / δ + 1)`.  This is the counting
input of the deep-point estimate: supertile boundaries at level `k` are `λ^k w_min`-separated. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory

/-- `δ`-separation. -/
def Separated (δ : ℝ) (D : Set ℝ) : Prop := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → δ ≤ |a - b|

/-- A separated set meets a bounded interval in a finite set of controlled size. -/
theorem Separated.finite_inter_Icc {δ : ℝ} (hδ : 0 < δ) {D : Set ℝ} (hD : Separated δ D)
    {a b : ℝ} (hab : a ≤ b) : (D ∩ Set.Icc a b).Finite ∧
      ((D ∩ Set.Icc a b).ncard : ℝ) ≤ (b - a) / δ + 1 := by
  classical
  set f : ℝ → ℕ := fun x => ⌊(x - a) / δ⌋₊ with hf
  have hinj : Set.InjOn f (D ∩ Set.Icc a b) := by
    intro x hx y hy hxy
    by_contra hne
    have hsep := hD x hx.1 y hy.1 hne
    have hx0 : 0 ≤ (x - a) / δ := div_nonneg (by linarith [hx.2.1]) hδ.le
    have hy0 : 0 ≤ (y - a) / δ := div_nonneg (by linarith [hy.2.1]) hδ.le
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((x - a) / δ)
    have h3 := Nat.floor_le hy0
    have h4 := Nat.lt_floor_add_one ((y - a) / δ)
    simp only [hf] at hxy
    rw [hxy] at h1 h2
    have : |(x - a) / δ - (y - a) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hdiv : (x - a) / δ - (y - a) / δ = (x - y) / δ := by ring
    rw [hdiv, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
    linarith
  have hmaps : Set.MapsTo f (D ∩ Set.Icc a b) (Finset.range (⌊(b - a) / δ⌋₊ + 1) : Set ℕ) := by
    intro x hx
    simp only [Finset.coe_range, Set.mem_Iio]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (by linarith [hx.2.2]) hδ.le
  have hfin : (D ∩ Set.Icc a b).Finite :=
    Set.Finite.of_finite_image (((Finset.range _).finite_toSet).subset
      (Set.image_subset_iff.2 hmaps)) hinj
  refine ⟨hfin, ?_⟩
  have hcard : (D ∩ Set.Icc a b).ncard ≤ ⌊(b - a) / δ⌋₊ + 1 := by
    have := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    simpa using this
  have h : 0 ≤ (b - a) / δ := div_nonneg (by linarith) hδ.le
  calc ((D ∩ Set.Icc a b).ncard : ℝ) ≤ (⌊(b - a) / δ⌋₊ + 1 : ℕ) := by exact_mod_cast hcard
    _ ≤ (b - a) / δ + 1 := by push_cast; linarith [Nat.floor_le h]

/-- **Hitting times of a separated set.** -/
theorem hitTimes_volume_le {δ ε R : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hR : 0 ≤ R) {D : Set ℝ}
    (hD : Separated δ D) :
    volume {t ∈ Set.Icc 0 R | ∃ β ∈ D, β + t ∈ Set.Ioc (-ε) ε} ≤
      ENNReal.ofReal (2 * ε * ((R + 2 * ε) / δ + 1)) := by
  classical
  obtain ⟨hfin, hcard⟩ := hD.finite_inter_Icc hδ (a := -ε - R) (b := ε) (by linarith)
  set Fs := hfin.toFinset with hFs
  have hsub : {t ∈ Set.Icc 0 R | ∃ β ∈ D, β + t ∈ Set.Ioc (-ε) ε} ⊆
      ⋃ β ∈ Fs, Set.Ioc (-ε - β) (ε - β) := by
    rintro t ⟨ht, β, hβ, hβt⟩
    refine Set.mem_biUnion (x := β) ?_ ⟨by linarith [hβt.1], by linarith [hβt.2]⟩
    rw [hFs, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨hβ, by linarith [hβt.1, ht.2], by linarith [hβt.2, ht.1]⟩
  calc volume {t ∈ Set.Icc 0 R | ∃ β ∈ D, β + t ∈ Set.Ioc (-ε) ε}
      ≤ volume (⋃ β ∈ Fs, Set.Ioc (-ε - β) (ε - β)) := measure_mono hsub
    _ ≤ ∑ β ∈ Fs, volume (Set.Ioc (-ε - β) (ε - β)) := measure_biUnion_finset_le _ _
    _ = ∑ _β ∈ Fs, ENNReal.ofReal (2 * ε) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Real.volume_Ioc]; congr 1; ring
    _ = ENNReal.ofReal (Fs.card * (2 * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * ε * ((R + 2 * ε) / δ + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : (Fs.card : ℝ) = ((D ∩ Set.Icc (-ε - R) ε).ncard : ℝ) := by
          rw [hFs, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        have hbound : (Fs.card : ℝ) ≤ (R + 2 * ε) / δ + 1 := by
          rw [hc]; convert hcard using 2; ring
        nlinarith

end Foundations.Substitutions.Geometry
