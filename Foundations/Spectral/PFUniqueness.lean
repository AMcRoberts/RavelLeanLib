import Mathlib

/-!
# Perron uniqueness from the finite irreducibility witness

This is the positive-eigenvector half of Perron--Frobenius needed by
Foundations.  It is proved directly by the minimum/maximum ratio argument and
zero propagation along positive matrix powers; no spectral theorem or
automorphic input is used.
-/

namespace Foundations
namespace Spectral

def PerronUnique {W : Type*} [Fintype W] (M : Matrix W W ℝ) : Prop :=
  ∀ v w : W → ℝ, ∀ μ ν : ℝ,
    (∀ u, 0 < v u) → (∀ u, 0 < w u) →
    (∀ u, ∑ x, M u x * v x = μ * v u) →
    (∀ u, ∑ x, M u x * w x = ν * w u) →
    μ = ν ∧ ∃ c : ℝ, 0 < c ∧ ∀ u, w u = c * v u

theorem perron_unique_of_irreducible
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (A : Matrix W W ℝ)
    (hNonneg : ∀ i j, 0 ≤ A i j)
    (hConn : ∀ i j, ∃ k, 0 < (A ^ k) i j) :
    PerronUnique A := by
  intro v w μ ν hv hw heigv heigw
  classical
  have hne : (Finset.univ : Finset W).Nonempty := Finset.univ_nonempty
  obtain ⟨i0, -, hi0min⟩ :=
    Finset.exists_min_image Finset.univ (fun i => w i / v i) hne
  obtain ⟨i1, -, hi1max⟩ :=
    Finset.exists_max_image Finset.univ (fun i => w i / v i) hne
  set t : ℝ := w i0 / v i0 with ht_def
  set s : ℝ := w i1 / v i1 with hs_def
  have htpos : 0 < t := div_pos (hw i0) (hv i0)
  have hspos : 0 < s := div_pos (hw i1) (hv i1)
  have ht_eq : v i0 * t = w i0 := by
    rw [ht_def]
    field_simp [ne_of_gt (hv i0)]
  have hs_eq : v i1 * s = w i1 := by
    rw [hs_def]
    field_simp [ne_of_gt (hv i1)]
  have hcross_t : ∀ i, w i0 * v i ≤ w i * v i0 := by
    intro i
    exact (div_le_div_iff₀ (hv i0) (hv i)).mp
      (hi0min i (Finset.mem_univ i))
  have hcross_s : ∀ i, w i * v i1 ≤ w i1 * v i := by
    intro i
    exact (div_le_div_iff₀ (hv i) (hv i1)).mp
      (hi1max i (Finset.mem_univ i))
  have hzge : ∀ i, t * v i ≤ w i := by
    intro i
    have h : t * v i * v i0 ≤ w i * v i0 := by
      calc
        t * v i * v i0 = v i0 * t * v i := by ring
        _ = w i0 * v i := by rw [ht_eq]
        _ ≤ w i * v i0 := hcross_t i
    exact le_of_mul_le_mul_right h (hv i0)
  have hzle : ∀ i, w i ≤ s * v i := by
    intro i
    have h : w i * v i1 ≤ s * v i * v i1 := by
      calc
        w i * v i1 ≤ w i1 * v i := hcross_s i
        _ = v i1 * s * v i := by rw [← hs_eq]
        _ = s * v i * v i1 := by ring
    exact le_of_mul_le_mul_right h (hv i1)
  have hsum_t : ∀ i, ∑ x, A i x * (t * v x) ≤ ∑ x, A i x * w x := by
    intro i
    exact Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (hzge x) (hNonneg i x))
  have hsum_s : ∀ i, ∑ x, A i x * w x ≤ ∑ x, A i x * (s * v x) := by
    intro i
    exact Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (hzle x) (hNonneg i x))
  have hmu_le_nu : μ ≤ ν := by
    have h := hsum_t i0
    have hleft : ∑ x, A i0 x * (t * v x) = t * (μ * v i0) := by
      calc
        (∑ x, A i0 x * (t * v x)) =
            ∑ x, t * (A i0 x * v x) := by
              apply Finset.sum_congr rfl
              intro x _
              ring
        _ = t * (∑ x, A i0 x * v x) := by rw [Finset.mul_sum]
        _ = t * (μ * v i0) := by rw [heigv i0]
    have hright : ∑ x, A i0 x * w x = ν * (t * v i0) := by
      rw [heigw i0, ← ht_eq]
      ring
    rw [hleft, hright] at h
    have hp : 0 < t * v i0 := mul_pos htpos (hv i0)
    exact le_of_mul_le_mul_right (calc
      μ * (t * v i0) = t * (μ * v i0) := by ring
      _ ≤ ν * (t * v i0) := h) hp
  have hnu_le_mu : ν ≤ μ := by
    have h := hsum_s i1
    have hleft : ∑ x, A i1 x * w x = ν * (s * v i1) := by
      rw [heigw i1, ← hs_eq]
      ring
    have hright : ∑ x, A i1 x * (s * v x) = s * (μ * v i1) := by
      calc
        (∑ x, A i1 x * (s * v x)) =
            ∑ x, s * (A i1 x * v x) := by
              apply Finset.sum_congr rfl
              intro x _
              ring
        _ = s * (∑ x, A i1 x * v x) := by rw [Finset.mul_sum]
        _ = s * (μ * v i1) := by rw [heigv i1]
    rw [hleft, hright] at h
    have hp : 0 < s * v i1 := mul_pos hspos (hv i1)
    exact le_of_mul_le_mul_right (calc
      ν * (s * v i1) ≤ s * (μ * v i1) := h
      _ = μ * (s * v i1) := by ring) hp
  have hμν : μ = ν := le_antisymm hmu_le_nu hnu_le_mu
  set z : W → ℝ := fun i => w i - t * v i with hz_def
  have hzge0 : ∀ i, 0 ≤ z i := fun i => sub_nonneg.mpr (hzge i)
  have hz_i0 : z i0 = 0 := by
    have : w i0 = t * v i0 := by rw [← ht_eq]; ring
    simp [hz_def, this]
  have hAz : ∀ i, ∑ x, A i x * z x = μ * z i := by
    intro i
    have hexpand : ∑ x, A i x * z x =
        ∑ x, A i x * w x - t * ∑ x, A i x * v x := by
      rw [show (∑ x, A i x * z x) =
        ∑ x, (A i x * w x - A i x * (t * v x)) by
          apply Finset.sum_congr rfl
          intro x _
          simp only [hz_def]
          ring]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hexpand, heigw i, heigv i, ← hμν]
    simp [hz_def]
    ring
  have hpow_nonneg : ∀ k i j, 0 ≤ (A ^ k) i j := by
    intro k
    induction k with
    | zero =>
        intro i j
        rw [pow_zero, Matrix.one_apply]
        split <;> norm_num
    | succ k ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg (fun l _ =>
          mul_nonneg (ih i l) (hNonneg l j))
  have hstep : ∀ i, z i = 0 → ∀ j, 0 < A i j → z j = 0 := by
    intro i hi j hij
    have hzero := hAz i
    rw [hi, mul_zero] at hzero
    have hterms : ∀ x ∈ (Finset.univ : Finset W),
        0 ≤ A i x * z x := fun x _ =>
      mul_nonneg (hNonneg i x) (hzge0 x)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hzero j
      (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h hij.ne'
    · exact h
  have hprop : ∀ k i j, 0 < (A ^ k) i j → z i = 0 → z j = 0 := by
    intro k
    induction k with
    | zero =>
        intro i j h i0
        rw [pow_zero, Matrix.one_apply] at h
        by_cases hij : i = j
        · rwa [← hij]
        · simp [hij] at h
    | succ k ih =>
        intro i j h hi
        rw [pow_succ, Matrix.mul_apply] at h
        have hex : ∃ l, 0 < (A ^ k) i l * A l j := by
          by_contra hn
          push_neg at hn
          have : ∑ l, (A ^ k) i l * A l j ≤ 0 :=
            Finset.sum_nonpos (fun l _ => hn l)
          linarith
        obtain ⟨l, hl⟩ := hex
        have hl1 : 0 < (A ^ k) i l := by
          have hnon := hpow_nonneg k i l
          by_contra hn
          have hz : (A ^ k) i l = 0 := le_antisymm (le_of_not_gt hn) hnon
          rw [hz, zero_mul] at hl
          exact (lt_irrefl 0) hl
        have hl2 : 0 < A l j := by
          have hnon := hNonneg l j
          by_contra hn
          have hz : A l j = 0 := le_antisymm (le_of_not_gt hn) hnon
          rw [hz, mul_zero] at hl
          exact (lt_irrefl 0) hl
        exact hstep l (ih i l hl1 hi) j hl2
  have hz_all : ∀ j, z j = 0 := by
    intro j
    obtain ⟨k, hk⟩ := hConn i0 j
    exact hprop k i0 j hk hz_i0
  refine ⟨hμν, t, htpos, ?_⟩
  intro u
  have := hz_all u
  simp only [hz_def] at this
  linarith

theorem perron_unique_of_primitive
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (A : Matrix W W ℝ) (hA : Matrix.IsPrimitive A) : PerronUnique A := by
  apply perron_unique_of_irreducible A hA.nonneg
  intro i j
  obtain ⟨k, hk, hall⟩ := hA.exists_pos_pow
  exact ⟨k, hall i j⟩

end Spectral
end Foundations
