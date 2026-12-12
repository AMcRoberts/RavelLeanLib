import Mathlib

/-! The ordered-sweep product bound for orthogonal projections.

For orthogonal projections `E₀, …, E_{m-1}` on a real inner-product space (the block conditional
expectations of the shared-exterior DLR coupling in `L²` of the Wilson measure), with `Q_k = I - E_k`:

* `pyth`: `‖x‖² = ‖E x‖² + ‖x - E x‖²`.
* `sweep_energy`: along the ordered sweep `v_{k+1} = E_k v_k`, `‖v‖² = ‖v_m‖² + Σ_k ‖d_k‖²` with the
  discarded vectors `d_k = v_k - E_k v_k`.
* `violation_le`: the final violation of an earlier cut is bounded by the discarded norms of its later
  noncommuting cuts, `‖v_m - E_i v_m‖ ≤ Σ_{i < j < m, N i j} ‖d_j‖` (commuting later cuts only contract it).
* `sweep_bound`: if each cut has at most `d` noncommuting later cuts and at most `d` noncommuting earlier
  cuts, and `Σ_k ‖w - E_k w‖² ≥ Δ ‖w‖²` for `w` orthogonal to the common fixed space, then for `v`
  orthogonal to the fixed space, `(d² + Δ) ‖E_{m-1} ⋯ E₀ v‖² ≤ d² ‖v‖²`.

No locality or coupling is assumed here; those enter only through the commutation relation `N` and the
gap `Δ`, which must be verified for the actual block heat baths.
-/

namespace Foundations.Substitutions.WilsonTick.Sweep2

open Finset

noncomputable section

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal projection: idempotent and symmetric. -/
structure IsOProj (E : V →L[ℝ] V) : Prop where
  idem : ∀ x, E (E x) = E x
  symm : ∀ x y, inner ℝ (E x) y = inner ℝ x (E y)

lemma pyth {E : V →L[ℝ] V} (hE : IsOProj E) (x : V) : ‖x‖ ^ 2 = ‖E x‖ ^ 2 + ‖x - E x‖ ^ 2 := by
  have h1 : inner ℝ x (E x) = ‖E x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hE.symm, hE.idem]
  rw [norm_sub_sq_real, h1]; ring

lemma proj_norm_le {E : V →L[ℝ] V} (hE : IsOProj E) (x : V) : ‖E x‖ ≤ ‖x‖ := by
  have := pyth hE x
  exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg ‖x - E x‖]) 2 |>
    fun h => by nlinarith [norm_nonneg (E x), norm_nonneg x, sq_nonneg (‖x‖ - ‖E x‖)]

lemma comp_norm_le {E : V →L[ℝ] V} (hE : IsOProj E) (x : V) : ‖x - E x‖ ≤ ‖x‖ := by
  have := pyth hE x
  nlinarith [norm_nonneg (x - E x), norm_nonneg x, sq_nonneg ‖E x‖, sq_nonneg (‖x‖ - ‖x - E x‖)]

/-- The ordered sweep `v₀ = v`, `v_{k+1} = E_k v_k`. -/
def sv (E : ℕ → V →L[ℝ] V) (v : V) : ℕ → V
  | 0 => v
  | k + 1 => E k (sv E v k)

/-- The discarded vector at cut `k`. -/
def dk (E : ℕ → V →L[ℝ] V) (v : V) (k : ℕ) : V := sv E v k - E k (sv E v k)

variable {E : ℕ → V →L[ℝ] V}

/-- **Energy identity of the sweep.** -/
theorem sweep_energy (hE : ∀ k, IsOProj (E k)) (v : V) (m : ℕ) :
    ‖v‖ ^ 2 = ‖sv E v m‖ ^ 2 + ∑ k ∈ range m, ‖dk E v k‖ ^ 2 := by
  induction m with
  | zero => simp [sv]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pyth (hE m) (sv E v m)]
    simp only [sv, dk]; ring

/-- **Violation bound**: `‖v_{i+1+t} - E_i v_{i+1+t}‖ ≤ Σ_{j ∈ [i+1, i+1+t), N i j} ‖d_j‖`. -/
theorem violation_le (hE : ∀ k, IsOProj (E k)) (N : ℕ → ℕ → Prop) [DecidableRel N]
    (hC : ∀ i j, ¬ N i j → ∀ x, E i (E j x) = E j (E i x)) (v : V) (i : ℕ) (t : ℕ) :
    ‖sv E v (i + 1 + t) - E i (sv E v (i + 1 + t))‖ ≤
      ∑ j ∈ Finset.Ico (i + 1) (i + 1 + t), if N i j then ‖dk E v j‖ else 0 := by
  induction t with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
    rw [show sv E v (i + 1) = E i (sv E v i) from rfl, (hE i).idem, sub_self, norm_zero]
  | succ t ih =>
    set j := i + 1 + t with hj
    rw [show i + 1 + (t + 1) = j + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have hs : sv E v (j + 1) = E j (sv E v j) := rfl
    by_cases hN : N i j
    · simp only [hN, if_true]
      have e : sv E v (j + 1) - E i (sv E v (j + 1)) =
          (sv E v j - E i (sv E v j)) - (dk E v j - E i (dk E v j)) := by
        rw [hs]; simp only [dk, map_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := comp_norm_le (hE i) (dk E v j)
      linarith
    · simp only [hN, if_false, add_zero]
      have e : sv E v (j + 1) - E i (sv E v (j + 1)) = E j (sv E v j - E i (sv E v j)) := by
        rw [hs, hC i j hN, map_sub]
      rw [e]
      exact (proj_norm_le (hE j) _).trans ih

/-- The common fixed space is preserved in the orthogonal complement. -/
lemma sv_orth (hE : ∀ k, IsOProj (E k)) (m : ℕ) (v : V)
    (hv : ∀ u, (∀ k < m, E k u = u) → inner ℝ v u = 0) :
    ∀ k ≤ m, ∀ u, (∀ k < m, E k u = u) → inner ℝ (sv E v k) u = 0 := by
  intro k hk
  induction k with
  | zero => exact hv
  | succ k ih =>
    intro u hu
    show inner ℝ (E k (sv E v k)) u = 0
    rw [(hE k).symm, hu k (by omega)]
    exact ih (by omega) u hu

/-- **Ordered-sweep product bound.** -/
theorem sweep_bound (hE : ∀ k, IsOProj (E k)) (N : ℕ → ℕ → Prop) [DecidableRel N]
    (hC : ∀ i j, ¬ N i j → ∀ x, E i (E j x) = E j (E i x)) (m d : ℕ)
    (hd1 : ∀ i < m, ((Finset.range m).filter fun j => i < j ∧ N i j).card ≤ d)
    (hd2 : ∀ j < m, ((Finset.range m).filter fun i => i < j ∧ N i j).card ≤ d)
    {Δ : ℝ} (hgap : ∀ w, (∀ u, (∀ k < m, E k u = u) → inner ℝ w u = 0) →
      Δ * ‖w‖ ^ 2 ≤ ∑ k ∈ range m, ‖w - E k w‖ ^ 2)
    (v : V) (hv : ∀ u, (∀ k < m, E k u = u) → inner ℝ v u = 0) :
    ((d : ℝ) ^ 2 + Δ) * ‖sv E v m‖ ^ 2 ≤ (d : ℝ) ^ 2 * ‖v‖ ^ 2 := by
  set x : ℕ → ℝ := fun j => ‖dk E v j‖
  set a : ℕ → ℕ → ℝ := fun i j => if i < j ∧ N i j then 1 else 0
  have hviol : ∀ i < m, ‖sv E v m - E i (sv E v m)‖ ≤ ∑ j ∈ range m, a i j * x j := fun i hi => by
    have h := violation_le hE N hC v i (m - (i + 1))
    rw [show i + 1 + (m - (i + 1)) = m by omega] at h
    refine h.trans (le_of_eq ?_)
    rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ m by omega)]
    have h0 : ∑ j ∈ range (i + 1), a i j * x j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : ¬ i < j := by simp at hj; omega
        simp [a, this]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i < j := by simp at hj; omega
    by_cases hN : N i j <;> simp [a, hN, hij, x]
  -- sum of squared violations
  have hrow : ∀ i < m, (∑ j ∈ range m, a i j * x j) ^ 2 ≤ d * ∑ j ∈ range m, a i j * x j ^ 2 := by
    intro i hi
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun j => a i j) (fun j => a i j * x j)
    have ha2 : ∀ j, a i j ^ 2 = a i j := fun j => by simp only [a]; split_ifs <;> norm_num
    have e1 : ∑ j ∈ range m, a i j * (a i j * x j) = ∑ j ∈ range m, a i j * x j :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← pow_two, ha2]
    have e2 : ∑ j ∈ range m, (a i j * x j) ^ 2 = ∑ j ∈ range m, a i j * x j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, ha2]
    have e3 : ∑ j ∈ range m, a i j ^ 2 = (((range m).filter fun j => i < j ∧ N i j).card : ℝ) := by
      simp_rw [ha2]; simp only [a]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e1, e2, e3] at hcs
    have hnn : 0 ≤ ∑ j ∈ range m, a i j * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by simp only [a]; split_ifs <;> norm_num) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd1 i hi) hnn)
  have hcol : ∑ i ∈ range m, ∑ j ∈ range m, a i j * x j ^ 2 ≤ d * ∑ j ∈ range m, x j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_mul]
    have e3 : ∑ i ∈ range m, a i j = (((range m).filter fun i => i < j ∧ N i j).card : ℝ) := by
      simp only [a]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [e3]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd2 j (Finset.mem_range.mp hj)) (sq_nonneg _)
  have hsum : ∑ i ∈ range m, ‖sv E v m - E i (sv E v m)‖ ^ 2 ≤ (d : ℝ) ^ 2 * ∑ j ∈ range m, x j ^ 2 := by
    calc ∑ i ∈ range m, ‖sv E v m - E i (sv E v m)‖ ^ 2
        ≤ ∑ i ∈ range m, (∑ j ∈ range m, a i j * x j) ^ 2 :=
          Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _)
            (hviol i (Finset.mem_range.mp hi)) 2
      _ ≤ ∑ i ∈ range m, d * ∑ j ∈ range m, a i j * x j ^ 2 :=
          Finset.sum_le_sum fun i hi => hrow i (Finset.mem_range.mp hi)
      _ = d * ∑ i ∈ range m, ∑ j ∈ range m, a i j * x j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ d * (d * ∑ j ∈ range m, x j ^ 2) := mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg _)
      _ = _ := by ring
  have hen := sweep_energy hE v m
  have hg := hgap (sv E v m) (sv_orth hE m v hv m le_rfl)
  nlinarith [hen, hg, hsum]

/-- **Repeated sweeps**: `((d² + Δ)/d²)^r ‖S^r v‖² ≤ ‖v‖²`, i.e. `‖S^r v‖² ≤ (d²/(d²+Δ))^r ‖v‖²`. -/
theorem sweep_iter (hE : ∀ k, IsOProj (E k)) (N : ℕ → ℕ → Prop) [DecidableRel N]
    (hC : ∀ i j, ¬ N i j → ∀ x, E i (E j x) = E j (E i x)) (m d : ℕ) (hd0 : 0 < d)
    (hd1 : ∀ i < m, ((Finset.range m).filter fun j => i < j ∧ N i j).card ≤ d)
    (hd2 : ∀ j < m, ((Finset.range m).filter fun i => i < j ∧ N i j).card ≤ d)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hgap : ∀ w, (∀ u, (∀ k < m, E k u = u) → inner ℝ w u = 0) →
      Δ * ‖w‖ ^ 2 ≤ ∑ k ∈ range m, ‖w - E k w‖ ^ 2) (r : ℕ) :
    ∀ v : V, (∀ u, (∀ k < m, E k u = u) → inner ℝ v u = 0) →
      (((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2) ^ r * ‖(fun w => sv E w m)^[r] v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hd0r : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdpos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd0r 2
  induction r with
  | zero => intro v _; simp
  | succ r ih =>
    intro v hv
    rw [Function.iterate_succ_apply]
    have hS := sweep_bound hE N hC m d hd1 hd2 hgap v hv
    have hSo := sv_orth hE m v hv m le_rfl
    have h1 := ih (sv E v m) hSo
    have hq : 0 ≤ ((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2 := by positivity
    have h2 : ((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2 * ‖sv E v m‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]; linarith
    calc (((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2) ^ (r + 1) * ‖(fun w => sv E w m)^[r] (sv E v m)‖ ^ 2
        = ((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2 *
            ((((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2) ^ r * ‖(fun w => sv E w m)^[r] (sv E v m)‖ ^ 2) := by ring
      _ ≤ ((d : ℝ) ^ 2 + Δ) / (d : ℝ) ^ 2 * ‖sv E v m‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hq
      _ ≤ _ := h2

end

end Foundations.Substitutions.WilsonTick.Sweep2
