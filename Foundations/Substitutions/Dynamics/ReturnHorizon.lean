import Mathlib

/-!
# Backward bound in an expanding coordinate

Ingredient of a computable carrier / return horizon (Codex, on paper, 2026-11-17): a history
`d (k+1) = β * d k + r k` with `β > 1`, bounded increments `|r k| ≤ A`, that ENDS inside `|d m| ≤ C`
stays inside `max C (A / (β - 1))` at every earlier step. No bound on the start is assumed.
The contracting coordinates are handled by `FiniteTrapCore.recurrent_coordinate_bound`.
-/

namespace PisotSpec.ReturnHorizon

theorem expanding_backward_bound {β A C : ℝ} (hβ : 1 < β) (d r : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ k, k < m → d (k + 1) = β * d k + r k) (hr : ∀ k, k < m → |r k| ≤ A)
    (hm : |d m| ≤ C) : ∀ k, k ≤ m → |d k| ≤ max C (A / (β - 1)) := by
  have hβ0 : (0 : ℝ) < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hB : A ≤ max C (A / (β - 1)) * (β - 1) := by
    calc A = A / (β - 1) * (β - 1) := by field_simp
      _ ≤ max C (A / (β - 1)) * (β - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hβ1.le
  have key : ∀ j, j ≤ m → |d (m - j)| ≤ max C (A / (β - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hm.trans (le_max_left _ _)
    | succ j ih =>
      intro hj
      have hk : m - (j + 1) < m := by omega
      have hk1 : m - (j + 1) + 1 = m - j := by omega
      have h1 := hstep _ hk
      rw [hk1] at h1
      obtain ⟨h2l, h2u⟩ := abs_le.mp (ih (by omega))
      obtain ⟨h3l, h3u⟩ := abs_le.mp (hr _ hk)
      have up : β * d (m - (j + 1)) ≤ β * max C (A / (β - 1)) := by linarith
      have lo : β * (-max C (A / (β - 1))) ≤ β * d (m - (j + 1)) := by linarith
      exact abs_le.mpr ⟨le_of_mul_le_mul_left lo hβ0, le_of_mul_le_mul_left up hβ0⟩
  intro k hk
  have h := key (m - k) (by omega)
  rwa [show m - (m - k) = k by omega] at h

/-- Forward bound in a contracting coordinate: a size sequence starting at `0` with
`s (k+1) ≤ ρ * s k + A`, `0 ≤ ρ < 1`, stays below `A / (1 - ρ)`. -/
theorem contracting_forward_bound {ρ A : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : 0 ≤ A) (s : ℕ → ℝ)
    (h0 : s 0 = 0) (hstep : ∀ k, s (k + 1) ≤ ρ * s k + A) : ∀ k, s k ≤ A / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := by linarith
  have hfix : ρ * (A / (1 - ρ)) + A = A / (1 - ρ) := by field_simp; ring
  intro k
  induction k with
  | zero => rw [h0]; exact div_nonneg hA h1.le
  | succ k ih =>
    calc s (k + 1) ≤ ρ * s k + A := hstep k
      _ ≤ ρ * (A / (1 - ρ)) + A := by nlinarith
      _ = A / (1 - ρ) := hfix

/-- **Finite state set.** Integer vectors on which an injective real-linear coordinate system is
bounded form a finite set. (Forward descendants of seeds stay in the original integer lattice, so the
real coordinates — the expanding one and the contracting conjugate ones — suffice for them.) -/
theorem finite_int_points {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hL : Function.Injective L) (B : ℝ) :
    {D : Fin n → ℤ | ∀ i, |L (fun a => (D a : ℝ)) i| ≤ B}.Finite := by
  obtain ⟨K, -, hanti⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
  set N : ℤ := ⌈(K : ℝ) * max B 0⌉ with hN
  apply Set.Finite.subset (Set.Finite.pi (fun _ : Fin n => (Finset.Icc (-N) N).finite_toSet))
  intro D hD
  simp only [Set.mem_setOf_eq] at hD
  intro a _
  have hx : ‖(fun a => (D a : ℝ))‖ ≤ K * max B 0 := by
    have h1 := hanti.le_mul_dist (fun a => (D a : ℝ)) 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun i => by
      rw [Real.norm_eq_abs]; exact (hD i).trans (le_max_left B 0)
  have ha : |(D a : ℝ)| ≤ K * max B 0 := by
    have h2 := norm_le_pi_norm (fun a => (D a : ℝ)) a
    rw [Real.norm_eq_abs] at h2
    exact h2.trans hx
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  have hc := Int.le_ceil ((K : ℝ) * max B 0)
  rw [Finset.coe_Icc, Set.mem_Icc]
  constructor
  · have : -(N : ℝ) ≤ (D a : ℝ) := by linarith
    exact_mod_cast this
  · have : (D a : ℝ) ≤ N := by linarith
    exact_mod_cast this

end PisotSpec.ReturnHorizon
