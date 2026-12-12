import Mathlib

/-! # Cocompact rational subgroups contain a scaled integer lattice

Let `Q ≤ ℚⁿ` be a subgroup embedded by `g` in a topological group `G` with cocompact image, and
suppose a continuous additive surjection `R : G → ℝⁿ` reads back the real coordinates of `Q`.
Then `Q` spans `ℚⁿ` (a nonzero rational functional killing `Q` would be bounded on `G`, yet `R`
is onto), and consequently `N • ℤⁿ ⊆ Q` for some positive integer `N`. -/
namespace Foundations.Spectral.RationalSpan

variable {n : ℕ}

/-- **Cocompactness forces full rational span.** -/
theorem span_eq_top_of_cocompact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (Q : AddSubgroup (Fin n → ℚ)) (g : Q →+ G) (R : G →+ (Fin n → ℝ)) (hR : Continuous R)
    (hRg : ∀ q : Q, R (g q) = fun j => ((q : Fin n → ℚ) j : ℝ)) (hRs : Function.Surjective R)
    {C : Set G} (hC : IsCompact C) (hcov : ∀ y : G, ∃ q : Q, y - g q ∈ C) :
    Submodule.span ℚ (Q : Set (Fin n → ℚ)) = ⊤ := by
  by_contra htop
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
  let a : Fin n → ℚ := fun j => φ (fun k => if j = k then 1 else 0)
  have hφa : ∀ x, φ x = ∑ j, x j * a j := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp [a, smul_eq_mul]
  let ψ : (Fin n → ℝ) → ℝ := fun x => ∑ j, (a j : ℝ) * x j
  have hψc : Continuous ψ := continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hψadd : ∀ x y, ψ (x + y) = ψ x + ψ y := by
    intro x y; simp only [ψ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hψQ : ∀ q : Q, ψ (R (g q)) = 0 := by
    intro q
    rw [hRg]
    have h0 : φ (q : Fin n → ℚ) = 0 := hφ (Submodule.subset_span q.2)
    rw [hφa] at h0
    have : ((∑ j, (q : Fin n → ℚ) j * a j : ℚ) : ℝ) = 0 := by rw [h0]; simp
    push_cast at this
    simp only [ψ]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨B, hB⟩ := (hC.image (hψc.comp hR)).isBounded.exists_norm_le
  have hbound : ∀ y : G, |ψ (R y)| ≤ B := by
    intro y
    obtain ⟨q, hq⟩ := hcov y
    have hsplit : ψ (R y) = ψ (R (y - g q)) := by
      have : y = (y - g q) + g q := by abel
      conv_lhs => rw [this, map_add, hψadd, hψQ, add_zero]
    rw [hsplit, ← Real.norm_eq_abs]
    exact hB _ ⟨_, hq, rfl⟩
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ0
    ext x
    simp [hφa, hall]
  obtain ⟨j, hj⟩ := hex
  have hjR : (a j : ℝ) ≠ 0 := by exact_mod_cast hj
  let x : Fin n → ℝ := fun k => if j = k then (B + 1) / (a j : ℝ) else 0
  obtain ⟨y, hy⟩ := hRs x
  have hψx : ψ x = B + 1 := by
    simp only [ψ, x, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    field_simp
  have := hbound y
  rw [hy, hψx] at this
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hbound 0)
  rw [abs_of_nonneg (by linarith)] at this
  linarith

/-- **Clearing denominators**: a subgroup spanning `ℚⁿ` contains `N • ℤⁿ`. -/
theorem exists_scale_of_span_eq_top (Q : AddSubgroup (Fin n → ℚ))
    (h : Submodule.span ℚ (Q : Set (Fin n → ℚ)) = ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : Fin n → ℤ, (fun j => (N : ℚ) * v j) ∈ Q := by
  classical
  have key : ∀ x ∈ Submodule.span ℚ (Q : Set (Fin n → ℚ)), ∃ d : ℕ, 0 < d ∧ (d : ℚ) • x ∈ Q := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
    | zero => exact ⟨1, one_pos, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, hd, hdx⟩ := hx
      obtain ⟨e, he, hey⟩ := hy
      refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
      have h1 : ((d * e : ℕ) : ℚ) • (x + y) = (e : ℤ) • ((d : ℚ) • x) + (d : ℤ) • ((e : ℚ) • y) := by
        ext k
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        simp only [zsmul_eq_mul]
        push_cast; ring
      rw [h1]
      exact Q.add_mem (Q.zsmul_mem hdx _) (Q.zsmul_mem hey _)
    | smul a x _ hx =>
      obtain ⟨d, hd, hdx⟩ := hx
      refine ⟨a.den * d, Nat.mul_pos a.den_pos hd, ?_⟩
      have hnum : a * a.den = a.num := Rat.mul_den_eq_num a
      have h1 : ((a.den * d : ℕ) : ℚ) • (a • x) = a.num • ((d : ℚ) • x) := by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
        push_cast
        rw [← hnum]; ring
      rw [h1]
      exact Q.zsmul_mem hdx _
  let e : Fin n → Fin n → ℚ := fun j k => if j = k then 1 else 0
  have he : ∀ j, ∃ d : ℕ, 0 < d ∧ (d : ℚ) • e j ∈ Q := fun j => key _ (by rw [h]; trivial)
  choose d hd hde using he
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => hd j, fun v => ?_⟩
  have hNe : ∀ j, ((∏ i, d i : ℕ) : ℚ) • e j ∈ Q := by
    intro j
    obtain ⟨c, hc⟩ : d j ∣ ∏ i, d i := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have : ((∏ i, d i : ℕ) : ℚ) • e j = (c : ℤ) • ((d j : ℚ) • e j) := by
      rw [hc]; ext k; simp only [Pi.smul_apply, smul_eq_mul]; simp only [zsmul_eq_mul]
      push_cast; ring
    rw [this]; exact Q.zsmul_mem (hde j) _
  have hsum : (fun j => ((∏ i, d i : ℕ) : ℚ) * v j) =
      ∑ j, (v j : ℤ) • (((∏ i, d i : ℕ) : ℚ) • e j) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
    simp only [zsmul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
    ring
  rw [hsum]
  exact Q.sum_mem fun j _ => Q.zsmul_mem (hNe j) _

end Foundations.Spectral.RationalSpan
