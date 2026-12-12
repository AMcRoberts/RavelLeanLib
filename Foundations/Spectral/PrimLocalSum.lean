import Foundations.Spectral.BetaPrimaryLocal

/-! # Local sums of integer carry sequences

For an integer matrix `A`, a prime `p` and any sequence of integer vectors `c`, the series
`∑ⱼ Aʲ cⱼ` converges in the β-primary space `Prim p A`: its tails lie in `Aᴷ(ℤ_pⁿ)`, which the
compactness argument `S_eventually_subset_thickening` drives into any neighbourhood of zero,
**uniformly in the sequence**.  The sum is additive, kills telescoping sequences
`A mⱼ₊₁ - mⱼ` up to `-m₀`, and is uniformly small on sequences vanishing below a fixed level.
These are the local inputs of the carry map from a solenoid. -/
namespace Foundations.Spectral.BetaPrimary

open Metric Filter Topology

variable (p : ℕ) [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

theorem norm_add_le_one {x y : Fin n → ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at hx hy ⊢
  intro i
  exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans (max_le (hx i) (hy i))

theorem lattice_add {x y : Fin n → ℚ_[p]} (hx : x ∈ lattice p (n := n))
    (hy : y ∈ lattice p (n := n)) : x + y ∈ lattice p (n := n) := by
  rw [lattice, mem_closedBall_zero_iff] at *
  exact norm_add_le_one p hx hy

/-- Integer vectors in `ℚ_pⁿ`. -/
noncomputable def intVec (m : Fin n → ℤ) : Fin n → ℚ_[p] := fun i => (m i : ℚ_[p])

theorem intVec_mem_lattice (m : Fin n → ℤ) : intVec p m ∈ lattice p (n := n) := by
  rw [lattice, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact Padic.norm_int_le_one _

theorem intVec_add (m m' : Fin n → ℤ) : intVec p (m + m') = intVec p m + intVec p m' := by
  funext i; simp [intVec]

theorem intVec_sub (m m' : Fin n → ℤ) : intVec p (m - m') = intVec p m - intVec p m' := by
  funext i; simp [intVec]

theorem intVec_zero : intVec p (0 : Fin n → ℤ) = 0 := by
  funext i; simp [intVec]

theorem act_intVec (m : Fin n → ℤ) : act p A (intVec p m) = intVec p (A.mulVec m) := by
  funext i
  simp [act, intVec, Matrix.mulVec, dotProduct, Matrix.map_apply]

theorem pow_mem_lattice (k : ℕ) {y : Fin n → ℚ_[p]} (hy : y ∈ lattice p (n := n)) :
    (act p A ^ k) y ∈ lattice p (n := n) := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact act_mem_lattice p A ih

/-- **Uniform contraction**: `Aᵏ` drives the whole unit lattice into any ball of `Prim`. -/
theorem uniform_small {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, ∀ y ∈ lattice p (n := n), ‖mk p A ((act p A ^ k) y)‖ < ε := by
  obtain ⟨K, hK⟩ := S_eventually_subset_thickening p A hε
  refine ⟨K, fun k hk y hy => ?_⟩
  have hmem : (act p A ^ k) y ∈ Metric.thickening ε (unitLattice p A) := by
    apply hK k hk
    exact ⟨y, hy, (Module.End.pow_apply _ _ _).symm⟩
  obtain ⟨w, hw, hdw⟩ := Metric.mem_thickening_iff.1 hmem
  have hwW : w ∈ unitPart p A := Submodule.subset_span hw
  calc ‖mk p A ((act p A ^ k) y)‖ = ‖mk p A ((act p A ^ k) y - w)‖ := by
        rw [map_sub, mk_unitPart p A w hwW, sub_zero]
    _ ≤ ‖(act p A ^ k) y - w‖ := norm_mk_le p A _
    _ < ε := by rwa [← dist_eq_norm]

/-- Partial sums `∑_{j<K} Aʲ cⱼ`. -/
noncomputable def partialSum (c : ℕ → Fin n → ℤ) (K : ℕ) : Fin n → ℚ_[p] :=
  ∑ j ∈ Finset.range K, (act p A ^ j) (intVec p (c j))

theorem partialSum_sub_mem (c : ℕ → Fin n → ℤ) (K : ℕ) : ∀ d : ℕ,
    ∃ y ∈ lattice p (n := n), partialSum p A c (K + d) - partialSum p A c K = (act p A ^ K) y
  | 0 => ⟨0, by simp [lattice], by simp⟩
  | d + 1 => by
    obtain ⟨y, hy, he⟩ := partialSum_sub_mem c K d
    refine ⟨y + (act p A ^ d) (intVec p (c (K + d))),
      lattice_add p hy (pow_mem_lattice p A d (intVec_mem_lattice p _)), ?_⟩
    have hs : partialSum p A c (K + (d + 1)) =
        partialSum p A c (K + d) + (act p A ^ (K + d)) (intVec p (c (K + d))) := by
      simp only [partialSum]
      rw [← add_assoc, Finset.sum_range_succ]
    rw [hs, map_add, pow_add, Module.End.mul_apply, ← he]
    abel_nf

theorem cauchy (c : ℕ → Fin n → ℤ) : CauchySeq (fun K => mk p A (partialSum p A c K)) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨K, hK⟩ := uniform_small p A hε
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨y, hy, he⟩ := partialSum_sub_mem p A c K d
  rw [dist_eq_norm, ← map_sub, he]
  exact hK K le_rfl y hy

/-- The local sum `∑ⱼ Aʲ cⱼ` in `Prim p A`. -/
noncomputable def localSum (c : ℕ → Fin n → ℤ) : Prim p A :=
  limUnder atTop (fun K => mk p A (partialSum p A c K))

theorem tendsto_localSum (c : ℕ → Fin n → ℤ) :
    Tendsto (fun K => mk p A (partialSum p A c K)) atTop (𝓝 (localSum p A c)) :=
  (cauchy p A c).tendsto_limUnder

/-- The tail bound, uniform in the sequence. -/
theorem localSum_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ c : ℕ → Fin n → ℤ, ∀ K ≥ K₀,
      ‖localSum p A c - mk p A (partialSum p A c K)‖ ≤ ε := by
  obtain ⟨K₀, hK⟩ := uniform_small p A hε
  refine ⟨K₀, fun c K hK' => ?_⟩
  have ht := ((tendsto_localSum p A c).sub_const (mk p A (partialSum p A c K))).norm
  refine le_of_tendsto ht (eventually_atTop.2 ⟨K, fun N hN => ?_⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨y, hy, he⟩ := partialSum_sub_mem p A c K d
  rw [← map_sub, he]
  exact (hK K hK' y hy).le

theorem localSum_add (c c' : ℕ → Fin n → ℤ) :
    localSum p A (c + c') = localSum p A c + localSum p A c' := by
  apply tendsto_nhds_unique (tendsto_localSum p A (c + c'))
  refine ((tendsto_localSum p A c).add (tendsto_localSum p A c')).congr fun K => ?_
  simp only [partialSum, Pi.add_apply, intVec_add, map_add, Finset.sum_add_distrib]

/-- The local sum as an additive homomorphism on carry sequences. -/
noncomputable def localSumHom : (ℕ → Fin n → ℤ) →+ Prim p A :=
  AddMonoidHom.mk' (localSum p A) (localSum_add p A)

theorem localSumHom_apply (c : ℕ → Fin n → ℤ) : localSumHom p A c = localSum p A c := rfl

/-- **Telescoping**: `∑ⱼ Aʲ (A mⱼ₊₁ - mⱼ) = -m₀`. -/
theorem localSum_telescope (m : ℕ → Fin n → ℤ) :
    localSum p A (fun j => A.mulVec (m (j + 1)) - m j) = -mk p A (intVec p (m 0)) := by
  have hpart : ∀ K, partialSum p A (fun j => A.mulVec (m (j + 1)) - m j) K =
      (act p A ^ K) (intVec p (m K)) - intVec p (m 0) := by
    intro K
    induction K with
    | zero => simp [partialSum]
    | succ K ih =>
      simp only [partialSum] at ih ⊢
      rw [Finset.sum_range_succ, ih, intVec_sub, map_sub, ← act_intVec, ← Module.End.mul_apply,
        ← pow_succ]
      abel
  apply tendsto_nhds_unique (tendsto_localSum p A _)
  have h0 : Tendsto (fun K => mk p A ((act p A ^ K) (intVec p (m K)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := uniform_small p A hε
    exact ⟨K, fun k hk => by rw [dist_zero_right]; exact hK k hk _ (intVec_mem_lattice p _)⟩
  have h1 := h0.sub_const (mk p A (intVec p (m 0)))
  rw [zero_sub] at h1
  refine h1.congr fun K => ?_
  rw [hpart, map_sub]

/-- Sequences vanishing below a fixed level have uniformly small local sums. -/
theorem localSum_small {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ c : ℕ → Fin n → ℤ, (∀ j < K₀, c j = 0) → ‖localSum p A c‖ ≤ ε := by
  obtain ⟨K₀, hK⟩ := localSum_sub_le p A hε
  refine ⟨K₀, fun c hc => ?_⟩
  have h0 : partialSum p A c K₀ = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hc j (Finset.mem_range.1 hj), intVec_zero, map_zero]
  have := hK c K₀ le_rfl
  rwa [h0, map_zero, sub_zero] at this

end Foundations.Spectral.BetaPrimary
