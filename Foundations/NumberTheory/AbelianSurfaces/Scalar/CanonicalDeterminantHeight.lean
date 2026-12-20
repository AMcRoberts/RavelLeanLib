/- Ravel Project, various models
The intrinsic Arakelov / Faltings height on the canonical cotangent lattice tower
`Ω_n = zDualLattice (canTowerLattice n)` and its exact step law.

Key results:
1. `anti_cumulative_index_card`: for any antitone lattice chain `Ω (n + 1) ≤ Ω n`
   with `Nat.card (Ω j ⧸ Ω (j + 1)) = p ^ d j`,
   `Nat.card (Ω 0 ⧸ Ω n) = p ^ (∑ j ∈ Finset.range n, d j)`.
2. `canCotangent_cumul_card`: instantiated on `Ω_n = zDualLattice (canTowerLattice n)`,
   `Nat.card (Ω_0 ⧸ Ω_n) = p ^ (∑ j ∈ Finset.range n, canStepExp j)`.
3. `canArakelovHeight`: the intrinsic adelic covolume height of `D_n = A⁴ / K_n`
   relative to `D_0`:
     `h(D_n) := (1/2) * log (#K_n) - (1/[L:ℚ]) * log (#(Ω_0 ⧸ Ω_n))`.
4. `canArakelovHeight_step`: beyond the stable depth `M` of `TowerVolume.tower_volume`,
     `h(D_{n+1}) - h(D_n) = stepHeightDefect L p (16 - r) (canStepExp n)`.
5. `canArakelovHeight_telescoping` and `canArakelovHeight_bounded_of_balanced`:
   once `canStepExp` stabilizes to `d_inf` with `2 * d_inf = (16 - r) * [L : ℚ]`,
   `canArakelovHeight` is identically constant beyond `max (M + 1) N₀` and uniformly
   bounded on the entire tower.
6. `stalkDeriv_mul_vanishing`: Leibniz vanishing at `0` — any product of two
   identity-stalk germs vanishing at `0` has identically zero tangent derivation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DualTowerLattice
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section AntitoneCumulative
/-- **Cumulative shrinking index.**
For `Ω (n + 1) ≤ Ω n` with `#(Ω j ⧸ Ω (j + 1)) = p ^ d j`,
`#(Ω 0 ⧸ Ω n) = p ^ (∑ j ∈ Finset.range n, d j)`. -/
theorem anti_cumulative_index_card {V : Type*} [AddCommGroup V] {p : ℕ}
    (Ω : ℕ → AddSubgroup V) (hanti : ∀ n, Ω (n + 1) ≤ Ω n)
    (d : ℕ → ℕ)
    (hfin : ∀ n, Finite (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)))
    (hcard : ∀ n, Nat.card (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)) = p ^ d n) :
    ∀ n : ℕ,
      Ω n ≤ Ω 0 ∧
      Finite (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) ∧
      Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) = p ^ (∑ j ∈ Finset.range n, d j) := by
  intro n
  induction n with
  | zero =>
    have htop : (Ω 0).addSubgroupOf (Ω 0) = ⊤ := by ext x; simp
    have hsub : Subsingleton (Ω 0 ⧸ (Ω 0).addSubgroupOf (Ω 0)) := by
      rw [htop]
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      exact ((QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.mem_top x)).trans
        ((QuotientAddGroup.eq_zero_iff y).mpr (AddSubgroup.mem_top y)).symm
    refine ⟨le_rfl, inferInstance, ?_⟩
    rw [Finset.sum_range_zero, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    obtain ⟨hle, hfin_n, hcard_n⟩ := ih
    have hle' : Ω (n + 1) ≤ Ω 0 := (hanti n).trans hle
    have := hfin_n
    have := hfin n
    obtain ⟨hfin_s, hcard_s⟩ := triple_quotient_card (Ω (n + 1)) (Ω n) (Ω 0) (hanti n) hle
    refine ⟨hle', hfin_s, ?_⟩
    rw [hcard_s, hcard_n, hcard n, Finset.sum_range_succ, pow_add]

end AntitoneCumulative

section CanonicalArakelovHeight
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule

/-- **Cumulative cotangent covolume on the canonical tower:**
`Nat.card (Ω_0 ⧸ Ω_n) = p ^ (∑ j < n, canStepExp j)`. -/
theorem canCotangent_cumul_card (n : ℕ) :
    letI : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
      Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
    let Ω := fun k => zDualLattice (canTowerLattice A d L eq k)
    Ω n ≤ Ω 0 ∧
    Finite (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) ∧
    Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) =
      p ^ (∑ j ∈ Finset.range n, canStepExp A d L eq j) := by
  let : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
  let Ω := fun k => zDualLattice (canTowerLattice A d L eq k)
  have hanti : ∀ k, Ω (k + 1) ≤ Ω k := fun k => (canCotangent_tower_spec A d L eq k).1
  have hcard : ∀ k, Nat.card (Ω k ⧸ (Ω (k + 1)).addSubgroupOf (Ω k)) =
      p ^ canStepExp A d L eq k :=
    fun k => (canCotangent_tower_spec A d L eq k).2.2
  have hfin : ∀ k, Finite (Ω k ⧸ (Ω (k + 1)).addSubgroupOf (Ω k)) := fun k => by
    have hpos : 0 < Nat.card (Ω k ⧸ (Ω (k + 1)).addSubgroupOf (Ω k)) := by
      rw [hcard k]
      exact pow_pos (Fact.out : p.Prime).pos _
    exact Nat.finite_of_card_ne_zero hpos.ne'
  exact anti_cumulative_index_card Ω hanti (canStepExp A d L eq) hfin hcard n

/-- **The intrinsic Arakelov / Faltings height of `D_n` relative to `D_0`** on the
canonical cotangent lattice tower `Ω_n = zDualLattice (canTowerLattice n)`:
  `h(D_n) := (1/2) * log (#K_n) - (1/[L:ℚ]) * log (#(Ω_0 ⧸ Ω_n))`. -/
def canArakelovHeight (n : ℕ) : ℝ :=
  let : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
  let Ω := fun k => zDualLattice (canTowerLattice A d L eq k)
  (1 / 2 : ℝ) * Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup n) : ℝ) -
    (1 / (Module.finrank ℚ L : ℝ)) *
      Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ)

/-- **Exact step formula for `canArakelovHeight`:**
Beyond the stable depth `M + 1`,
`canArakelovHeight (n + 1) - canArakelovHeight n = stepHeightDefect L p (16 - r) (canStepExp n)`. -/
theorem canArakelovHeight_step :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M + 1,
        canArakelovHeight A d L eq (n + 1) - canArakelovHeight A d L eq n =
          stepHeightDefect L p (16 - r) (canStepExp A d L eq n) := by
  obtain ⟨M, r, hiff, hle, hvol⟩ := tower_volume A d
  refine ⟨M, r, hiff, hle, fun n hn => ?_⟩
  have hKstep : Nat.card (orbitKernel A d.basis L.fixingSubgroup (n + 1)) =
      Nat.card (orbitKernel A d.basis L.fixingSubgroup n) * p ^ (16 - r) := by
    rw [eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := hvol (M + k) (Nat.le_add_right M k) 1
    rw [mul_one] at h1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
  have hKpos : (Nat.card (orbitKernel A d.basis L.fixingSubgroup n) : ℝ) ≠ 0 := by
    have : Finite (orbitKernel A d.basis L.fixingSubgroup n) :=
      kernel_finite A d.basis L.fixingSubgroup n
    have : Nonempty (orbitKernel A d.basis L.fixingSubgroup n) := ⟨0⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hppos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlogK : Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup (n + 1)) : ℝ) -
      Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup n) : ℝ) =
      ((16 - r : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [hKstep, Nat.cast_mul, Nat.cast_pow, Real.log_mul hKpos (pow_ne_zero _ hppos),
      Real.log_pow]
    ring
  let : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
  let Ω := fun k => zDualLattice (canTowerLattice A d L eq k)
  have hcum1 : Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) =
      p ^ (∑ j ∈ Finset.range n, canStepExp A d L eq j) :=
    (canCotangent_cumul_card A d L eq n).2.2
  have hcum2 : Nat.card (Ω 0 ⧸ (Ω (n + 1)).addSubgroupOf (Ω 0)) =
      p ^ (∑ j ∈ Finset.range (n + 1), canStepExp A d L eq j) :=
    (canCotangent_cumul_card A d L eq (n + 1)).2.2
  have hlogΩ : Real.log (Nat.card (Ω 0 ⧸ (Ω (n + 1)).addSubgroupOf (Ω 0)) : ℝ) -
      Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ) =
      (canStepExp A d L eq n : ℝ) * Real.log (p : ℝ) := by
    rw [hcum2, hcum1, Finset.sum_range_succ, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ hppos) (pow_ne_zero _ hppos), Real.log_pow, Real.log_pow]
    ring
  unfold canArakelovHeight stepHeightDefect
  have hdiff : ((1 / 2 : ℝ) * Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup (n + 1)) : ℝ) -
        (1 / (Module.finrank ℚ L : ℝ)) *
          Real.log (Nat.card (Ω 0 ⧸ (Ω (n + 1)).addSubgroupOf (Ω 0)) : ℝ)) -
      ((1 / 2 : ℝ) * Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup n) : ℝ) -
        (1 / (Module.finrank ℚ L : ℝ)) *
          Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ)) =
      (1 / 2 : ℝ) * (Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup (n + 1)) : ℝ) -
        Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup n) : ℝ)) -
      (1 / (Module.finrank ℚ L : ℝ)) *
        (Real.log (Nat.card (Ω 0 ⧸ (Ω (n + 1)).addSubgroupOf (Ω 0)) : ℝ) -
          Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ)) := by ring
  change ((1 / 2 : ℝ) * Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup (n + 1)) : ℝ) -
        (1 / (Module.finrank ℚ L : ℝ)) *
          Real.log (Nat.card (Ω 0 ⧸ (Ω (n + 1)).addSubgroupOf (Ω 0)) : ℝ)) -
      ((1 / 2 : ℝ) * Real.log (Nat.card (orbitKernel A d.basis L.fixingSubgroup n) : ℝ) -
        (1 / (Module.finrank ℚ L : ℝ)) *
          Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ)) = _
  rw [hdiff, hlogK, hlogΩ]
  ring

/-- **Telescoping law for `canArakelovHeight`:**
Beyond `M + 1`, `canArakelovHeight (n + k) - canArakelovHeight n` equals the sum of
the step height defects. -/
theorem canArakelovHeight_telescoping :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M + 1, ∀ k : ℕ,
        canArakelovHeight A d L eq (n + k) - canArakelovHeight A d L eq n =
          ∑ j ∈ Finset.range k,
            stepHeightDefect L p (16 - r) (canStepExp A d L eq (n + j)) := by
  obtain ⟨M, r, hiff, hle, hstep⟩ := canArakelovHeight_step A d L eq
  refine ⟨M, r, hiff, hle, fun n hn k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc, ← hstep (n + k) (by omega)]
    ring

/-- **Uniform boundedness of `canArakelovHeight` under balanced stabilization:**
If `canStepExp` stabilizes to `d_inf` with `2 * d_inf = (16 - r) * [L : ℚ]`, then
`canArakelovHeight` is identically constant beyond `max (M + 1) N₀` and uniformly
bounded on the entire tower. -/
theorem canArakelovHeight_bounded_of_balanced :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ N₀ d_inf : ℕ,
        (∀ n ≥ N₀, canStepExp A d L eq n = d_inf) →
        2 * d_inf = (16 - r) * Module.finrank ℚ L →
        (∀ n ≥ max (M + 1) N₀,
          canArakelovHeight A d L eq n = canArakelovHeight A d L eq (max (M + 1) N₀)) ∧
        ∃ B : ℝ, ∀ n : ℕ, |canArakelovHeight A d L eq n| ≤ B := by
  obtain ⟨M, r, hiff, hle, htel⟩ := canArakelovHeight_telescoping A d L eq
  refine ⟨M, r, hiff, hle, fun N₀ d_inf hconst hbal => ?_⟩
  let N := max (M + 1) N₀
  have hzero : stepHeightDefect L p (16 - r) d_inf = 0 :=
    stepHeightDefect_zero_of_balanced p (16 - r) d_inf hbal
  have hconstH : ∀ n ≥ N, canArakelovHeight A d L eq n = canArakelovHeight A d L eq N := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have ht := htel N (le_max_left _ _) k
    have hsum : ∑ j ∈ Finset.range k,
        stepHeightDefect L p (16 - r) (canStepExp A d L eq (N + j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hconst (N + j) (le_trans (le_max_right _ _) (Nat.le_add_right N j)), hzero]
    linarith
  refine ⟨hconstH, (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun j => |canArakelovHeight A d L eq j|), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Finset.le_sup' (f := fun j => |canArakelovHeight A d L eq j|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · rw [hconstH n (Nat.le_of_not_ge hn)]
    exact Finset.le_sup' (f := fun j => |canArakelovHeight A d L eq j|)
      (Finset.mem_range.mpr (Nat.lt_succ_self N))

end CanonicalArakelovHeight

section LeibnizVanishing
variable (L : IntermediateField ℚ Closure)

/-- **Leibniz vanishing at the identity:**
Any product of two identity-stalk germs vanishing at `0` has identically zero tangent
derivation for every tangent vector `v ∈ T_0(G)`. -/
theorem stalkDeriv_mul_vanishing {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    (v : Additive (tangent (closedPoint L) G))
    (g₁ g₂ : identityStalk L G)
    (h₁ : stalkEval L G g₁ = 0) (h₂ : stalkEval L G g₂ = 0) :
    stalkDeriv L G v (g₁ * g₂) = 0 := by
  rw [stalkDeriv_mul, h₁, h₂, zero_mul, zero_mul, add_zero]

end LeibnizVanishing

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
