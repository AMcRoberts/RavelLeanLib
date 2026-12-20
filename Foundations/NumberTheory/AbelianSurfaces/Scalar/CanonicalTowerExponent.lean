/- Ravel Project, various models
The canonical integral tangent tower of `D_n = A⁴/K_n` and its step exponents.

Fix once and for all an affine chart `U₀` at the identity of `D_0` with a finite generating
set `S` (`towerOpen`, `towerGens`). The integral ring `R₀ = integralStalkSubring` and its
pullbacks along `arithIsogeny n` give one definite lattice `M_n = arithTowerLattice n` in
`T_0(D_0)`. A vector lies in `M_n` exactly when it is integral on every germ of `R₀` pulled
back from `D_n` (`mem_arithTowerLattice`). The chain is increasing, `p M_{n+1} ≤ M_n`, and
each `M_n` has full rank (`arith_tower_spec`). The step exponent
`towerStepExp n = log_p [M_{n+1} : M_n]` and its dual are definite natural numbers. They
satisfy `[M_{n+1} : M_n] = p^{towerStepExp n}`, `[M_n : p M_{n+1}] = p^{towerDualExp n}`,
and `towerStepExp n + towerDualExp n = 8 [L:ℚ] = dim_ℚ T_0(D_0)` (`tower_exponent_spec`). The
height balance is a statement about these exact numbers. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LatticeCovolumeHeight
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section

section CanonicalTower
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- The chosen affine chart at the identity of `D_0`. -/
def towerOpen : (arithObject A d L 0).left.Opens :=
  (exists_tower_generating_chart A d L).choose

theorem towerOpen_affine : IsAffineOpen (towerOpen A d L) :=
  (exists_tower_generating_chart A d L).choose_spec.choose

theorem towerOpen_mem : identityPoint L (arithObject A d L 0) ∈ towerOpen A d L :=
  (exists_tower_generating_chart A d L).choose_spec.choose_spec.choose

/-- The chosen finite generating set of the chart. -/
def towerGens : Finset Γ((arithObject A d L 0).left, towerOpen A d L) :=
  (exists_tower_generating_chart A d L).choose_spec.choose_spec.choose_spec.choose

theorem towerGens_spec :
    @Algebra.adjoin L Γ((arithObject A d L 0).left, towerOpen A d L) _ _
      (chartBaseMap L (towerOpen A d L)).toAlgebra
      (towerGens A d L : Set Γ((arithObject A d L 0).left, towerOpen A d L)) = ⊤ :=
  (exists_tower_generating_chart A d L).choose_spec.choose_spec.choose_spec.choose_spec

/-- **The canonical tangent lattice of `D_n`**, read in `T_0(D_0)`. -/
def arithTowerLattice (n : ℕ) : AddSubgroup (Additive (isogenyTangent L A d 0)) :=
  towerLattice L p (arithObject A d L) (arithIsogeny A d L) (towerOpen_mem A d L)
    (towerGens A d L) n

/-- **Which vectors lie in `M_n`.** -/
theorem mem_arithTowerLattice (n : ℕ) (x : Additive (isogenyTangent L A d 0)) :
    x ∈ arithTowerLattice A d L n ↔ ∀ t : identityStalk L (arithObject A d L n),
      (identityStalkMap L (arithIsogeny A d L n)).hom t ∈
          integralStalkSubring L p (towerOpen_mem A d L) (towerGens A d L) →
        stalkDeriv L (arithObject A d L 0) x
          ((identityStalkMap L (arithIsogeny A d L n)).hom t) ∈ integralClosure ℤ L :=
  mem_towerLattice L p _ _ _ _ n x

variable [NumberField L]
local notation "M" => arithTowerLattice A d L

/-- **The canonical tower.** Increasing, `p`-bounded, full rank, with exact step indices. -/
theorem arith_tower_spec (eq : L.fixingSubgroup = principalFrame A d.basis) :
    (∀ n, M n ≤ M (n + 1)) ∧
    (∀ n, smulSubgroup p (M (n + 1)) ≤ M n) ∧
    (∀ n, ∀ v : Additive (isogenyTangent L A d 0), ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M n) ∧
    (∀ n,
      Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) ∧
      Finite (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) ∧
      ∃ d_n d_nDual : ℕ,
        Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d_n ∧
        Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) = p ^ d_nDual ∧
        d_n + d_nDual =
          Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L) := by
  have : Module.Finite L (Additive (isogenyTangent L A d 0)) := isogenyTangent_finite A d L 0
  have h0_iso : ∃ v0 : arithObject A d L 0 ⟶ arithObject A d L 0,
      IsMonHom v0 ∧ arithIsogeny A d L 0 ≫ v0 = 𝟙 (arithObject A d L 0) := by
    obtain ⟨v0, hv0_hom, h0v, -⟩ := arithIsogeny_back_pair A d L 0 eq
    rw [pow_zero, pow_one] at h0v
    exact ⟨v0, hv0_hom, h0v⟩
  have hback : ∀ n, ∃ vn : arithObject A d L (n + 1) ⟶ arithObject A d L n,
      IsMonHom vn ∧ stepIsogeny A d L n ≫ vn = (𝟙 (arithObject A d L n)) ^ p := by
    intro n
    obtain ⟨vn, hvn_hom, hsv, -⟩ := step_back_pair A d L n eq
    exact ⟨vn, hvn_hom, hsv⟩
  obtain ⟨R_ring, M', hM, mono, step, span, bal⟩ := generic_fullRank_tower L
    (arithObject A d L) (arithIsogeny A d L) (stepIsogeny A d L) (arithIsogeny_step A d L)
    h0_iso hback (towerOpen_affine A d L) (towerOpen_mem A d L) (towerGens A d L)
    (towerGens_spec A d L)
  have e : M' = M := funext fun n => by
    rw [(hM n).2, (hM n).1]
    rfl
  subst e
  exact ⟨mono, step, span, bal⟩

/-- The step exponent `log_p [M_{n+1} : M_n]` of the canonical tower. -/
def towerStepExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))))

/-- The dual step exponent `log_p [M_n : p M_{n+1}]` of the canonical tower. -/
def towerDualExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)))

/-- **The step exponents are exact.** `[M_{n+1} : M_n] = p^{d_n}`, `[M_n : p M_{n+1}] = p^{d_n^∨}`
and `d_n + d_n^∨ = dim_ℚ T_0(D_0)`. -/
theorem tower_exponent_spec (eq : L.fixingSubgroup = principalFrame A d.basis) (n : ℕ) :
    Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ towerStepExp A d L n ∧
    Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) =
      p ^ towerDualExp A d L n ∧
    towerStepExp A d L n + towerDualExp A d L n =
      Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L := by
  obtain ⟨-, -, -, bal⟩ := arith_tower_spec A d L eq
  obtain ⟨-, -, a, b, ha, hb, hab⟩ := bal n
  have one : 1 < p := (Fact.out : p.Prime).one_lt
  have ea : towerStepExp A d L n = a := by
    unfold towerStepExp; rw [ha, Nat.log_pow one]
  have eb : towerDualExp A d L n = b := by
    unfold towerDualExp; rw [hb, Nat.log_pow one]
  rw [ea, eb]
  exact ⟨ha, hb, hab⟩

/-- Each step exponent is at most the rational dimension of `T_0(D_0)`. -/
theorem towerStepExp_le (eq : L.fixingSubgroup = principalFrame A d.basis) (n : ℕ) :
    towerStepExp A d L n ≤
      Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L := by
  rw [← (tower_exponent_spec A d L eq n).2.2]
  exact Nat.le_add_right _ _

end CanonicalTower
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
