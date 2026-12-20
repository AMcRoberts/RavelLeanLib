/- Ravel Project, various models
Joining the kernel leg and the lattice leg on the integral canonical germ tower.

`intGermTowerLattice n` is the tangent lattice of the integral canonical germs `intCanGerms n`
alone (no `canFilter`). It is stable (`intGermTower_mono`, `intGermTower_p`), sits inside
`intCanTowerLattice n`, and is finitely generated. The descended germs of `intDescRep` are
integral canonical germs (`stepDescend_intGerm_mem`), so the descended differential lands in the
`𝒪_L`-dual `L_{M+k+1}^{germ,*}` (`intDescLdiff_mem`), giving
`intDescCotToGermStep : intDescCot M k →+ L_{M+k+1}^{germ,*} ⧸ L_{M+k+2}^{germ,*}`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalDual
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

section IntGermDescend
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- **Integral canonical chart functions descend to integral canonical germs.** -/
theorem stepDescend_intGerm_mem (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : x ∈ intCanFixed A d L (n + 2) (n + 1))
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) :
    ((arithObject A d L (n + 1)).left.presheaf.germ (stepOpen A d L n) _
      (identity_mem_stepOpen A d L n)).hom (stepDescend A d L n x (fun k hk => hx.2 k hk) hH) ∈
        intCanGerms A d L (n + 1) :=
  ⟨n + 2, stepOpen A d L n, identity_mem_stepOpen A d L n, stepChart_le_origin A d L n,
    stepDescend A d L n x (fun k hk => hx.2 k hk) hH,
    (chartPull_stepDescend A d L n x _ hH).symm ▸ hx, rfl⟩

theorem intDescRep_germ_mem (M k : ℕ) {z} (hz : z ∈ intDescRep A d L M k) :
    z.1 ∈ intCanGerms A d L (M + k + 1) := by
  obtain ⟨x, hH, -, -, rfl⟩ := hz
  exact stepDescend_intGerm_mem A d L (M + k) x.1 x.2 hH

end IntGermDescend

section IntGermTower
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)

/-- **The integral canonical germ tower** `L_n^{germ} ⊆ T_0(D_0)`: tangent lattice of
`intCanGerms n` read along `canMap n`. -/
def intGermTowerLattice (n : ℕ) :
    AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  setTower L (arithObject A d L) (canMap A d L eq) (intCanGerms A d L) n

theorem intGermTower_mono (n : ℕ) :
    intGermTowerLattice A d L eq n ≤ intGermTowerLattice A d L eq (n + 1) :=
  setTower_mono L _ _ (intCanGerms A d L) (stepIsogeny A d L) (canMap_step A d L eq)
    (fun n _ hs => intCanGerms_step A d L n hs) n

theorem intGermTower_p (n : ℕ) :
    smulSubgroup p (intGermTowerLattice A d L eq (n + 1)) ≤ intGermTowerLattice A d L eq n :=
  setTower_p L p _ _ (intCanGerms A d L) (stepIsogeny A d L) (canMap_step A d L eq)
    (backMap A d L eq) (step_backMap A d L eq)
    (fun n _ hs => intCanGerms_back A d L n _ (step_backMap A d L eq n) hs) n

theorem intGermTower_le_intCanTower (n : ℕ) :
    intGermTowerLattice A d L eq n ≤ intCanTowerLattice A d L eq n :=
  fun _ hx s hs => hx s hs.1

end IntGermTower

section IntGermDual
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

/-- Every `intGermTowerLattice n` is finitely generated over `ℤ`. -/
theorem intGermTower_fg [NumberField L] (n : ℕ) :
    Module.Finite ℤ (intGermTowerLattice A d L eq n) := by
  have := intCanTower_fg_all A d L eq n
  have : IsNoetherian ℤ (intCanTowerLattice A d L eq n) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  exact Module.Finite.of_injective
    (AddSubgroup.inclusion (intGermTower_le_intCanTower A d L eq n)).toIntLinearMap
    (AddSubgroup.inclusion_injective (intGermTower_le_intCanTower A d L eq n))

/-- **The `𝒪_L`-dual integral canonical germ lattice** `L_n^{germ,*}`. -/
abbrev intGermLDual (n : ℕ) : AddSubgroup (Module.Dual L TT) :=
  oDualLattice (intGermTowerLattice A d L eq n)

theorem intGermLDual_anti (n : ℕ) : intGermLDual A d L eq (n + 1) ≤ intGermLDual A d L eq n :=
  oDualLattice_anti (intGermTower_mono A d L eq n)

theorem intCanLDual_le_intGermLDual (n : ℕ) :
    intCanLDual A d L eq n ≤ intGermLDual A d L eq n :=
  oDualLattice_anti (intGermTower_le_intCanTower A d L eq n)

theorem ldiff_intDescRep_mem (M k : ℕ) {z} (hz : z ∈ intDescRep A d L M k) :
    ldiff A d L eq (M + k + 1) z.1 ∈ intGermLDual A d L eq (M + k + 1) :=
  fun _ hx => hx z.1 (intDescRep_germ_mem A d L M k hz)

theorem ldiff_intDescIdeal_mem (M k : ℕ) {z} (hz : z ∈ intDescIdeal A d L M k) :
    ldiff A d L eq (M + k + 1) z.1 ∈ intGermLDual A d L eq (M + k + 1) := by
  have : intDescIdeal A d L M k ≤ (intGermLDual A d L eq (M + k + 1)).comap
      ((ldiff A d L eq (M + k + 1)).comp (AddMonoidHom.fst _ _)) := by
    rw [intDescIdeal, AddSubgroup.closure_le]
    rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
    · exact ldiff_intDescRep_mem A d L eq M k hz
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      change ldiff A d L eq (M + k + 1) (a.1 * b.1) ∈ _
      rw [ldiff_mul_vanish A d L eq (M + k + 1) (intDescRep_eval A d L M k ha)
        (intDescRep_eval A d L M k hb)]
      exact zero_mem _
  exact this hz

/-- **The descended differential lands in `L_{M+k+1}^{germ,*}`.** -/
theorem intDescLdiff_mem (M k : ℕ) (z : intDescCot A d L M k) :
    intDescLdiff A d L eq M k z ∈ intGermLDual A d L eq (M + k + 1) := by
  induction z using QuotientAddGroup.induction_on with
  | H z => exact ldiff_intDescIdeal_mem A d L eq M k z.2

/-- The descended differential `intDescCot M k →+ L_{M+k+1}^{germ,*}`. -/
def intDescCotToGermLDual (M k : ℕ) :
    intDescCot A d L M k →+ intGermLDual A d L eq (M + k + 1) :=
  (intDescLdiff A d L eq M k).codRestrict _ (intDescLdiff_mem A d L eq M k)

theorem intDescCotToGermLDual_mk (M k : ℕ) (z : intDescIdeal A d L M k) :
    (intDescCotToGermLDual A d L eq M k (QuotientAddGroup.mk z)).1 =
      ldiff A d L eq (M + k + 1) z.1.1 := rfl

/-- **The joined step map** `intDescCot M k →+ L_{M+k+1}^{germ,*} ⧸ L_{M+k+2}^{germ,*}`. -/
def intDescCotToGermStep (M k : ℕ) :
    intDescCot A d L M k →+ intGermLDual A d L eq (M + k + 1) ⧸
      (intGermLDual A d L eq (M + k + 1 + 1)).addSubgroupOf (intGermLDual A d L eq (M + k + 1)) :=
  (QuotientAddGroup.mk' _).comp (intDescCotToGermLDual A d L eq M k)

theorem intDescCotToGermStep_mk (M k : ℕ) (z : intDescIdeal A d L M k) :
    intDescCotToGermStep A d L eq M k (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (intDescCotToGermLDual A d L eq M k (QuotientAddGroup.mk z)) := rfl

end IntGermDual

section IntClosureStalk
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)

/-- **The integral closure of `canIntegral` in `𝒪_{D_0,0}`.** -/
def intClosureStalk : Subring (identityStalk L (arithObject A d L 0)) :=
  subringIntClosure (canIntegral A d L)

theorem canIntegral_le_intClosureStalk : canIntegral A d L ≤ intClosureStalk A d L :=
  le_subringIntClosure _

/-- `intClosureStalk` is integrally closed in `𝒪_{D_0,0}`. -/
theorem intClosureStalk_closed {s : identityStalk L (arithObject A d L 0)}
    (hs : IsIntegral (intClosureStalk A d L) s) : s ∈ intClosureStalk A d L :=
  mem_of_isIntegral_intClosure _ hs

/-- **`[p]^*`-stability of `intClosureStalk`** (from `integralStalkSubring_p_stable`). -/
theorem intClosureStalk_p_stable {s : identityStalk L (arithObject A d L 0)}
    (hs : s ∈ intClosureStalk A d L) :
    (identityStalkMap L ((𝟙 (arithObject A d L 0)) ^ p)).hom s ∈ intClosureStalk A d L :=
  subringIntClosure_map _ _ _ (fun _ hx => integralStalkSubring_p_stable L p _ _ hx) hs

/-- **`[p^k]^*`-stability of `intClosureStalk`.** -/
theorem intClosureStalk_pow_stable (k : ℕ) {s : identityStalk L (arithObject A d L 0)}
    (hs : s ∈ intClosureStalk A d L) :
    (identityStalkMap L ((𝟙 (arithObject A d L 0)) ^ (p ^ k))).hom s ∈ intClosureStalk A d L := by
  induction k with
  | zero =>
    rw [identityStalkMap_congr L (show (𝟙 (arithObject A d L 0)) ^ (p ^ 0) =
      𝟙 (arithObject A d L 0) by rw [pow_zero, pow_one]), identityStalkMap_id]
    exact hs
  | succ k ih =>
    have hcomp : ((𝟙 (arithObject A d L 0)) ^ p) ≫ ((𝟙 (arithObject A d L 0)) ^ (p ^ k)) =
        (𝟙 (arithObject A d L 0)) ^ (p ^ (k + 1)) := by
      rw [MonObj.comp_pow, Category.comp_id, ← pow_mul, mul_comm, ← pow_succ]
    rw [← identityStalkMap_congr L hcomp, identityStalkMap_comp, CommRingCat.comp_apply]
    exact intClosureStalk_p_stable A d L ih

/-- **Chart maps factor through `canMap`**: `chartMap N n = chartMap N 0 ≫ canMap n`. -/
theorem chartMap_canMap (U : QBox A) (N n : ℕ) :
    chartMap A d L U N n = chartMap A d L U N 0 ≫ (canMap A d L eq n).left := by
  induction n with
  | zero => rw [canMap_zero, Over.id_left, Category.comp_id]
  | succ n ih =>
    rw [chartMap_step, ih, Category.assoc, ← Over.comp_left, canMap_step]

end IntClosureStalk

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
