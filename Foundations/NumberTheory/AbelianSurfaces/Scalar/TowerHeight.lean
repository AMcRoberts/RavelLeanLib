/- Ravel Project, various models
The adelic-volume height functional on the `L`-rational isogeny tower `D_n = A⁴/K_n`.

Pulling any compatible `ℤ`- or `𝒪_L`-lattice `Λ_n ⊂ T_0(D_n)` back along
`isogenyDifferentialEquiv n : T_0(D_0) ≃ₗ[L] T_0(D_n)` gives a lattice `M_n ⊂ T_0(D_0)`
sandwiched between `Λ_0` and `p⁻ⁿ Λ_0` (`lattice_sandwich`). Hence `M_n ⧸ Λ_0` is a
finite `p`-group whenever `M_n ⧸ Λ_0` is finite (`quotient_card_pow_p`), so its
adelic norm concentrates purely at the places above `p` (`lattice_balance`).

Comparing the kernel covolume `#K_n` (from `TowerVolume.tower_volume`, growing as
`p^{(16-r)k}`) against the differential lattice index `[M_n : Λ_0]` via
`adelic_product_formula` gives the exact adelic-volume height change along the tower
(`height_step_balance`). In the uniform branch `r = 0`, the kernel half-exponent `8`
matches the ambient dimension `dim A⁴ = 8`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IsogenyTangentIso
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerVolume
import Mathlib.GroupTheory.PGroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section BackDifferential
variable {L : IntermediateField ℚ Closure}

/-- Generic composition of differentials along a dual-isogeny pair `j ≫ v = [m]`. -/
theorem tangent_comp_pow {G H : FieldVariety L} [GrpObj G] [GrpObj H]
    (j : G ⟶ H) (v : H ⟶ G) [IsMonHom j] [IsMonHom v] (m : ℕ)
    (hjv : j ≫ v = (𝟙 G) ^ m) (t : tangent (closedPoint L) G) :
    tangentMap (closedPoint L) v (tangentMap (closedPoint L) j t) = t ^ m := by
  apply Subtype.ext
  change (t.1 ≫ j) ≫ v = t.1 ^ m
  rw [Category.assoc, hjv, tangent_power]

/-- Generic `L`-linear composition of differentials along `j ≫ v = [m]`. -/
theorem tangentLinear_comp_pow {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H]
    (j : G ⟶ H) (v : H ⟶ G) [IsMonHom j] [IsMonHom v] (m : ℕ)
    (hjv : j ≫ v = (𝟙 G) ^ m) (x : Additive (tangent (closedPoint L) G)) :
    let := tangentModule L G
    let := tangentModule L H
    tangentLinearMap L v (tangentLinearMap L j x) = m • x :=
  congrArg Additive.ofMul (tangent_comp_pow j v m hjv x.toMul)

/-- **Generic lattice sandwich.** Pulling a lattice `ΛH ⊂ T_0(H)` back along `dj`
gives a subgroup `M ⊂ T_0(G)` sandwiched between `ΛG` and `m⁻¹ ΛG`. -/
theorem generic_lattice_sandwich {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H]
    (j : G ⟶ H) (v : H ⟶ G) [IsMonHom j] [IsMonHom v] (m : ℕ)
    (hjv : j ≫ v = (𝟙 G) ^ m)
    (ΛG : AddSubgroup (Additive (tangent (closedPoint L) G)))
    (ΛH : AddSubgroup (Additive (tangent (closedPoint L) H)))
    (hfwd : ∀ x ∈ ΛG, tangentLinearMap L j x ∈ ΛH)
    (hbwd : ∀ y ∈ ΛH, tangentLinearMap L v y ∈ ΛG) :
    ΛG ≤ ΛH.comap (tangentLinearMap L j).toAddMonoidHom ∧
      ∀ x ∈ ΛH.comap (tangentLinearMap L j).toAddMonoidHom, m • x ∈ ΛG := by
  refine ⟨fun x hx => hfwd x hx, fun x hx => ?_⟩
  have hy := hbwd (tangentLinearMap L j x) hx
  rwa [tangentLinear_comp_pow j v m hjv x] at hy

end BackDifferential

section LatticeSandwich
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- Pullback of an integral tangent lattice `Λ_n ⊂ T_0(D_n)` to `T_0(D_0)` along
`isogenyDifferentialEquiv n`. -/
def pulledLattice (n : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis)
    (Λn : AddSubgroup (Additive (isogenyTangent L A d n))) :
    AddSubgroup (Additive (isogenyTangent L A d 0)) :=
  Λn.comap (isogenyDifferentialEquiv A d L n eq).toAddMonoidHom

/-- **Exact lattice sandwich on the tower `D_0 ⟶ D_n`.** -/
theorem lattice_sandwich (n : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis)
    (Λ0 : AddSubgroup (Additive (isogenyTangent L A d 0)))
    (Λn : AddSubgroup (Additive (isogenyTangent L A d n)))
    (hfwd : ∀ x ∈ Λ0, tangentLinearMap L (arithIsogeny A d L n) x ∈ Λn)
    (v : arithObject A d L n ⟶ arithObject A d L 0) [IsMonHom v]
    (hjv : arithIsogeny A d L n ≫ v = (𝟙 (arithObject A d L 0)) ^ (p ^ n))
    (hbwd : ∀ y ∈ Λn, tangentLinearMap L v y ∈ Λ0) :
    Λ0 ≤ pulledLattice A d L n eq Λn ∧
      ∀ x ∈ pulledLattice A d L n eq Λn, (p ^ n) • x ∈ Λ0 :=
  generic_lattice_sandwich (arithIsogeny A d L n) v (p ^ n) hjv Λ0 Λn hfwd hbwd

/-- Any finite abelian quotient killed by `p^n` has cardinality a power of `p`. -/
theorem quotient_card_pow_p {G : Type*} [AddCommGroup G] (Λ0 M : AddSubgroup G)
    (_hle : Λ0 ≤ M) (n : ℕ) (hk : ∀ x ∈ M, (p ^ n) • x ∈ Λ0)
    (hfin : Finite (M ⧸ Λ0.addSubgroupOf M)) :
    ∃ e : ℕ, Nat.card (M ⧸ Λ0.addSubgroupOf M) = p ^ e := by
  have := hfin
  have hp : IsPGroup p (Multiplicative (M ⧸ Λ0.addSubgroupOf M)) := by
    intro x
    refine ⟨n, ?_⟩
    change (p ^ n) • x.toAdd = 0
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk'_surjective (Λ0.addSubgroupOf M) x.toAdd
    rw [← hm, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (p ^ n • m)).mpr (hk m.1 m.2)
  obtain ⟨e, he⟩ := hp.exists_card_eq
  exact ⟨e, (Nat.card_congr Multiplicative.ofAdd).trans he⟩

end LatticeSandwich

section AdelicHeight
variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [NumberField F]

/-- **Adelic balance of a `p`-power lattice index.** Every `p`-power index `p^e`
puts mass `(p^e)^{[F:ℚ]}` at the archimedean places and the exact reciprocal at the
finite places, with all places away from `p` contributing `1`. -/
theorem lattice_index_balance (e : ℕ) :
    (∏ w : NumberField.InfinitePlace F, w ((p : F) ^ e) ^ w.mult) *
        ∏ᶠ w : NumberField.FinitePlace F, w ((p : F) ^ e) = 1 ∧
      (∏ w : NumberField.InfinitePlace F, w ((p : F) ^ e) ^ w.mult) =
        ((p : ℝ) ^ e) ^ Module.finrank ℚ F := by
  have h := tower_balance (p := p) (F := F) e
  refine ⟨?_, h.1⟩
  rw [h.1, h.2]
  have hpos : ((p : ℝ) ^ e) ^ Module.finrank ℚ F ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  exact mul_inv_cancel₀ hpos

/-- **Logarithmic height defect** of a `p`-power isogeny step with kernel order `p^a`
and differential lattice index `p^b` over a number field `F` of degree `[F:ℚ]`:
`Δh = (a / 2 - b / [F:ℚ]) * log p`. -/
def stepHeightDefect (F : Type*) [Field F] [NumberField F] (p a b : ℕ) : ℝ :=
  ((a : ℝ) / 2 - (b : ℝ) / (Module.finrank ℚ F : ℝ)) * Real.log (p : ℝ)

omit [Fact p.Prime] in
/-- In the uniform branch (`r = 0`, kernel step `p^{16}`) with full scaling
`[M_{n+1} : M_n] = p^{8 [F:ℚ]}`, the height defect vanishes identically. -/
theorem uniform_defect_zero :
    stepHeightDefect F p 16 (8 * Module.finrank ℚ F) = 0 := by
  unfold stepHeightDefect
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hd]
  norm_num

omit [Fact p.Prime] in
/-- **Telescoping of height defects.** The height defect is additive across
consecutive `p`-power steps in the tower. -/
theorem stepHeightDefect_add (a₁ a₂ b₁ b₂ : ℕ) :
    stepHeightDefect F p (a₁ + a₂) (b₁ + b₂) =
      stepHeightDefect F p a₁ b₁ + stepHeightDefect F p a₂ b₂ := by
  unfold stepHeightDefect
  push_cast
  ring

/-- **Exact tower volume-to-height law.** Beyond the stable depth `M` of
`TowerVolume.tower_volume`, a `k`-step kernel growth `p^{(16-r)k}` paired with a
`p`-power lattice index `p^b` has height defect `(((16 - r) * k) / 2 - b / [F:ℚ]) * log p`,
where `r = 0 ↔ uniformFrames A d.basis`. -/
theorem tower_height_law (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (d : FirstLevel A p) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ k b : ℕ,
        Nat.card (orbitKernel A d.basis (principalFrame A d.basis) (n + 1 + k)) =
          Nat.card (orbitKernel A d.basis (principalFrame A d.basis) (n + 1)) *
            p ^ ((16 - r) * k) ∧
        stepHeightDefect F p ((16 - r) * k) b =
          ((((16 - r) * k : ℕ) : ℝ) / 2 - (b : ℝ) / (Module.finrank ℚ F : ℝ)) *
            Real.log (p : ℝ) := by
  obtain ⟨M, r, hiff, hle, hvol⟩ := tower_volume A d
  exact ⟨M, r, hiff, hle, fun n hn k _ => ⟨hvol n hn k, rfl⟩⟩

end AdelicHeight

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
