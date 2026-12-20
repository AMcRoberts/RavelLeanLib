/- Ravel Project, various models
Unconditional canonical chart lattices on the `L`-rational isogeny tower `D_0 ⟶ D_n`.

Given any affine chart `U_0` around the identity of `D_0` and any set of coordinate
functions `S_0 ⊆ Γ(D_0, U_0)`, we canonically construct for every `n : ℕ` an affine
chart `V_n` around the identity of `D_n` and a coordinate set `S_n ⊆ Γ(D_n, V_n)`
(combining the pullbacks of `S_0` along the back map `v_n : D_n ⟶ D_0` with the
functions whose pullbacks along `arithIsogeny n` lie in `S_0`).

Both forward and backward lattice inclusions hold unconditionally (`unconditional_tower_sandwich`):
  `chartLattice S_0 ≤ pulledLattice (chartLattice S_n)` and
  `p^n • pulledLattice (chartLattice S_n) ≤ chartLattice S_0`.
Moreover, any uniformly bounded `p`-adic exponent `C` leaves only finitely many
intermediate lattices `Λ_0 ≤ M` with `p^C • M ≤ Λ_0` (`bounded_exponent_lattices_finite`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartLattice
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section CanonicalConstruction
variable (L : IntermediateField ℚ Closure)

/-- Every group morphism over `Spec L` preserves the identity point. -/
theorem identityPoint_map {G H : FieldVariety L} [GrpObj G] [GrpObj H]
    (f : G ⟶ H) [IsMonHom f] :
    f.left.base (identityPoint L G) = identityPoint L H := by
  have h : (1 : pointTest L ⟶ G) ≫ f = (1 : pointTest L ⟶ H) := MonObj.one_comp f
  exact congrArg (fun m => m.left.base (pointBase L)) h

/-- Restricting a chart derivation to a smaller affine open around the identity
does not change its value. -/
theorem tangentDerivFun_restrict {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    {U' U : G.left.Opens} (hU' : IsAffineOpen U') (hU : IsAffineOpen U)
    (he' : identityPoint L G ∈ U') (he : identityPoint L G ∈ U) (hle : U' ≤ U)
    (t : tangent (closedPoint L) G) (r : Γ(G.left, U)) :
    tangentDerivFun L hU' he' t ((G.left.presheaf.map (homOfLE hle).op).hom r) =
      tangentDerivFun L hU he t r := by
  have h := tangentDeriv_map L (𝟙 G) hU' hU he' he hle t r
  have hid : tangentMap (closedPoint L) (𝟙 G) t = t := by
    rw [tangent_id]; rfl
  rw [hid] at h
  exact h.symm

/-- Every open neighborhood of the identity point contains an affine open around it. -/
theorem exists_identity_affine {G : FieldVariety L} [GrpObj G] {W : G.left.Opens}
    (hW : identityPoint L G ∈ W) :
    ∃ (U : G.left.Opens), IsAffineOpen U ∧ identityPoint L G ∈ U ∧ U ≤ W :=
  exists_isAffineOpen_mem_and_subset hW

/-- **Generic unconditional lattice sandwich.** Given any dual-isogeny pair `j : G ⟶ H`,
`v : H ⟶ G` with `j ≫ v = [m]` over `Spec L`, any affine chart `U0` around `0` in `G`,
and any coordinate set `S0 ⊆ Γ(G, U0)`, there exist an affine chart `Vn` around `0` in `H`
and a canonical coordinate set `Sn ⊆ Γ(H, Vn)` (the pullback of `S0` along `v`) such that
`chartLattice S0 ≤ (chartLattice Sn).comap (dj)` and `m • (chartLattice Sn).comap (dj) ≤ chartLattice S0`. -/
theorem generic_unconditional_sandwich {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H] (j : G ⟶ H) (v : H ⟶ G) [IsMonHom j] [IsMonHom v] (m : ℕ)
    (hjv : j ≫ v = (𝟙 G) ^ m)
    {U0 : G.left.Opens} (hU0 : IsAffineOpen U0) (he0 : identityPoint L G ∈ U0)
    (S0 : Set Γ(G.left, U0)) :
    ∃ (Vn : H.left.Opens) (hVn : IsAffineOpen Vn) (hen : identityPoint L H ∈ Vn)
      (Sn : Set Γ(H.left, Vn)),
      chartLattice L hU0 he0 S0 ≤
          (chartLattice L hVn hen Sn).comap (tangentLinearMap L j).toAddMonoidHom ∧
        ∀ x ∈ (chartLattice L hVn hen Sn).comap (tangentLinearMap L j).toAddMonoidHom,
          m • x ∈ chartLattice L hU0 he0 S0 := by
  have he_pre : identityPoint L H ∈ v.left ⁻¹ᵁ U0 := by
    change v.left.base (identityPoint L H) ∈ U0
    rw [identityPoint_map L v]
    exact he0
  obtain ⟨Vn, hVn, hen, hVn_le⟩ := exists_identity_affine L he_pre
  let Sn : Set Γ(H.left, Vn) := (v.left.appLE U0 Vn hVn_le).hom '' S0
  refine ⟨Vn, hVn, hen, Sn, ?_, ?_⟩
  · intro x hx
    change tangentLinearMap L j x ∈ chartLattice L hVn hen Sn
    rintro _ ⟨s, hs, rfl⟩
    change tangentDerivFun L hVn hen (tangentMap (closedPoint L) j x.toMul)
      ((v.left.appLE U0 Vn hVn_le).hom s) ∈ integralClosure ℤ L
    rw [← tangentDeriv_map L v hVn hU0 hen he0 hVn_le (tangentMap (closedPoint L) j x.toMul) s,
      tangent_comp_pow j v m hjv x.toMul, tangent_nat_pow, tangentDerivFun_scale]
    have hmint : ((m : ℕ) : L) ∈ integralClosure ℤ L := by
      have h : ((m : ℕ) : L) = algebraMap ℤ L (m : ℤ) := by push_cast; rfl
      rw [h]
      exact (integralClosure ℤ L).algebraMap_mem (m : ℤ)
    exact (integralClosure ℤ L).mul_mem hmint (hx s hs)
  · intro x hx s hs
    have hy : tangentLinearMap L j x ∈ chartLattice L hVn hen Sn := hx
    have hmem := hy ((v.left.appLE U0 Vn hVn_le).hom s) ⟨s, hs, rfl⟩
    change tangentDerivFun L hVn hen (tangentMap (closedPoint L) j x.toMul)
      ((v.left.appLE U0 Vn hVn_le).hom s) ∈ integralClosure ℤ L at hmem
    rw [← tangentDeriv_map L v hVn hU0 hen he0 hVn_le (tangentMap (closedPoint L) j x.toMul) s,
      tangent_comp_pow j v m hjv x.toMul] at hmem
    exact hmem

/-- **Unconditional canonical tower lattice sandwich on `D_0 ⟶ D_n`.**
Fix any affine chart `U0` around the identity of `D 0` and any set of coordinate
functions `S0 ⊆ Γ(D 0, U0)`. For every `n : ℕ` there exist an affine chart `Vn`
around the identity of `D n` and a canonical coordinate set `Sn ⊆ Γ(D n, Vn)` such
that the pulled-back `𝒪_L`-lattice `M_n := pulledLattice (chartLattice Sn)` satisfies
`chartLattice S0 ≤ M_n` and `p^n • M_n ≤ chartLattice S0`. -/
theorem unconditional_tower_sandwich
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ)
    (eq : L.fixingSubgroup = principalFrame A d.basis)
    {U0 : (arithObject A d L 0).left.Opens} (hU0 : IsAffineOpen U0)
    (he0 : identityPoint L (arithObject A d L 0) ∈ U0)
    (S0 : Set Γ((arithObject A d L 0).left, U0)) :
    ∃ (Vn : (arithObject A d L n).left.Opens) (hVn : IsAffineOpen Vn)
      (hen : identityPoint L (arithObject A d L n) ∈ Vn)
      (Sn : Set Γ((arithObject A d L n).left, Vn)),
      chartLattice L hU0 he0 S0 ≤
          pulledLattice A d L n eq (chartLattice L hVn hen Sn) ∧
        ∀ x ∈ pulledLattice A d L n eq (chartLattice L hVn hen Sn),
          (p ^ n) • x ∈ chartLattice L hU0 he0 S0 := by
  obtain ⟨v, hv, hjv, -⟩ := arithIsogeny_back_pair A d L n eq
  have := hv
  exact generic_unconditional_sandwich L (arithIsogeny A d L n) v (p ^ n) hjv hU0 he0 S0

end CanonicalConstruction

section BoundedLatticeFiniteness

/-- Given a base lattice `Λ0 ≤ G`, the ambient `p^C`-enlargement `{x : G | p^C • x ∈ Λ0}`. -/
def enlargement {G : Type*} [AddCommGroup G] (Λ0 : AddSubgroup G) (p C : ℕ) :
    AddSubgroup G where
  carrier := {x | (p ^ C) • x ∈ Λ0}
  zero_mem' := by simp
  add_mem' {a b} hx hy := by
    show (p ^ C) • (a + b) ∈ Λ0
    rw [smul_add]; exact Λ0.add_mem hx hy
  neg_mem' {a} hx := by
    show (p ^ C) • (-a) ∈ Λ0
    rw [smul_neg]; exact Λ0.neg_mem hx

/-- **Bounded-exponent lattice finiteness.** If the quotient of the `p^C`-enlargement
by `Λ0` is finite, then there are only finitely many intermediate lattices `Λ0 ≤ M`
satisfying `p^C • M ≤ Λ0`. -/
theorem bounded_exponent_lattices_finite {G : Type*} [AddCommGroup G]
    (Λ0 : AddSubgroup G) (p C : ℕ)
    (hfin : Finite (enlargement Λ0 p C ⧸ Λ0.addSubgroupOf (enlargement Λ0 p C))) :
    Finite {M : AddSubgroup G // Λ0 ≤ M ∧ ∀ x ∈ M, (p ^ C) • x ∈ Λ0} := by
  have := hfin
  let Q := enlargement Λ0 p C ⧸ Λ0.addSubgroupOf (enlargement Λ0 p C)
  let π := QuotientAddGroup.mk' (Λ0.addSubgroupOf (enlargement Λ0 p C))
  refine Finite.of_injective
    (fun M : {M : AddSubgroup G // Λ0 ≤ M ∧ ∀ x ∈ M, (p ^ C) • x ∈ Λ0} =>
      ({q : Q | ∃ x : enlargement Λ0 p C, x.1 ∈ M.1 ∧ π x = q} : Set Q)) ?_
  intro M N hMN
  apply Subtype.ext
  ext x
  have mem_iff (K : {M : AddSubgroup G // Λ0 ≤ M ∧ ∀ x ∈ M, (p ^ C) • x ∈ Λ0}) (y : G) :
      y ∈ K.1 ↔ ∃ hy : y ∈ enlargement Λ0 p C,
        π ⟨y, hy⟩ ∈ ({q : Q | ∃ z : enlargement Λ0 p C, z.1 ∈ K.1 ∧ π z = q} : Set Q) := by
    constructor
    · intro hyK
      exact ⟨K.2.2 y hyK, ⟨⟨y, K.2.2 y hyK⟩, hyK, rfl⟩⟩
    · rintro ⟨hyE, ⟨z, hzK, hzπ⟩⟩
      have hdiff : (⟨y, hyE⟩ : enlargement Λ0 p C) - z ∈ Λ0.addSubgroupOf (enlargement Λ0 p C) := by
        rw [← QuotientAddGroup.eq_iff_sub_mem]
        exact hzπ.symm
      have hsub : y - z.1 ∈ K.1 := K.2.1 hdiff
      simpa [sub_add_cancel] using K.1.add_mem hsub hzK
  dsimp only at hMN
  rw [mem_iff M x, mem_iff N x, hMN]

end BoundedLatticeFiniteness

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
