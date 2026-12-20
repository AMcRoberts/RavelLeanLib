/- Ravel Project, various models
Full-rank property of the canonical `K_n`-invariant stalk lattices `M_n ⊂ T_0(D_0)`
and exact identification of the step-duality sum `d_n + d_n^∨ = finrank_L(T_0(D_0)) * [L : ℚ]`.

1. **Clearing denominators (`exists_nat_smul_mem_integralClosure`)**:
   In any `NumberField L`, every element `a : L` has a nonzero natural multiple `m • a`
   in `integralClosure ℤ L`.
2. **Full-rank spanning of `chartLattice` (`exists_nat_smul_mem_chartLattice`)**:
   For any finite set `S : Finset Γ(G, U₀)` on `G : FieldVariety L`, every tangent vector
   `v ∈ T_0(G)` has a nonzero natural multiple `m • v ∈ chartLattice L hU₀ he₀ S`.
3. **Exact `p`-reduction rank of a full-rank `ℤ`-lattice (`fullRank_lattice_mod_p_card`)**:
   If `V` is a finite-dimensional `ℚ`-vector space and `Λ : AddSubgroup V` is a finitely
   generated `ℤ`-module spanning `V` over `ℚ`, then `Λ` is a free `ℤ`-module of rank
   `Module.finrank ℚ V` and `Nat.card (Λ ⧸ p • Λ) = p ^ (Module.finrank ℚ V)`.
4. **Exact tower rank duality (`fullRank_invariantStalkSubring_tower`)**:
   On `D_n = arithObject A d L n` over `[NumberField L]`, the canonical `K_n`-invariant
   stalk-subring lattices `M_0 ≤ M_1 ≤ …` are full-rank `ℤ`-lattices in `T_0(D_0)` with
   exact step-exponent duality `d_n + d_n^∨ = Module.finrank L (T_0(D_0)) * Module.finrank ℚ L`
   for every `n : ℕ`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InvariantStalkRing
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section FullRankLattice

/-- In a `NumberField L`, every element `a : L` has a nonzero natural multiple in `𝒪_L`. -/
theorem exists_nat_smul_mem_integralClosure (L : Type*) [Field L] [NumberField L] (a : L) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : L) * a ∈ integralClosure ℤ L := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  obtain ⟨⟨z, hz⟩, hza⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) a hint
  have hzne : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  refine ⟨z.natAbs, Int.natAbs_ne_zero.mpr hzne, ?_⟩
  change IsIntegral ℤ ((z.natAbs : L) * a)
  rcases Int.natAbs_eq z with h | h
  · have hcast : (z.natAbs : L) = (z : L) := by
      rw [← Int.cast_natCast (R := L)]
      exact congrArg (Int.cast : ℤ → L) h.symm
    rw [hcast]
    simpa [Algebra.smul_def] using hza
  · have hneg : (z.natAbs : ℤ) = -z := by omega
    have hcast : (z.natAbs : L) = -(z : L) := by
      rw [← Int.cast_natCast (R := L), hneg, Int.cast_neg]
    rw [hcast, neg_mul]
    exact IsIntegral.neg (by simpa [Algebra.smul_def] using hza)

/-- For any finite set `S : Finset Γ(G, U₀)`, every tangent vector `v ∈ T_0(G)` has a
nonzero natural multiple in `chartLattice L hU₀ he₀ S`. -/
theorem exists_nat_smul_mem_chartLattice (L : IntermediateField ℚ Closure) [NumberField L]
    {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    {U₀ : G.left.Opens} (hU₀ : IsAffineOpen U₀) (he₀ : identityPoint L G ∈ U₀)
    (S : Finset Γ(G.left, U₀)) :
    letI := tangentModule L (G := G)
    ∀ v : Additive (tangent (closedPoint L) G),
      ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ chartLattice L hU₀ he₀ (S : Set Γ(G.left, U₀)) := by
  let := tangentModule L (G := G)
  intro v
  choose denom hne hmem using fun r : S =>
    exists_nat_smul_mem_integralClosure L (tangentDeriv L hU₀ he₀ v r.1)
  let N : ℕ := ∏ r : S, denom r
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hne r
  refine ⟨N, hN, fun r hr => ?_⟩
  have hdvd : denom ⟨r, hr⟩ ∣ N :=
    Finset.dvd_prod_of_mem denom (Finset.mem_univ (⟨r, hr⟩ : S))
  obtain ⟨q, hq⟩ := hdvd
  change tangentDeriv L hU₀ he₀ (N • v) r ∈ integralClosure ℤ L
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  rw [hq, Nat.cast_mul, mul_comm (denom ⟨r, hr⟩ : L), mul_assoc]
  exact mul_mem (natCast_mem (integralClosure ℤ L) q) (hmem ⟨r, hr⟩)

/-- **Exact `p`-reduction cardinality of a full-rank finitely generated `ℤ`-lattice in a
finite-dimensional `ℚ`-vector space.** -/
theorem fullRank_lattice_mod_p_card {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {p : ℕ} [Fact p.Prime] (Λ : AddSubgroup V) [Module.Finite ℤ Λ]
    (hspan : ∀ v : V, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ Λ) :
    Finite (Λ ⧸ (smulSubgroup p Λ).addSubgroupOf Λ) ∧
    Nat.card (Λ ⧸ (smulSubgroup p Λ).addSubgroupOf Λ) = p ^ (Module.finrank ℚ V) := by
  -- `Λ` is a finitely generated torsion-free `ℤ`-module, hence free of finite rank `d`.
  have htf : Module.IsTorsionFree ℤ Λ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {c} {x} hcx => ?_
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      apply Subtype.ext
      have h1 : (c : ℚ) • x.1 = 0 := by
        rw [Int.cast_smul_eq_zsmul]
        exact congrArg Subtype.val hcx
      exact (smul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hc)
  have : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let b : Module.Basis (Fin (Module.finrank ℤ Λ)) ℤ Λ := Module.finBasis ℤ Λ
  -- The image `i ↦ (b i).1` is a `ℚ`-basis of `V`, so `finrank ℤ Λ = finrank ℚ V`!
  have hlin : LinearIndependent ℚ (fun i => (b i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let N : ℕ := ∏ i, (g i).den
    have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (g i).pos.ne'
    let c : Fin (Module.finrank ℤ Λ) → ℤ := fun i => (g i).num * (N / (g i).den : ℕ)
    have hcg : ∀ i, (c i : ℚ) = (N : ℚ) * g i := by
      intro i
      have hdvd : (g i).den ∣ N := Finset.dvd_prod_of_mem (fun j => (g j).den) (Finset.mem_univ i)
      dsimp only [c]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (g i).pos.ne')]
      conv_rhs => rw [← Rat.num_div_den (g i)]
      ring
    have hsumZ : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      have h1 : ∑ i, (c i • b i : Λ).1 = (N : ℚ) • ∑ i, g i • (b i).1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change c i • (b i).1 = (N : ℚ) • (g i • (b i).1)
        rw [← Int.cast_smul_eq_zsmul ℚ, hcg i, mul_smul]
      rw [h1, hg, smul_zero]
    have hc0 : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) c hsumZ
    intro i
    have h1 : (N : ℚ) * g i = 0 := by rw [← hcg i, hc0 i, Int.cast_zero]
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hN)
  have hsp : Submodule.span ℚ (Set.range (fun i => (b i).1)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    obtain ⟨m, hm, hmv⟩ := hspan v
    have hmv_span : m • v ∈ Submodule.span ℚ (Set.range (fun i => (b i).1)) := by
      have hrep : (⟨m • v, hmv⟩ : Λ) = ∑ i, b.repr ⟨m • v, hmv⟩ i • b i :=
        (b.sum_repr ⟨m • v, hmv⟩).symm
      have hval : m • v = ∑ i, b.repr ⟨m • v, hmv⟩ i • (b i).1 := by
        have h1 := congrArg Subtype.val hrep
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        exact h1
      rw [hval]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hq : v = ((m : ℚ)⁻¹) • (m • v) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]
    rw [hq]
    exact Submodule.smul_mem _ _ hmv_span
  let bQ : Module.Basis (Fin (Module.finrank ℤ Λ)) ℚ V := Module.Basis.mk hlin hsp.ge
  have hrank : Module.finrank ℤ Λ = Module.finrank ℚ V := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_fin]
  let φ : Λ →+ (Fin (Module.finrank ℤ Λ) → ZMod p) :=
    { toFun := fun x i => (b.repr x i : ZMod p)
      map_zero' := funext fun i => by simp
      map_add' := fun x y => funext fun i => by simp }
  have hφ_surj : Function.Surjective φ := by
    intro f
    refine ⟨∑ i, ((f i).val : ℤ) • b i, funext fun j => ?_⟩
    change (b.repr (∑ i, ((f i).val : ℤ) • b i) j : ZMod p) = f j
    rw [map_sum, Finsupp.finsetSum_apply]
    simp [b.repr_self, Finsupp.single_apply]
  have hφ_ker : φ.ker = (smulSubgroup p Λ).addSubgroupOf Λ := by
    ext x
    constructor
    · intro hx
      have hdvd : ∀ i, (p : ℤ) ∣ b.repr x i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun hx i)
      choose c hc using hdvd
      refine ⟨∑ i, c i • (b i).1, ?_, ?_⟩
      · exact AddSubgroup.sum_mem Λ fun i _ => Λ.zsmul_mem (b i).2 (c i)
      · have hrep : x.1 = ∑ i, b.repr x i • (b i).1 := by
          have h1 := congrArg Subtype.val (b.sum_repr x).symm
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          exact h1
        change p • ∑ i, c i • (b i).1 = x.1
        rw [hrep, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i, mul_smul, natCast_zsmul]
    · rintro ⟨y, hy, hyx⟩
      funext i
      have hx : x = p • (⟨y, hy⟩ : Λ) := Subtype.ext hyx.symm
      rw [hx, map_nsmul]
      change (p • φ ⟨y, hy⟩) i = 0
      simp
  let e : (Λ ⧸ (smulSubgroup p Λ).addSubgroupOf Λ) ≃+ (Fin (Module.finrank ℤ Λ) → ZMod p) :=
    (QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hfin : Finite (Λ ⧸ (smulSubgroup p Λ).addSubgroupOf Λ) :=
    Finite.of_equiv _ e.symm.toEquiv
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin, hrank]

end FullRankLattice

section FullRankTower
attribute [local instance] tangentModule

/-- **Generic full-rank `K_n`-invariant stalk-subring lattice tower.** -/
theorem generic_fullRank_tower (L : IntermediateField ℚ Closure) [NumberField L]
    {p : ℕ} [Fact p.Prime]
    (D : ℕ → FieldVariety L) [∀ n, GrpObj (D n)] [∀ n, IsCommMonObj (D n)]
    [Module.Finite L (Additive (tangent (closedPoint L) (D 0)))]
    (f : ∀ n, D 0 ⟶ D n) [∀ n, IsMonHom (f n)]
    (step : ∀ n, D n ⟶ D (n + 1)) [∀ n, IsMonHom (step n)]
    (hstep_fac : ∀ n, f n ≫ step n = f (n + 1))
    (h0_iso : ∃ v0 : D 0 ⟶ D 0, IsMonHom v0 ∧ f 0 ≫ v0 = 𝟙 (D 0))
    (hback : ∀ n, ∃ vn : D (n + 1) ⟶ D n, IsMonHom vn ∧ step n ≫ vn = (𝟙 (D n)) ^ p)
    {U₀ : (D 0).left.Opens} (hU₀ : IsAffineOpen U₀) (he₀ : identityPoint L (D 0) ∈ U₀)
    (S : Finset Γ((D 0).left, U₀))
    (hgen : @Algebra.adjoin L Γ((D 0).left, U₀) _ _ (chartBaseMap L U₀).toAlgebra
      (S : Set Γ((D 0).left, U₀)) = ⊤) :
    ∃ (R_ring : ∀ n, Subring (identityStalk L (D n)))
      (M : ℕ → AddSubgroup (Additive (tangent (closedPoint L) (D 0)))),
      (∀ n, R_ring n = towerRing L p D f he₀ S n ∧
        M n = (stalkLattice L (D n) (R_ring n : Set (identityStalk L (D n)))).comap
          (tangentLinearMap L (f n)).toAddMonoidHom) ∧
      (∀ n, M n ≤ M (n + 1)) ∧
      (∀ n, smulSubgroup p (M (n + 1)) ≤ M n) ∧
      (∀ n, ∀ v : Additive (tangent (closedPoint L) (D 0)), ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M n) ∧
      (∀ n,
        Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) ∧
        Finite (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) ∧
        ∃ d_n d_nDual : ℕ,
          Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d_n ∧
          Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) = p ^ d_nDual ∧
          d_n + d_nDual =
            Module.finrank L (Additive (tangent (closedPoint L) (D 0))) * Module.finrank ℚ L) := by
  let R₀ : Subring (identityStalk L (D 0)) := integralStalkSubring L p he₀ S
  let R_ring (n : ℕ) : Subring (identityStalk L (D n)) :=
    R₀.comap (identityStalkMap L (f n)).hom
  let M (n : ℕ) : AddSubgroup (Additive (tangent (closedPoint L) (D 0))) :=
    (stalkLattice L (D n) (R_ring n : Set (identityStalk L (D n)))).comap
      (tangentLinearMap L (f n)).toAddMonoidHom
  have hM0 : M 0 = chartLattice L hU₀ he₀ (S : Set Γ((D 0).left, U₀)) := by
    rw [← integralStalkSubring_lattice_eq L p hU₀ he₀ S]
    obtain ⟨v0, hv0_hom, h0v⟩ := h0_iso
    have := hv0_hom
    have hcomp0 : identityStalkMap L v0 ≫ identityStalkMap L (f 0) = 𝟙 (identityStalk L (D 0)) := by
      rw [← identityStalkMap_comp, identityStalkMap_congr L h0v, identityStalkMap_id]
    ext x
    constructor
    · intro hx s0 hs0
      let s : identityStalk L (D 0) := (identityStalkMap L v0).hom s0
      have heq : (identityStalkMap L (f 0)).hom s = s0 :=
        congrArg (fun u => u.hom s0) hcomp0
      have hs : s ∈ R_ring 0 := by
        change (identityStalkMap L (f 0)).hom s ∈ R₀
        rwa [heq]
      have hmem := hx s hs
      change stalkDeriv L (D 0) (tangentLinearMap L (f 0) x) s ∈ integralClosure ℤ L at hmem
      rw [← stalkDeriv_map, heq] at hmem
      exact hmem
    · intro hx s hs
      change stalkDeriv L (D 0) (tangentLinearMap L (f 0) x) s ∈ integralClosure ℤ L
      rw [← stalkDeriv_map]
      exact hx _ hs
  have hmono : ∀ n, M n ≤ M (n + 1) := by
    intro n x hx s hs
    let s' : identityStalk L (D n) := (identityStalkMap L (step n)).hom s
    have hcomp_s : identityStalkMap L (step n) ≫ identityStalkMap L (f n) =
        identityStalkMap L (f (n + 1)) := by
      rw [← identityStalkMap_comp, identityStalkMap_congr L (hstep_fac n)]
    have hs' : s' ∈ R_ring n := by
      have heq : (identityStalkMap L (f n)).hom s' = (identityStalkMap L (f (n + 1))).hom s :=
        congrArg (fun u => u.hom s) hcomp_s
      change (identityStalkMap L (f n)).hom s' ∈ R₀
      rwa [heq]
    have hmem := hx s' hs'
    change stalkDeriv L (D n) (tangentLinearMap L (f n) x)
      ((identityStalkMap L (step n)).hom s) ∈ integralClosure ℤ L at hmem
    rw [stalkDeriv_map] at hmem
    have hcomp : tangentLinearMap L (step n) (tangentLinearMap L (f n) x) =
        tangentLinearMap L (f (n + 1)) x := by
      apply Additive.toMul.injective
      change ((tangentMap (closedPoint L) (step n)).comp (tangentMap (closedPoint L) (f n))) x.toMul =
        tangentMap (closedPoint L) (f (n + 1)) x.toMul
      rw [← tangent_comp, tangentMap_congr L (hstep_fac n)]
    rwa [hcomp] at hmem
  have hstep : ∀ n, smulSubgroup p (M (n + 1)) ≤ M n := by
    intro n y hy s hs
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨vn, hvn_hom, hsv⟩ := hback n
    have := hvn_hom
    let s' : identityStalk L (D (n + 1)) := (identityStalkMap L vn).hom s
    have hcomm : f (n + 1) ≫ vn = ((𝟙 (D 0)) ^ p) ≫ f n := by
      rw [← hstep_fac n, Category.assoc, hsv, MonObj.comp_pow, MonObj.pow_comp,
        Category.comp_id, Category.id_comp]
    have hcomp_s : identityStalkMap L vn ≫ identityStalkMap L (f (n + 1)) =
        identityStalkMap L (f n) ≫ identityStalkMap L ((𝟙 (D 0)) ^ p) := by
      rw [← identityStalkMap_comp, identityStalkMap_congr L hcomm, identityStalkMap_comp]
    have hs' : s' ∈ R_ring (n + 1) := by
      have heq : (identityStalkMap L (f (n + 1))).hom s' =
          (identityStalkMap L ((𝟙 (D 0)) ^ p)).hom ((identityStalkMap L (f n)).hom s) :=
        congrArg (fun u => u.hom s) hcomp_s
      change (identityStalkMap L (f (n + 1))).hom s' ∈ R₀
      rw [heq]
      exact integralStalkSubring_p_stable L p he₀ S hs
    have hmem := hx s' hs'
    change stalkDeriv L (D (n + 1)) (tangentLinearMap L (f (n + 1)) x)
      ((identityStalkMap L vn).hom s) ∈ integralClosure ℤ L at hmem
    rw [stalkDeriv_map] at hmem
    have hcomp : tangentLinearMap L vn (tangentLinearMap L (f (n + 1)) x) =
        tangentLinearMap L (f n) (p • x) := by
      rw [map_nsmul]
      apply Additive.toMul.injective
      change ((tangentMap (closedPoint L) vn).comp (tangentMap (closedPoint L) (f (n + 1)))) x.toMul =
        (tangentMap (closedPoint L) (f n) x.toMul) ^ p
      rw [← tangent_comp, tangentMap_congr L hcomm, tangent_comp]
      change tangentMap (closedPoint L) (f n) (tangentMap (closedPoint L) ((𝟙 (D 0)) ^ p) x.toMul) = _
      rw [tangentMap_id_pow L p x.toMul, map_pow]
    change stalkDeriv L (D n) (tangentLinearMap L (f n) (p • x)) s ∈ integralClosure ℤ L
    rwa [hcomp] at hmem
  have hM0_span : ∀ v : Additive (tangent (closedPoint L) (D 0)), ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M 0 := by
    rw [hM0]
    exact exists_nat_smul_mem_chartLattice L hU₀ he₀ S
  have hM_span : ∀ n, ∀ v : Additive (tangent (closedPoint L) (D 0)), ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M n := by
    intro n v
    obtain ⟨m, hm, hmv⟩ := hM0_span v
    have h0n : M 0 ≤ M n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact ih.trans (hmono n)
    exact ⟨m, hm, h0n hmv⟩
  have hfg0 : Module.Finite ℤ (M 0) := by
    rw [hM0]
    exact chartLattice_fg L hU₀ he₀ S hgen (S : Set Γ((D 0).left, U₀)) subset_rfl
  let : Module ℚ (Additive (tangent (closedPoint L) (D 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (D 0))) (algebraMap ℚ L)
  have : IsScalarTower ℚ L (Additive (tangent (closedPoint L) (D 0))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite ℚ L := inferInstance
  have : Module.Finite ℚ (Additive (tangent (closedPoint L) (D 0))) :=
    Module.Finite.trans L (Additive (tangent (closedPoint L) (D 0)))
  obtain ⟨hfin0, hcard0⟩ := fullRank_lattice_mod_p_card (p := p) (M 0) hM0_span
  have hfinrank : Module.finrank ℚ (Additive (tangent (closedPoint L) (D 0))) =
      Module.finrank L (Additive (tangent (closedPoint L) (D 0))) * Module.finrank ℚ L := by
    rw [mul_comm]
    exact (Module.finrank_mul_finrank ℚ L (Additive (tangent (closedPoint L) (D 0)))).symm
  rw [hfinrank] at hcard0
  have htf : ∀ x : Additive (tangent (closedPoint L) (D 0)), p • x = 0 → x = 0 := by
    intro x hx
    have h0 : (p : L) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    have hne : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (smul_eq_zero.mp h0).resolve_left hne
  exact ⟨R_ring, M, fun _ => ⟨rfl, rfl⟩, hmono, hstep, hM_span,
    chain_step_exp_balance htf M hmono hstep _ hcard0⟩

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L]

/-- **Unconditional full-rank `K_n`-invariant stalk-subring lattice tower on `D_n = arithObject A d L n`.** -/
theorem fullRank_invariantStalkSubring_tower
    (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ (R_ring : ∀ n, Subring (identityStalk L (arithObject A d L n)))
      (M : ℕ → AddSubgroup (Additive (isogenyTangent L A d 0))),
      (∀ n, M n = (stalkLattice L (arithObject A d L n)
        (R_ring n : Set (identityStalk L (arithObject A d L n)))).comap
        (tangentLinearMap L (arithIsogeny A d L n)).toAddMonoidHom) ∧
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
  obtain ⟨U₀, hU₀, he₀, S, hgen⟩ := exists_tower_generating_chart A d L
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
  obtain ⟨R_ring, M, hM, rest⟩ := generic_fullRank_tower L (arithObject A d L) (arithIsogeny A d L)
    (stepIsogeny A d L) (arithIsogeny_step A d L) h0_iso hback hU₀ he₀ S hgen
  exact ⟨R_ring, M, fun n => (hM n).2, rest⟩

end FullRankTower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
