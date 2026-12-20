/- Ravel Project, various models
The canonical cotangent (`ℤ`-dual) lattice tower `Ω_n := (L_n)^∨ ⊆ Hom_ℚ(T_0(D_0), ℚ)`
and its exact step-index duality with `canTowerLattice`.

Given any full-rank finitely generated `ℤ`-lattice `M ≤ V` in a finite-dimensional
`ℚ`-vector space `V`:
1. `zDualLattice M := { f : V →ₗ[ℚ] ℚ | ∀ x ∈ M, ∃ z : ℤ, f x = z }` is a full-rank
   finitely generated `ℤ`-lattice in `Module.Dual ℚ V`.
2. For `M ≤ N` with `p • N ≤ M`, the pairing `(N/M) × (M^∨/N^∨) → ZMod p`,
   `(x, f) ↦ (p · f(x) : ℤ) mod p`, is nondegenerate on both sides, giving an exact
   `ZMod p`-duality `Nat.card (M^∨ ⧸ N^∨) = Nat.card (N ⧸ M)` (`zDual_quotient_card`).
3. Instantiated on `canTowerLattice A d L eq`, the cotangent lattice tower
   `canCotangentLattice n := zDualLattice (canTowerLattice n)` satisfies:
   - `canCotangent_anti : Ω_{n+1} ≤ Ω_n`,
   - `canCotangent_p : p • Ω_n ≤ Ω_{n+1}`,
   - `canCotangent_step_card : Nat.card (Ω_n ⧸ Ω_{n+1}) = p ^ canStepExp n`,
   - `canGerms_traceDeriv_mem`: every canonical germ `s ∈ canGerms n ∩ canFilter n`
     has its trace-differential `Tr_{L/ℚ} ∘ d(f_n^* s)` in `Ω_n`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section ZDualLattice
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The `ℤ`-dual lattice `M^∨ := { f : V →ₗ[ℚ] ℚ | ∀ x ∈ M, ∃ z : ℤ, f x = z }`
inside `Module.Dual ℚ V`. -/
def zDualLattice (M : AddSubgroup V) : AddSubgroup (Module.Dual ℚ V) where
  carrier := { f | ∀ x ∈ M, ∃ z : ℤ, f x = z }
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    rintro f g hf hg x hx
    obtain ⟨a, ha⟩ := hf x hx
    obtain ⟨b, hb⟩ := hg x hx
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro f hf x hx
    obtain ⟨a, ha⟩ := hf x hx
    exact ⟨-a, by simp [ha]⟩

theorem mem_zDualLattice (M : AddSubgroup V) (f : Module.Dual ℚ V) :
    f ∈ zDualLattice M ↔ ∀ x ∈ M, ∃ z : ℤ, f x = z := Iff.rfl

theorem zDualLattice_anti {M N : AddSubgroup V} (h : M ≤ N) :
    zDualLattice N ≤ zDualLattice M :=
  fun _ hf x hx => hf x (h hx)

theorem zDualLattice_smul (p : ℕ) {M N : AddSubgroup V}
    (hp : smulSubgroup p N ≤ M) :
    smulSubgroup p (zDualLattice M) ≤ zDualLattice N := by
  rintro _ ⟨f, hf, rfl⟩ x hx
  have hpx : p • x ∈ M := hp ((mem_smulSubgroup p N _).mpr ⟨x, hx, rfl⟩)
  obtain ⟨z, hz⟩ := hf (p • x) hpx
  refine ⟨z, ?_⟩
  change (p • f) x = (z : ℚ)
  rw [LinearMap.smul_apply, ← map_nsmul]
  exact hz

private lemma subgroup_int_torsionFree (M : AddSubgroup V) : Module.IsTorsionFree ℤ M := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c x h => ?_
  have hv : (c : ℚ) • (x : V) = 0 := by
    have h1 := congrArg Subtype.val h
    change c • (x : V) = 0 at h1
    rwa [Int.cast_smul_eq_zsmul]
  rcases smul_eq_zero.mp hv with hc | hx
  · exact Or.inl (Int.cast_eq_zero.mp hc)
  · exact Or.inr (Subtype.ext hx)

private def zmodLinear {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Module (ZMod p) G₁] [Module (ZMod p) G₂]
    (φ : G₁ →+ G₂) : G₁ →ₗ[ZMod p] G₂ where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r x := by
    change φ (r • x) = r • φ x
    have hr : r = ((r.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val r).symm
    rw [hr]
    simp only [Nat.cast_smul_eq_nsmul, map_nsmul]

/-- Every finitely generated full-rank `ℤ`-lattice `M` in `V` equals its double dual:
if `f x ∈ ℤ` for all `f ∈ M^∨`, then `x ∈ M`. -/
theorem mem_of_zDual_mem (M : AddSubgroup V) [Module.Finite ℤ M]
    (hspan : ∀ v : V, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M)
    {x : V} (hx : ∀ f ∈ zDualLattice M, ∃ z : ℤ, f x = z) : x ∈ M := by
  classical
  have : Module.IsTorsionFree ℤ M := subgroup_int_torsionFree M
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ M
  let idx := Module.Free.ChooseBasisIndex ℤ M
  have : Fintype idx := Module.Free.ChooseBasisIndex.fintype ℤ M
  have hli : LinearIndependent ℚ (fun i : idx => (b i : V)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ i : idx, (c i).den
    have hD : (D : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_nz)
    let cz : idx → ℤ := fun i => (c i).num * (∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ))
    have hcz : ∀ i : idx, (cz i : ℚ) = (D : ℚ) * c i := by
      intro i
      dsimp only [cz, D]
      have hprod : (∏ j : idx, ((c j).den : ℚ)) =
          ((c i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      push_cast
      rw [hprod]
      have hden : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
      have hrat : ((c i).num : ℚ) = c i * ((c i).den : ℚ) :=
        (div_eq_iff hden).mp (Rat.num_div_den (c i))
      rw [hrat]; ring
    have hsum : ∑ i : idx, cz i • b i = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero]
      have hq : ∑ i : idx, (cz i : ℚ) • (b i : V) = 0 := by
        simp_rw [hcz, mul_smul, ← Finset.smul_sum, hc, smul_zero]
      simpa only [Int.cast_smul_eq_zsmul] using hq
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent cz hsum
    intro i
    have hi : (D : ℚ) * c i = 0 := by rw [← hcz i, h0 i, Int.cast_zero]
    exact (mul_eq_zero.mp hi).resolve_left hD
  have hsp : Submodule.span ℚ (Set.range (fun i : idx => (b i : V))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨m, hm, hmv⟩ := hspan v
    have hmv_mem : (⟨m • v, hmv⟩ : M) = ∑ i : idx, b.repr ⟨m • v, hmv⟩ i • b i :=
      (b.sum_repr ⟨m • v, hmv⟩).symm
    have hv_eq : (m : ℚ) • v = ∑ i : idx, ((b.repr ⟨m • v, hmv⟩ i : ℤ) : ℚ) • (b i : V) := by
      have h1 := congrArg Subtype.val hmv_mem
      simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] at h1
      simpa only [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul] using h1
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hv_eq' : v = (m : ℚ)⁻¹ • ∑ i : idx, ((b.repr ⟨m • v, hmv⟩ i : ℤ) : ℚ) • (b i : V) := by
      rw [← hv_eq, inv_smul_smul₀ hm']
    rw [hv_eq']
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let bQ : Module.Basis idx ℚ V := Module.Basis.mk hli hsp.ge
  have hbQ : ∀ i, bQ i = (b i : V) := fun i => by simp [bQ]
  have hdual_mem : ∀ i : idx, bQ.coord i ∈ zDualLattice M := by
    intro i y hy
    refine ⟨b.repr ⟨y, hy⟩ i, ?_⟩
    have hy_eq : y = ∑ j : idx, ((b.repr ⟨y, hy⟩ j : ℤ) : ℚ) • bQ j := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm
      simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] at h1
      simpa only [hbQ, Int.cast_smul_eq_zsmul] using h1
    conv_lhs => rw [hy_eq]
    rw [map_sum]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  choose z hz using fun i => hx (bQ.coord i) (hdual_mem i)
  have hx_eq : x = ∑ i : idx, z i • (b i : V) := by
    conv_lhs => rw [← bQ.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Module.Basis.coord_apply, hz i, hbQ, Int.cast_smul_eq_zsmul]
  rw [hx_eq]
  exact sum_mem fun i _ => zsmul_mem (b i).2 _

/-- `zDualLattice M` is finitely generated over `ℤ` and full-rank in `Module.Dual ℚ V`. -/
theorem zDualLattice_fg_and_span (M : AddSubgroup V) [Module.Finite ℤ M]
    (hspan : ∀ v : V, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M) :
    Module.Finite ℤ (zDualLattice M) ∧
      ∀ f : Module.Dual ℚ V, ∃ m : ℕ, m ≠ 0 ∧ m • f ∈ zDualLattice M := by
  classical
  have : Module.IsTorsionFree ℤ M := subgroup_int_torsionFree M
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ M
  let idx := Module.Free.ChooseBasisIndex ℤ M
  have : Fintype idx := Module.Free.ChooseBasisIndex.fintype ℤ M
  let φ : zDualLattice M →ₗ[ℤ] (idx → ℤ) :=
    { toFun := fun f i => (f.2 (b i : V) (b i).2).choose
      map_add' := fun f g => by
        funext i
        have h1 := (f.2 (b i : V) (b i).2).choose_spec
        have h2 := (g.2 (b i : V) (b i).2).choose_spec
        have h3 := ((f + g).2 (b i : V) (b i).2).choose_spec
        change f.1 (b i : V) + g.1 (b i : V) = _ at h3
        rw [h1, h2] at h3
        exact_mod_cast h3.symm
      map_smul' := fun c f => by
        funext i
        have h1 := (f.2 (b i : V) (b i).2).choose_spec
        have h3 := ((c • f).2 (b i : V) (b i).2).choose_spec
        change (c : ℚ) * f.1 (b i : V) = _ at h3
        rw [h1] at h3
        exact_mod_cast h3.symm }
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨m, hm, hmv⟩ := hspan v
    have hmv_eq : (m : ℚ) • v = ∑ i : idx, ((b.repr ⟨m • v, hmv⟩ i : ℤ) : ℚ) • (b i : V) := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨m • v, hmv⟩).symm
      simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] at h1
      simpa only [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul] using h1
    have hfg_i : ∀ i : idx, f.1 (b i : V) = g.1 (b i : V) := by
      intro i
      rw [(f.2 (b i : V) (b i).2).choose_spec, (g.2 (b i : V) (b i).2).choose_spec]
      exact congrArg (Int.cast (R := ℚ)) (congrFun hfg i)
    have hmf : (m : ℚ) * f.1 v = (m : ℚ) * g.1 v := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, hmv_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hfg_i i]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) hmf
  have hfg : Module.Finite ℤ (zDualLattice M) := by
    have : IsNoetherian ℤ (idx → ℤ) := isNoetherian_pi
    exact Module.Finite.of_injective φ hφ_inj
  refine ⟨hfg, fun f => ?_⟩
  let D : ℕ := ∏ i : idx, (f (b i : V)).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (f (b i : V)).den_nz
  refine ⟨D, hD, fun x hx => ?_⟩
  have hx_eq : x = ∑ i : idx, b.repr ⟨x, hx⟩ i • (b i : V) := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
    simpa only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] using h1
  refine ⟨∑ i : idx, b.repr ⟨x, hx⟩ i *
      ((f (b i : V)).num * ∏ j ∈ Finset.univ.erase i, ((f (b j : V)).den : ℤ)), ?_⟩
  change (D : ℚ) * f x = _
  conv_lhs => rw [hx_eq, map_sum]
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  have hprod : (D : ℚ) = ((f (b i : V)).den : ℚ) *
      ∏ j ∈ Finset.univ.erase i, ((f (b j : V)).den : ℚ) := by
    dsimp only [D]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    push_cast; rfl
  have hden : ((f (b i : V)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f (b i : V)).den_nz
  have hrat : ((f (b i : V)).num : ℚ) = f (b i : V) * ((f (b i : V)).den : ℚ) :=
    (div_eq_iff hden).mp (Rat.num_div_den (f (b i : V)))
  rw [hprod, hrat]
  ring

private lemma zmod_card_eq_of_pairing {p : ℕ} [Fact p.Prime]
    {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂]
    [Module (ZMod p) Q₁] [Module (ZMod p) Q₂] [Finite Q₁] [Finite Q₂]
    (B : Q₁ →+ (Q₂ →+ ZMod p))
    (hL : ∀ q₁, B q₁ = 0 → q₁ = 0)
    (hR : ∀ q₂, (∀ q₁, B q₁ q₂ = 0) → q₂ = 0) :
    Nat.card Q₂ = Nat.card Q₁ := by
  let Φ : Q₁ →ₗ[ZMod p] Module.Dual (ZMod p) Q₂ :=
    { toFun := fun q₁ => zmodLinear (B q₁)
      map_add' := fun a b => by
        ext q₂
        change B (a + b) q₂ = B a q₂ + B b q₂
        rw [map_add]; rfl
      map_smul' := fun r a => by
        ext q₂
        have hr : r = ((r.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val r).symm
        change B (r • a) q₂ = r • B a q₂
        rw [hr, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]; rfl }
  let Ψ : Q₂ →ₗ[ZMod p] Module.Dual (ZMod p) Q₁ := Φ.flip
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro q₁ hq₁
    refine hL q₁ ?_
    ext q₂
    exact congrArg (fun l => l q₂) hq₁
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro q₂ hq₂
    refine hR q₂ fun q₁ => ?_
    exact congrArg (fun l => l q₁) hq₂
  let := Fintype.ofFinite Q₁
  let := Fintype.ofFinite Q₂
  have h1 : Module.finrank (ZMod p) Q₁ ≤ Module.finrank (ZMod p) Q₂ := by
    calc Module.finrank (ZMod p) Q₁
        ≤ Module.finrank (ZMod p) (Module.Dual (ZMod p) Q₂) :=
          LinearMap.finrank_le_finrank_of_injective hΦ_inj
      _ = Module.finrank (ZMod p) Q₂ := Subspace.dual_finrank_eq
  have h2 : Module.finrank (ZMod p) Q₂ ≤ Module.finrank (ZMod p) Q₁ := by
    calc Module.finrank (ZMod p) Q₂
        ≤ Module.finrank (ZMod p) (Module.Dual (ZMod p) Q₁) :=
          LinearMap.finrank_le_finrank_of_injective hΨ_inj
      _ = Module.finrank (ZMod p) Q₁ := Subspace.dual_finrank_eq
  have heq : Module.finrank (ZMod p) Q₂ = Module.finrank (ZMod p) Q₁ := le_antisymm h2 h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p) (V := Q₂),
    Module.card_eq_pow_finrank (K := ZMod p) (V := Q₁), heq]

variable [FiniteDimensional ℚ V]

/-- **Exact `ZMod p`-duality of quotient cardinalities:**
For full-rank finitely generated lattices `M ≤ N` with `p • N ≤ M`,
`Nat.card (M^∨ ⧸ N^∨) = Nat.card (N ⧸ M)`. -/
theorem zDual_quotient_card {p : ℕ} [Fact p.Prime]
    (M N : AddSubgroup V) [Module.Finite ℤ M] [Module.Finite ℤ N]
    (hspanM : ∀ v : V, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ M)
    (hle : M ≤ N) (hp : smulSubgroup p N ≤ M) :
    Nat.card (zDualLattice M ⧸ (zDualLattice N).addSubgroupOf (zDualLattice M)) =
      Nat.card (N ⧸ M.addSubgroupOf N) := by
  classical
  have : Module.Finite ℤ (zDualLattice M) := (zDualLattice_fg_and_span M hspanM).1
  have hspanN : ∀ v : V, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ N := fun v => by
    obtain ⟨m, hm, hmv⟩ := hspanM v; exact ⟨m, hm, hle hmv⟩
  have hdual_p : smulSubgroup p (zDualLattice M) ≤ zDualLattice N := zDualLattice_smul p hp
  let Q₁ := N ⧸ M.addSubgroupOf N
  let Q₂ := zDualLattice M ⧸ (zDualLattice N).addSubgroupOf (zDualLattice M)
  have hpQ₁ : ∀ q : Q₁, p • q = 0 := fun q => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (p • (⟨x, hx⟩ : N))).mpr
      (show (p • (⟨x, hx⟩ : N)).1 ∈ M from hp ((mem_smulSubgroup p N _).mpr ⟨x, hx, rfl⟩))
  have hpQ₂ : ∀ q : Q₂, p • q = 0 := fun q => by
    obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (p • (⟨f, hf⟩ : zDualLattice M))).mpr
      (show (p • (⟨f, hf⟩ : zDualLattice M)).1 ∈ zDualLattice N from
        hdual_p ((mem_smulSubgroup p (zDualLattice M) _).mpr ⟨f, hf, rfl⟩))
  let : Module (ZMod p) Q₁ := AddCommGroup.zmodModule hpQ₁
  let : Module (ZMod p) Q₂ := AddCommGroup.zmodModule hpQ₂
  have : Finite Q₁ := by
    have := (fullRank_lattice_mod_p_card (p := p) N hspanN).1
    exact Finite.of_surjective
      (QuotientAddGroup.map ((smulSubgroup p N).addSubgroupOf N) (M.addSubgroupOf N)
        (AddMonoidHom.id N) (fun _ hx => hp hx))
      (fun q => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        exact ⟨QuotientAddGroup.mk' _ x, rfl⟩)
  have : Finite Q₂ := by
    have hspanMdual := (zDualLattice_fg_and_span M hspanM).2
    have := (fullRank_lattice_mod_p_card (p := p) (zDualLattice M) hspanMdual).1
    exact Finite.of_surjective
      (QuotientAddGroup.map
        ((smulSubgroup p (zDualLattice M)).addSubgroupOf (zDualLattice M))
        ((zDualLattice N).addSubgroupOf (zDualLattice M))
        (AddMonoidHom.id (zDualLattice M)) (fun _ hf => hdual_p hf))
      (fun q => by
        obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        exact ⟨QuotientAddGroup.mk' _ f, rfl⟩)
  have hpair_int (x : N) (f : zDualLattice M) : ∃ z : ℤ, (p : ℚ) * f.1 x.1 = z := by
    have hpx : p • x.1 ∈ M := hp ((mem_smulSubgroup p N _).mpr ⟨x.1, x.2, rfl⟩)
    obtain ⟨z, hz⟩ := f.2 (p • x.1) hpx
    exact ⟨z, by rw [← smul_eq_mul, ← map_smul, Nat.cast_smul_eq_nsmul]; exact hz⟩
  let pairVal (x : N) (f : zDualLattice M) : ℤ := (hpair_int x f).choose
  have hpairVal (x : N) (f : zDualLattice M) : ((pairVal x f : ℤ) : ℚ) = (p : ℚ) * f.1 x.1 :=
    (hpair_int x f).choose_spec.symm
  have hpair_add_left (x y : N) (f : zDualLattice M) :
      pairVal (x + y) f = pairVal x f + pairVal y f := by
    have : ((pairVal (x + y) f : ℤ) : ℚ) = ((pairVal x f + pairVal y f : ℤ) : ℚ) := by
      push_cast; rw [hpairVal, hpairVal, hpairVal]; change (p : ℚ) * f.1 (x.1 + y.1) = _
      rw [map_add, mul_add]
    exact_mod_cast this
  have hpair_add_right (x : N) (f g : zDualLattice M) :
      pairVal x (f + g) = pairVal x f + pairVal x g := by
    have : ((pairVal x (f + g) : ℤ) : ℚ) = ((pairVal x f + pairVal x g : ℤ) : ℚ) := by
      push_cast; rw [hpairVal, hpairVal, hpairVal]; change (p : ℚ) * (f.1 x.1 + g.1 x.1) = _
      rw [mul_add]
    exact_mod_cast this
  have hpair_left_zero (x : N) (hx : x ∈ M.addSubgroupOf N) (f : zDualLattice M) :
      (pairVal x f : ZMod p) = 0 := by
    obtain ⟨z, hz⟩ := f.2 x.1 hx
    have heq : pairVal x f = (p : ℤ) * z := by
      have : ((pairVal x f : ℤ) : ℚ) = (((p : ℤ) * z : ℤ) : ℚ) := by
        rw [hpairVal, hz]; push_cast; rfl
      exact_mod_cast this
    rw [heq]; push_cast; simp
  have hpair_right_zero (x : N) (f : zDualLattice M)
      (hf : f ∈ (zDualLattice N).addSubgroupOf (zDualLattice M)) :
      (pairVal x f : ZMod p) = 0 := by
    obtain ⟨z, hz⟩ := hf x.1 x.2
    change f.1 x.1 = (z : ℚ) at hz
    have heq : pairVal x f = (p : ℤ) * z := by
      have : ((pairVal x f : ℤ) : ℚ) = (((p : ℤ) * z : ℤ) : ℚ) := by
        rw [hpairVal, hz]; push_cast; rfl
      exact_mod_cast this
    rw [heq]; push_cast; simp
  let pairToAdd (x : N) : Q₂ →+ ZMod p :=
    QuotientAddGroup.lift ((zDualLattice N).addSubgroupOf (zDualLattice M))
      { toFun := fun f => (pairVal x f : ZMod p)
        map_zero' := by
          have : pairVal x 0 = 0 := by
            have := hpairVal x 0; simp at this; exact_mod_cast this
          simp [this]
        map_add' := fun f g => by rw [hpair_add_right]; push_cast; rfl }
      (fun f hf => hpair_right_zero x f hf)
  let pairAddHom : N →+ (Q₂ →+ ZMod p) :=
    { toFun := pairToAdd
      map_zero' := by
        ext f
        have h0 : pairVal 0 f = 0 := by
          have := hpairVal 0 f; simp at this; exact_mod_cast this
        change (pairVal 0 f : ZMod p) = 0
        simp [h0]
      map_add' := fun x y => by
        ext f
        change (pairVal (x + y) f : ZMod p) = (pairVal x f : ZMod p) + (pairVal y f : ZMod p)
        rw [hpair_add_left]; push_cast; rfl }
  let Φadd : Q₁ →+ (Q₂ →+ ZMod p) :=
    QuotientAddGroup.lift (M.addSubgroupOf N) pairAddHom
      (fun x hx => by
        ext f
        exact hpair_left_zero x hx f)
  refine zmod_card_eq_of_pairing (p := p) Φadd (fun q₁ hq₁ => ?_) (fun q₂ hq₂ => ?_)
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₁
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    refine mem_of_zDual_mem M hspanM fun f hf => ?_
    have h0 : (pairVal x ⟨f, hf⟩ : ZMod p) = 0 :=
      congrArg (fun l => l (QuotientAddGroup.mk' _ ⟨f, hf⟩)) hq₁
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨z, hz⟩ := h0
    refine ⟨z, ?_⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h1 := hpairVal x ⟨f, hf⟩
    rw [hz] at h1
    push_cast at h1
    exact mul_left_cancel₀ hpq h1.symm
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₂
    apply (QuotientAddGroup.eq_zero_iff f).mpr
    intro x hx
    have h0 : (pairVal ⟨x, hx⟩ f : ZMod p) = 0 :=
      hq₂ (QuotientAddGroup.mk' _ ⟨x, hx⟩)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨z, hz⟩ := h0
    refine ⟨z, ?_⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h1 := hpairVal ⟨x, hx⟩ f
    rw [hz] at h1
    push_cast at h1
    exact mul_left_cancel₀ hpq h1.symm

end ZDualLattice

section CanonicalCotangentTower
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule

/-- Every `canTowerLattice n` is finitely generated over `ℤ`. -/
theorem canTower_fg_all (n : ℕ) : Module.Finite ℤ (canTowerLattice A d L eq n) := by
  induction n with
  | zero => exact canTower_fg A d L eq
  | succ n ih =>
    have : Module.Finite ℤ (canTowerLattice A d L eq n) := ih
    let φ : canTowerLattice A d L eq (n + 1) →ₗ[ℤ] canTowerLattice A d L eq n :=
      { toFun := fun x => ⟨p • x.1, canTower_p_bound A d L eq n x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1)
        map_smul' := fun c x => Subtype.ext (smul_comm p c x.1) }
    have hφ_inj : Function.Injective φ := fun x y h => by
      apply Subtype.ext
      have h1 : p • (x.1 - y.1) = 0 := by
        rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val h
      have h0 : (p : L) • (x.1 - y.1) = 0 := by rwa [Nat.cast_smul_eq_nsmul]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    have : IsNoetherian ℤ (canTowerLattice A d L eq n) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    exact Module.Finite.of_injective φ hφ_inj

/-- **Exact cotangent duality on the canonical lattice tower:**
With the `ℚ`-vector space structure on `T_0(D_0)`, the `ℤ`-dual cotangent lattices
`Ω_n := zDualLattice (canTowerLattice n)` satisfy `Ω_{n+1} ≤ Ω_n`, `p • Ω_n ≤ Ω_{n+1}`,
and `Nat.card (Ω_n ⧸ Ω_{n+1}) = p ^ canStepExp n`. -/
theorem canCotangent_tower_spec (n : ℕ) :
    letI : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
      Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
    let Ω := fun k => zDualLattice (canTowerLattice A d L eq k)
    Ω (n + 1) ≤ Ω n ∧
    smulSubgroup p (Ω n) ≤ Ω (n + 1) ∧
    Nat.card (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)) = p ^ canStepExp A d L eq n := by
  let : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
  have : IsScalarTower ℚ L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    isogenyTangent_finite A d L 0
  have : FiniteDimensional ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.Finite.trans L _
  have : Module.Finite ℤ (canTowerLattice A d L eq n) := canTower_fg_all A d L eq n
  have : Module.Finite ℤ (canTowerLattice A d L eq (n + 1)) := canTower_fg_all A d L eq (n + 1)
  refine ⟨zDualLattice_anti (canTower_mono A d L eq n),
    zDualLattice_smul p (canTower_p A d L eq n), ?_⟩
  rw [zDual_quotient_card (canTowerLattice A d L eq n) (canTowerLattice A d L eq (n + 1))
    (canTower_span A d L eq n) (canTower_mono A d L eq n) (canTower_p A d L eq n)]
  exact (canTower_exponent_spec A d L eq n).1

/-- **Every canonical germ has its trace-differential in the canonical cotangent lattice `Ω_n`.** -/
theorem canGerms_traceDeriv_mem (n : ℕ)
    (s : identityStalk L (arithObject A d L n))
    (hs : s ∈ canGerms A d L n ∩ canFilter A d L eq n) :
    letI : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
      Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
    letI : IsScalarTower ℚ L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let dLin : Module.Dual ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
      (Algebra.trace ℚ L).comp
        (((LinearMap.proj s).comp
          ((stalkDeriv L (arithObject A d L n)).comp
            (tangentLinearMap L (canMap A d L eq n)))).restrictScalars ℚ)
    dLin ∈ zDualLattice (canTowerLattice A d L eq n) := by
  let : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
  have : IsScalarTower ℚ L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro dLin x hx
  have hmem : stalkDeriv L (arithObject A d L n) (tangentLinearMap L (canMap A d L eq n) x) s ∈
      integralClosure ℤ L := hx s hs
  have hint : _root_.IsIntegral ℤ (Algebra.trace ℚ L
      (stalkDeriv L (arithObject A d L n) (tangentLinearMap L (canMap A d L eq n) x) s)) :=
    Algebra.isIntegral_trace hmem
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨z, hz.symm⟩

end CanonicalCotangentTower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
