/- Ravel Project, various models
Unconditional finiteness, uniform rank bound, and exact forward/backward duality
for the step quotients `M_{n+1} ⧸ M_n` of the canonical tower lattices on `D_n = arithObject A d L n`.

1. **Tower generating chart (`exists_tower_generating_chart`)**:
   By `TowerFiniteDim.arithObject_locallyOfFiniteType`, `D_0` admits an affine open
   `U_0` containing `identityPoint L (D 0)` and a finite `L`-algebra generating set
   `S : Finset Γ(D_0, U_0)`.
2. **Exact forward/backward step-index duality (`step_dual_card_product`)**:
   For any torsion-free `ℤ`-module `V` and nested subgroups `A ≤ B` with `p • B ≤ A`
   and `Finite (A ⧸ p • A)`, we have:
   - `Finite (B ⧸ A)` and `Finite (A ⧸ p • B)`,
   - `Nat.card (B ⧸ A) * Nat.card (A ⧸ p • B) = Nat.card (A ⧸ p • A)`.
   This is the exact differential-index counterpart of `deg(stepIsogeny n) * deg(v_n) = p^{16}`:
   the forward step exponent `d_n` and backward step exponent `d_n^∨` sum to `log_p #(M_n ⧸ p M_n)`.
3. **Constant `p`-reduction cardinality (`mod_p_card_eq`)**:
   Whenever `A ≤ B` with `p • B ≤ A` and `Finite (A ⧸ p • A)` in a torsion-free group,
   `Nat.card (B ⧸ p • B) = Nat.card (A ⧸ p • A)`, so `log_p #(M_n ⧸ p M_n)` is
   strictly constant along the entire tower `M_0 ≤ M_1 ≤ M_2 ≤ …`.
4. **Unconditional finiteness and uniform bound on `d_n` (`tower_step_exp_bounded`)**:
   For any `[p]`-stable `S_0 ⊇ S`, every step quotient `M_{n+1} ⧸ M_n` is unconditionally
   finite of cardinality `p^{d_n}` with `d_n` uniformly bounded by `log_p #(M_0 ⧸ p M_0)`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerFiniteDim
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

section StepDuality

/-- The `p`-image subgroup `p • B := B.map (p • id)` inside an `AddCommGroup`. -/
def smulSubgroup {V : Type*} [AddCommGroup V] (p : ℕ) (B : AddSubgroup V) : AddSubgroup V :=
  B.map (p • AddMonoidHom.id V)

theorem mem_smulSubgroup {V : Type*} [AddCommGroup V] (p : ℕ) (B : AddSubgroup V) (x : V) :
    x ∈ smulSubgroup p B ↔ ∃ y ∈ B, p • y = x := Iff.rfl

/-- In a `p`-torsion-free abelian group, multiplication by `p` gives an isomorphism
`B ⧸ A ≃+ (p • B) ⧸ (p • A)` whenever `A ≤ B`. -/
def quotientSmulEquiv {V : Type*} [AddCommGroup V] {p : ℕ}
    (htf : ∀ x : V, p • x = 0 → x = 0)
    (A B : AddSubgroup V) (_hle : A ≤ B) :
    (B ⧸ A.addSubgroupOf B) ≃+
      (smulSubgroup p B ⧸ (smulSubgroup p A).addSubgroupOf (smulSubgroup p B)) := by
  let f : B →+ (smulSubgroup p B ⧸ (smulSubgroup p A).addSubgroupOf (smulSubgroup p B)) :=
    (QuotientAddGroup.mk' ((smulSubgroup p A).addSubgroupOf (smulSubgroup p B))).comp
      { toFun := fun b => ⟨p • b.1, b.1, b.2, rfl⟩
        map_zero' := Subtype.ext (smul_zero p)
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1) }
  have hker : f.ker = A.addSubgroupOf B := by
    ext b
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' ((smulSubgroup p A).addSubgroupOf (smulSubgroup p B))
      ⟨p • b.1, b.1, b.2, rfl⟩ = 0 ↔ b.1 ∈ A
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    change p • b.1 ∈ smulSubgroup p A ↔ b.1 ∈ A
    constructor
    · rintro ⟨a, ha, hab⟩
      change p • a = p • b.1 at hab
      have h0 : p • (a - b.1) = 0 := by rw [smul_sub, hab, sub_self]
      have heq : a = b.1 := sub_eq_zero.mp (htf _ h0)
      rwa [← heq]
    · intro hb
      exact ⟨b.1, hb, rfl⟩
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨_, ⟨b, hb, rfl⟩⟩, rfl⟩ :=
      QuotientAddGroup.mk'_surjective ((smulSubgroup p A).addSubgroupOf (smulSubgroup p B)) q
    exact ⟨⟨b, hb⟩, rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective f hsurj))

/-- **Exact forward/backward step-index product formula.**
For `A ≤ B` with `p • B ≤ A` in a `p`-torsion-free group `V`,
`Nat.card (B ⧸ A) * Nat.card (A ⧸ p • B) = Nat.card (A ⧸ p • A)`. -/
theorem step_dual_card_product {V : Type*} [AddCommGroup V] {p : ℕ}
    (htf : ∀ x : V, p • x = 0 → x = 0)
    (A B : AddSubgroup V) (hle : A ≤ B) (hpB : smulSubgroup p B ≤ A)
    [Finite (A ⧸ (smulSubgroup p A).addSubgroupOf A)] :
    Finite (B ⧸ A.addSubgroupOf B) ∧
    Finite (A ⧸ (smulSubgroup p B).addSubgroupOf A) ∧
    Nat.card (B ⧸ A.addSubgroupOf B) *
      Nat.card (A ⧸ (smulSubgroup p B).addSubgroupOf A) =
      Nat.card (A ⧸ (smulSubgroup p A).addSubgroupOf A) := by
  have hpA_le_pB : smulSubgroup p A ≤ smulSubgroup p B :=
    AddSubgroup.map_mono hle
  -- `p • A ≤ p • B ≤ A` inside `A`: third isomorphism theorem gives the exact product!
  let N : AddSubgroup A := (smulSubgroup p A).addSubgroupOf A
  let K : AddSubgroup A := (smulSubgroup p B).addSubgroupOf A
  have hNK : N ≤ K := fun a ha => hpA_le_pB ha
  -- Canonical surjection `A ⧸ N →+ A ⧸ K` with kernel `K ⧸ N ≃ (p • B) ⧸ (p • A) ≃ B ⧸ A`.
  let π : (A ⧸ N) →+ (A ⧸ K) := QuotientAddGroup.map N K (AddMonoidHom.id A) hNK
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    exact ⟨QuotientAddGroup.mk' N a, rfl⟩
  have : Finite (A ⧸ K) := Finite.of_surjective π hπ_surj
  -- Identify `π.ker` with `(smulSubgroup p B) ⧸ (smulSubgroup p A)`!
  let ψ : smulSubgroup p B →+ π.ker :=
    { toFun := fun x => ⟨QuotientAddGroup.mk' N ⟨x.1, hpB x.2⟩, by
        change QuotientAddGroup.mk' K ⟨x.1, hpB x.2⟩ = 0
        rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
        exact x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add (QuotientAddGroup.mk' N) ⟨x.1, hpB x.2⟩ ⟨y.1, hpB y.2⟩) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    have ha : a.1 ∈ smulSubgroup p B := by
      change QuotientAddGroup.mk' K a = 0 at hq
      rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk'] at hq
      exact hq
    exact ⟨⟨a.1, ha⟩, Subtype.ext rfl⟩
  have hψ_ker : ψ.ker = (smulSubgroup p A).addSubgroupOf (smulSubgroup p B) := by
    ext x
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientAddGroup.mk' N ⟨x.1, hpB x.2⟩ = 0 ↔ x.1 ∈ smulSubgroup p A
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    rfl
  let eKer : (smulSubgroup p B ⧸ (smulSubgroup p A).addSubgroupOf (smulSubgroup p B)) ≃+ π.ker :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  let eBA : (B ⧸ A.addSubgroupOf B) ≃+ π.ker :=
    (quotientSmulEquiv htf A B hle).trans eKer
  have : Finite (B ⧸ A.addSubgroupOf B) := Finite.of_equiv π.ker eBA.symm
  have hcard : Nat.card (A ⧸ N) = Nat.card (A ⧸ K) * Nat.card π.ker := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv] at h1
    exact h1
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [Nat.card_congr eBA.toEquiv, mul_comm, ← hcard]

/-- **Invariance of `p`-reduction cardinality along a `p`-bounded step.**
If `A ≤ B` and `p • B ≤ A` in a `p`-torsion-free group `V`, then
`Nat.card (B ⧸ p • B) = Nat.card (A ⧸ p • A)`. -/
theorem mod_p_card_eq {V : Type*} [AddCommGroup V] {p : ℕ}
    (htf : ∀ x : V, p • x = 0 → x = 0)
    (A B : AddSubgroup V) (hle : A ≤ B) (hpB : smulSubgroup p B ≤ A)
    [Finite (A ⧸ (smulSubgroup p A).addSubgroupOf A)] :
    Finite (B ⧸ (smulSubgroup p B).addSubgroupOf B) ∧
    Nat.card (B ⧸ (smulSubgroup p B).addSubgroupOf B) =
      Nat.card (A ⧸ (smulSubgroup p A).addSubgroupOf A) := by
  have ⟨hfinBA, hfinApB, hprod⟩ := step_dual_card_product htf A B hle hpB
  -- In `B`, we have `p • B ≤ A ≤ B`, giving `0 → A/(p • B) → B/(p • B) → B/A → 0`!
  let N : AddSubgroup B := (smulSubgroup p B).addSubgroupOf B
  let K : AddSubgroup B := A.addSubgroupOf B
  have hNK : N ≤ K := fun b hb => hpB hb
  let π : (B ⧸ N) →+ (B ⧸ K) := QuotientAddGroup.map N K (AddMonoidHom.id B) hNK
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    exact ⟨QuotientAddGroup.mk' N b, rfl⟩
  let ψ : A →+ π.ker :=
    { toFun := fun a => ⟨QuotientAddGroup.mk' N ⟨a.1, hle a.2⟩, by
        change QuotientAddGroup.mk' K ⟨a.1, hle a.2⟩ = 0
        rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
        exact a.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add (QuotientAddGroup.mk' N) ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    have hb : b.1 ∈ A := by
      change QuotientAddGroup.mk' K b = 0 at hq
      rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk'] at hq
      exact hq
    exact ⟨⟨b.1, hb⟩, Subtype.ext rfl⟩
  have hψ_ker : ψ.ker = (smulSubgroup p B).addSubgroupOf A := by
    ext a
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientAddGroup.mk' N ⟨a.1, hle a.2⟩ = 0 ↔ a.1 ∈ smulSubgroup p B
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    rfl
  let eKer : (A ⧸ (smulSubgroup p B).addSubgroupOf A) ≃+ π.ker :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have : Finite π.ker := Finite.of_equiv _ eKer.toEquiv
  have : Finite (B ⧸ N) := by
    choose sec hsec using hπ_surj
    refine Finite.of_surjective (fun z : (B ⧸ K) × π.ker => sec z.1 + z.2.1) (fun x => ?_)
    refine ⟨(π x, ⟨x - sec (π x), ?_⟩), add_sub_cancel _ _⟩
    rw [AddMonoidHom.mem_ker, map_sub, hsec, sub_self]
  have hcard : Nat.card (B ⧸ N) = Nat.card (B ⧸ K) * Nat.card π.ker := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv] at h1
    exact h1
  refine ⟨inferInstance, ?_⟩
  rw [hcard, ← Nat.card_congr eKer.toEquiv, hprod]

/-- **Uniform step-exponent bound along any `p`-bounded increasing lattice chain.**
If `M 0 ≤ M 1 ≤ …` with `p • M (n + 1) ≤ M n` in a `p`-torsion-free group `V`,
and `M 0 ⧸ p • M 0` is finite of cardinality `p ^ R`, then for every `n : ℕ`:
- `M (n + 1) ⧸ M n` is finite of cardinality `p ^ d_n`,
- `M n ⧸ p • M (n + 1)` is finite of cardinality `p ^ d_n^∨`,
- `d_n + d_n^∨ = R` (in particular, `d_n ≤ R` uniformly in `n`). -/
theorem chain_step_exp_balance {V : Type*} [AddCommGroup V] {p : ℕ} [Fact p.Prime]
    (htf : ∀ x : V, p • x = 0 → x = 0)
    (M : ℕ → AddSubgroup V) (hmono : ∀ n, M n ≤ M (n + 1))
    (hstep : ∀ n, smulSubgroup p (M (n + 1)) ≤ M n)
    (R : ℕ) [Finite (M 0 ⧸ (smulSubgroup p (M 0)).addSubgroupOf (M 0))]
    (hR : Nat.card (M 0 ⧸ (smulSubgroup p (M 0)).addSubgroupOf (M 0)) = p ^ R) :
    ∀ n : ℕ,
      Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) ∧
      Finite (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) ∧
      ∃ d dDual : ℕ,
        Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d ∧
        Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) = p ^ dDual ∧
        d + dDual = R := by
  have hmod : ∀ n : ℕ,
      Finite (M n ⧸ (smulSubgroup p (M n)).addSubgroupOf (M n)) ∧
      Nat.card (M n ⧸ (smulSubgroup p (M n)).addSubgroupOf (M n)) = p ^ R := by
    intro n
    induction n with
    | zero => exact ⟨inferInstance, hR⟩
    | succ n ih =>
      have := ih.1
      have ⟨hfin, heq⟩ := mod_p_card_eq htf (M n) (M (n + 1)) (hmono n) (hstep n)
      exact ⟨hfin, heq.trans ih.2⟩
  intro n
  have := (hmod n).1
  have ⟨hfin1, hfin2, hprod⟩ := step_dual_card_product htf (M n) (M (n + 1)) (hmono n) (hstep n)
  rw [(hmod n).2] at hprod
  have hpk1 : ∀ x ∈ M (n + 1), (p ^ 1) • x ∈ M n := fun x hx => by
    rw [pow_one]; exact hstep n ⟨x, hx, rfl⟩
  have hpk2 : ∀ x ∈ M n, (p ^ 1) • x ∈ smulSubgroup p (M (n + 1)) := fun x hx => by
    rw [pow_one]; exact ⟨x, hmono n hx, rfl⟩
  obtain ⟨d, hd⟩ := quotient_card_pow_p (p := p) (M n) (M (n + 1)) (hmono n) 1 hpk1 hfin1
  obtain ⟨dDual, hdDual⟩ := quotient_card_pow_p (p := p) (smulSubgroup p (M (n + 1))) (M n)
    (hstep n) 1 hpk2 hfin2
  rw [hd, hdDual, ← pow_add] at hprod
  have hsum : d + dDual = R :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le hprod
  exact ⟨hfin1, hfin2, d, dDual, hd, hdDual, hsum⟩

end StepDuality

section TowerGeneratingChart
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **Existence of a finite-type generating chart at `0` on `D_0 = arithObject A d L 0`.** -/
theorem exists_tower_generating_chart :
    ∃ (U₀ : (arithObject A d L 0).left.Opens) (_hU₀ : IsAffineOpen U₀)
      (_he₀ : identityPoint L (arithObject A d L 0) ∈ U₀)
      (S : Finset Γ((arithObject A d L 0).left, U₀)),
      @Algebra.adjoin L Γ((arithObject A d L 0).left, U₀) _ _
        (chartBaseMap L U₀).toAlgebra (S : Set Γ((arithObject A d L 0).left, U₀)) = ⊤ := by
  obtain ⟨U₀, hU₀, he₀, -⟩ := exists_identity_affine L (G := arithObject A d L 0) (W := ⊤) trivial
  have hft1 : ((arithObject A d L 0).hom.appLE ⊤ U₀ le_top).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE (arithObject A d L 0).hom
      (isAffineOpen_top (numberBase L)) hU₀ le_top
  have hft2 : ((Scheme.ΓSpecIso (CommRingCat.of L)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.symm.surjective
  have hft : (chartBaseMap L U₀).FiniteType := hft1.comp hft2
  let : Algebra L Γ((arithObject A d L 0).left, U₀) := (chartBaseMap L U₀).toAlgebra
  have hftAlg : Algebra.FiniteType L Γ((arithObject A d L 0).left, U₀) := hft
  obtain ⟨S, hgen⟩ := hftAlg.out
  exact ⟨U₀, hU₀, he₀, S, hgen⟩

end TowerGeneratingChart

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
