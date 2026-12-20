/- Ravel Project, various models
Cumulative lattice covolume, expanding/contracting Haar-modulus balance, and
forward/backward height-defect antisymmetry along the `L`-rational isogeny tower.

1. **Cumulative expanding index (`cumulative_index_card`)**:
   For an increasing chain `M 0 ≤ M 1 ≤ …` with `#(M (j+1) ⧸ M j) = p ^ d j`,
   `#(M n ⧸ M 0) = p ^ (∑ j ∈ Finset.range n, d j)`.
2. **Cumulative contracting index (`cumulative_scaled_index_card`)**:
   For the decreasing scaled chain `N n := p^n • M n ≤ M 0` with `#(M j ⧸ p • M (j+1)) = p ^ dDual j`,
   `#(M 0 ⧸ N n) = p ^ (∑ j ∈ Finset.range n, dDual j)`.
3. **Exact covolume product law (`covolume_product_balance`)**:
   `#(M n ⧸ M 0) * #(M 0 ⧸ p^n • M n) = p ^ (n * R)` where `d j + dDual j = R`.
4. **Forward/backward height-defect antisymmetry (`stepHeightDefect_dual_neg`)**:
   When `a + aDual = 16` (matching `deg(stepIsogeny n) · deg(v_n) = p^{16}`) and
   `d + dDual = 8 * [L : ℚ]`,
   `stepHeightDefect L p a d + stepHeightDefect L p aDual dDual = 0`.
5. **Unconditional tower covolume law (`tower_covolume_law`)**:
   Instantiated directly on `fullRank_invariantStalkSubring_tower` for `D_n = arithObject A d L n`
   over `[NumberField L]`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FullRankTowerLattice
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section CumulativeCovolume

/-- Exact cardinality product for a nested triple `A ≤ B ≤ C` of subgroups:
`#(C ⧸ A) = #(C ⧸ B) * #(B ⧸ A)`. -/
theorem triple_quotient_card {V : Type*} [AddCommGroup V] (A B C : AddSubgroup V)
    (hAB : A ≤ B) (hBC : B ≤ C)
    [Finite (C ⧸ B.addSubgroupOf C)] [Finite (B ⧸ A.addSubgroupOf B)] :
    Finite (C ⧸ A.addSubgroupOf C) ∧
    Nat.card (C ⧸ A.addSubgroupOf C) =
      Nat.card (C ⧸ B.addSubgroupOf C) * Nat.card (B ⧸ A.addSubgroupOf B) := by
  let N : AddSubgroup C := A.addSubgroupOf C
  let K : AddSubgroup C := B.addSubgroupOf C
  have hNK : N ≤ K := fun c hc => hAB hc
  let π : (C ⧸ N) →+ (C ⧸ K) := QuotientAddGroup.map N K (AddMonoidHom.id C) hNK
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    exact ⟨QuotientAddGroup.mk' N c, rfl⟩
  let ψ : B →+ π.ker :=
    { toFun := fun b => ⟨QuotientAddGroup.mk' N ⟨b.1, hBC b.2⟩, by
        change QuotientAddGroup.mk' K ⟨b.1, hBC b.2⟩ = 0
        rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
        exact b.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add (QuotientAddGroup.mk' N) ⟨x.1, hBC x.2⟩ ⟨y.1, hBC y.2⟩) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    have hc : c.1 ∈ B := by
      change QuotientAddGroup.mk' K c = 0 at hq
      rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk'] at hq
      exact hq
    exact ⟨⟨c.1, hc⟩, Subtype.ext rfl⟩
  have hψ_ker : ψ.ker = A.addSubgroupOf B := by
    ext b
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientAddGroup.mk' N ⟨b.1, hBC b.2⟩ = 0 ↔ b.1 ∈ A
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    rfl
  let eKer : (B ⧸ A.addSubgroupOf B) ≃+ π.ker :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have : Finite π.ker := Finite.of_equiv _ eKer.toEquiv
  have hfin : Finite (C ⧸ N) := by
    choose sec hsec using hπ_surj
    refine Finite.of_surjective (fun z : (C ⧸ K) × π.ker => sec z.1 + z.2.1) (fun x => ?_)
    refine ⟨(π x, ⟨x - sec (π x), ?_⟩), add_sub_cancel _ _⟩
    rw [AddMonoidHom.mem_ker, map_sub, hsec, sub_self]
  have hcard : Nat.card (C ⧸ N) = Nat.card (C ⧸ K) * Nat.card π.ker := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv] at h1
    exact h1
  refine ⟨hfin, ?_⟩
  rw [hcard, Nat.card_congr eKer.toEquiv]

/-- **Cumulative expanding index.**
For `M 0 ≤ M 1 ≤ …` with `#(M (j + 1) ⧸ M j) = p ^ d j`,
`#(M n ⧸ M 0) = p ^ (∑ j ∈ Finset.range n, d j)`. -/
theorem cumulative_index_card {V : Type*} [AddCommGroup V] {p : ℕ}
    (M : ℕ → AddSubgroup V) (hmono : ∀ n, M n ≤ M (n + 1))
    (d : ℕ → ℕ)
    (hfin : ∀ n, Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))))
    (hcard : ∀ n, Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d n) :
    ∀ n : ℕ,
      M 0 ≤ M n ∧
      Finite (M n ⧸ (M 0).addSubgroupOf (M n)) ∧
      Nat.card (M n ⧸ (M 0).addSubgroupOf (M n)) = p ^ (∑ j ∈ Finset.range n, d j) := by
  intro n
  induction n with
  | zero =>
    have htop : (M 0).addSubgroupOf (M 0) = ⊤ := by
      ext x; exact iff_of_true x.2 trivial
    have hsub : Subsingleton (M 0 ⧸ (M 0).addSubgroupOf (M 0)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      apply (QuotientAddGroup.eq).mpr
      rw [htop]; trivial
    refine ⟨le_rfl, inferInstance, ?_⟩
    rw [Finset.sum_range_zero, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    obtain ⟨h0n, hfin_n, hcard_n⟩ := ih
    have := hfin n
    have ⟨hfin_s, hcard_s⟩ := triple_quotient_card (M 0) (M n) (M (n + 1)) h0n (hmono n)
    refine ⟨h0n.trans (hmono n), hfin_s, ?_⟩
    rw [hcard_s, hcard n, hcard_n, ← pow_add, Finset.sum_range_succ, add_comm]

/-- **Cumulative contracting index on the scaled chain `N n := p^n • M n`.**
If `M 0 ≤ M 1 ≤ …` with `p • M (n + 1) ≤ M n` in a `p`-torsion-free group `V`,
and `#(M j ⧸ p • M (j + 1)) = p ^ dDual j`, then `N n ≤ M 0` and
`#(M 0 ⧸ N n) = p ^ (∑ j ∈ Finset.range n, dDual j)`. -/
theorem cumulative_scaled_index_card {V : Type*} [AddCommGroup V] {p : ℕ}
    (htf : ∀ x : V, p • x = 0 → x = 0)
    (M : ℕ → AddSubgroup V) (hstep : ∀ n, smulSubgroup p (M (n + 1)) ≤ M n)
    (dDual : ℕ → ℕ)
    (hfin : ∀ n, Finite (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)))
    (hcard : ∀ n, Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) = p ^ dDual n) :
    ∀ n : ℕ,
      scaledLattice p M n ≤ M 0 ∧
      Finite (M 0 ⧸ (scaledLattice p M n).addSubgroupOf (M 0)) ∧
      Nat.card (M 0 ⧸ (scaledLattice p M n).addSubgroupOf (M 0)) =
        p ^ (∑ j ∈ Finset.range n, dDual j) := by
  have htf_pow : ∀ k (x : V), (p ^ k) • x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; rwa [pow_zero, one_smul] at hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, mul_smul] at hx
      exact htf x (ih (p • x) hx)
  have hanti : ∀ n, scaledLattice p M (n + 1) ≤ scaledLattice p M n :=
    scaled_anti p M (fun n x hx => hstep n ⟨x, hx, rfl⟩)
  -- `N n ⧸ N (n + 1) ≃+ M n ⧸ p • M (n + 1)` via multiplication by `p^n`!
  have hstep_equiv (n : ℕ) :
      (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) ≃+
        (scaledLattice p M n ⧸ (scaledLattice p M (n + 1)).addSubgroupOf (scaledLattice p M n)) := by
    let f : M n →+ (scaledLattice p M n ⧸
        (scaledLattice p M (n + 1)).addSubgroupOf (scaledLattice p M n)) :=
      (QuotientAddGroup.mk' _).comp
        { toFun := fun x => ⟨(p ^ n) • x.1, x.1, x.2, rfl⟩
          map_zero' := Subtype.ext (smul_zero _)
          map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
    have hker : f.ker = (smulSubgroup p (M (n + 1))).addSubgroupOf (M n) := by
      ext x
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk'
        ((scaledLattice p M (n + 1)).addSubgroupOf (scaledLattice p M n))
        ⟨(p ^ n) • x.1, x.1, x.2, rfl⟩ = 0 ↔
        x.1 ∈ smulSubgroup p (M (n + 1))
      rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
      change (p ^ n) • x.1 ∈ scaledLattice p M (n + 1) ↔ x.1 ∈ smulSubgroup p (M (n + 1))
      constructor
      · rintro ⟨y, hy, hyx⟩
        change (p ^ (n + 1)) • y = (p ^ n) • x.1 at hyx
        rw [pow_succ, mul_smul] at hyx
        have h0 : (p ^ n) • (p • y - x.1) = 0 := by rw [smul_sub, hyx, sub_self]
        exact ⟨y, hy, sub_eq_zero.mp (htf_pow n _ h0)⟩
      · rintro ⟨y, hy, hyx⟩
        change p • y = x.1 at hyx
        refine ⟨y, hy, ?_⟩
        change (p ^ (n + 1)) • y = (p ^ n) • x.1
        rw [pow_succ, mul_smul, hyx]
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective
        ((scaledLattice p M (n + 1)).addSubgroupOf (scaledLattice p M n)) q
      obtain ⟨x, hx, hxz⟩ := z.2
      refine ⟨(⟨x, hx⟩ : M n), ?_⟩
      exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hxz)
    exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)
  intro n
  induction n with
  | zero =>
    have hN0 : scaledLattice p M 0 = M 0 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [mulNatHom] using hy
      · intro hx; exact ⟨x, hx, by simp [mulNatHom]⟩
    have hsub : Subsingleton (M 0 ⧸ (scaledLattice p M 0).addSubgroupOf (M 0)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      apply (QuotientAddGroup.eq).mpr
      change -x.1 + y.1 ∈ scaledLattice p M 0
      rw [hN0]
      exact (M 0).add_mem ((M 0).neg_mem x.2) y.2
    refine ⟨le_of_eq hN0, inferInstance, ?_⟩
    rw [Finset.sum_range_zero, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    obtain ⟨hNn0, hfin_n, hcard_n⟩ := ih
    have := hfin n
    have hfin_step : Finite (scaledLattice p M n ⧸
        (scaledLattice p M (n + 1)).addSubgroupOf (scaledLattice p M n)) :=
      Finite.of_equiv _ (hstep_equiv n).toEquiv
    have ⟨hfin_s, hcard_s⟩ := triple_quotient_card
      (scaledLattice p M (n + 1)) (scaledLattice p M n) (M 0) (hanti n) hNn0
    refine ⟨(hanti n).trans hNn0, hfin_s, ?_⟩
    rw [hcard_s, hcard_n, ← Nat.card_congr (hstep_equiv n).toEquiv, hcard n, ← pow_add,
      Finset.sum_range_succ]

/-- **Exact expanding/contracting covolume product law:**
`#(M n ⧸ M 0) * #(M 0 ⧸ p^n • M n) = p ^ (n * R)`. -/
theorem covolume_product_balance {V : Type*} [AddCommGroup V] {p : ℕ}
    (htf : ∀ x : V, p • x = 0 → x = 0)
    (M : ℕ → AddSubgroup V) (hmono : ∀ n, M n ≤ M (n + 1))
    (hstep : ∀ n, smulSubgroup p (M (n + 1)) ≤ M n)
    (d dDual : ℕ → ℕ) (R : ℕ) (hsum : ∀ n, d n + dDual n = R)
    (hfin : ∀ n, Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))))
    (hcard : ∀ n, Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d n)
    (hfinD : ∀ n, Finite (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)))
    (hcardD : ∀ n, Nat.card (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) = p ^ dDual n)
    (n : ℕ) :
    Nat.card (M n ⧸ (M 0).addSubgroupOf (M n)) *
      Nat.card (M 0 ⧸ (scaledLattice p M n).addSubgroupOf (M 0)) = p ^ (n * R) := by
  have h1 := (cumulative_index_card M hmono d hfin hcard n).2.2
  have h2 := (cumulative_scaled_index_card htf M hstep dDual hfinD hcardD n).2.2
  rw [h1, h2, ← pow_add, ← Finset.sum_add_distrib]
  have hR : ∑ j ∈ Finset.range n, (d j + dDual j) = n * R := by
    simp [hsum]
  rw [hR]

/-- **Forward/backward height-defect antisymmetry.**
When `a + aDual = 16` and `d + dDual = 8 * [L : ℚ]`, the forward and backward
adelic-volume step defects sum to `0`. -/
theorem stepHeightDefect_dual_neg (L : Type*) [Field L] [NumberField L] (p : ℕ)
    (a aDual d dDual : ℕ)
    (ha : a + aDual = 16)
    (hd : d + dDual = 8 * Module.finrank ℚ L) :
    stepHeightDefect L p a d + stepHeightDefect L p aDual dDual = 0 := by
  unfold stepHeightDefect
  have haR : ((a : ℝ) + (aDual : ℝ)) = 16 := by exact_mod_cast ha
  have hdR : ((d : ℝ) + (dDual : ℝ)) = 8 * (Module.finrank ℚ L : ℝ) := by exact_mod_cast hd
  have hdeg : (Module.finrank ℚ L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have hlin : ((a : ℝ) / 2 - (d : ℝ) / (Module.finrank ℚ L : ℝ)) +
      ((aDual : ℝ) / 2 - (dDual : ℝ) / (Module.finrank ℚ L : ℝ)) = 0 := by
    field_simp [hdeg]
    nlinarith
  calc ((a : ℝ) / 2 - (d : ℝ) / (Module.finrank ℚ L : ℝ)) * Real.log (p : ℝ) +
        ((aDual : ℝ) / 2 - (dDual : ℝ) / (Module.finrank ℚ L : ℝ)) * Real.log (p : ℝ)
      = (((a : ℝ) / 2 - (d : ℝ) / (Module.finrank ℚ L : ℝ)) +
          ((aDual : ℝ) / 2 - (dDual : ℝ) / (Module.finrank ℚ L : ℝ))) * Real.log (p : ℝ) := by
        ring
    _ = 0 * Real.log (p : ℝ) := by rw [hlin]
    _ = 0 := zero_mul _

end CumulativeCovolume

section TowerCovolumeLaw
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L]

/-- **Unconditional adelic covolume product law on the `L`-rational isogeny tower.**
For the canonical `K_n`-invariant stalk-subring lattice tower `M_0 ≤ M_1 ≤ …` in `T_0(D_0)`,
for every `n : ℕ`:
  `#(M_n ⧸ M_0) * #(M_0 ⧸ p^n • M_n) = p ^ (n * finrank_L(T_0(D_0)) * [L : ℚ])`. -/
theorem tower_covolume_law (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ (M : ℕ → AddSubgroup (Additive (isogenyTangent L A d 0)))
      (dExp dDual : ℕ → ℕ),
      (∀ n, M n ≤ M (n + 1)) ∧
      (∀ n, smulSubgroup p (M (n + 1)) ≤ M n) ∧
      (∀ n, dExp n + dDual n =
        Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L) ∧
      (∀ n,
        Finite (M n ⧸ (M 0).addSubgroupOf (M n)) ∧
        Finite (M 0 ⧸ (scaledLattice p M n).addSubgroupOf (M 0)) ∧
        Nat.card (M n ⧸ (M 0).addSubgroupOf (M n)) = p ^ (∑ j ∈ Finset.range n, dExp j) ∧
        Nat.card (M 0 ⧸ (scaledLattice p M n).addSubgroupOf (M 0)) =
          p ^ (∑ j ∈ Finset.range n, dDual j) ∧
        Nat.card (M n ⧸ (M 0).addSubgroupOf (M n)) *
          Nat.card (M 0 ⧸ (scaledLattice p M n).addSubgroupOf (M 0)) =
          p ^ (n * (Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L))) := by
  obtain ⟨_, M, _, hmono, hstep, _, hbal⟩ := fullRank_invariantStalkSubring_tower A d L eq
  have hfin : ∀ n, Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) := fun n => (hbal n).1
  have hfinD : ∀ n, Finite (M n ⧸ (smulSubgroup p (M (n + 1))).addSubgroupOf (M n)) :=
    fun n => (hbal n).2.1
  choose dExp dDual hd hdDual hsum using fun n => (hbal n).2.2
  have htf : ∀ x : Additive (isogenyTangent L A d 0), p • x = 0 → x = 0 := by
    intro x hx
    have h0 : (p : L) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    have hne : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (smul_eq_zero.mp h0).resolve_left hne
  refine ⟨M, dExp, dDual, hmono, hstep, hsum, fun n => ?_⟩
  have h1 := cumulative_index_card M hmono dExp hfin hd n
  have h2 := cumulative_scaled_index_card htf M hstep dDual hfinD hdDual n
  have h3 := covolume_product_balance htf M hmono hstep dExp dDual _ hsum hfin hd hfinD hdDual n
  exact ⟨h1.2.1, h2.2.1, h1.2.2, h2.2.2, h3⟩

end TowerCovolumeLaw

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
