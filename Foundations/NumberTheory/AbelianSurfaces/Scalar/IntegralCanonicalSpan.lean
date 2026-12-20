/- Ravel Project, various models
**Stage B: full-rank spanning, step exponents, and `𝒪_L`-dual step index for `intGermTowerLattice`.**

* `smooth_originOpen_algebra`: `Γ(D_0, originOpen 0)` is smooth over `L` (`arithmetic_smooth`).
* `truncDual`: 1st-order truncation `K⟦X₁,…,Xₙ⟧ →+* DualNumber K` along coordinate `j`.
* `intClosureStalk_lattice_span`: via `Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`,
  build the stalk Taylor map `τ : 𝒪_{D_0, 0} →+* L⟦X₁,…,Xₙ⟧`, construct the `n` spanning tangent
  vectors `t_j` (`tangentOfRingHom`), prove `[p]`-compatibility `τ ∘ [p]^* = subst P ∘ τ`
  (`standardEtale_hom_unique`), rescale simultaneously so `τ_M(canIntegral) ⊆ intSeries 𝒪_L`
  (`exists_rescale_intSeries_and_subst`), and restrict to coordinate lines
  (`coeff_mem_of_powerSeries_integral`) to get `M • t_j ∈ stalkLattice L D_0 intClosureStalk`.
* `intGermTower_span`: `intGermTowerLattice n` spans `T_0(D_0)` over `L`.
* `intGermStepExp`, `intGermDualExp`, `intGermTower_exponent_spec`, `intGermLDual_step_card`:
  exact step exponents and `#(L_n^{germ,*} ⧸ L_{n+1}^{germ,*}) = p ^ intGermStepExp n`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalTaylor
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SmoothOrbit
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField MvPowerSeries
open scoped CategoryTheory.MonObj
noncomputable section

section TruncDual
variable {K : Type*} [Field K] {n : ℕ}

/-- First-order truncation `K⟦X₁,…,Xₙ⟧ →+* DualNumber K` along coordinate `j`. -/
def truncDual (j : Fin n) : MvPowerSeries (Fin n) K →+* DualNumber K where
  toFun φ := TrivSqZeroExt.inl (constantCoeff φ) + TrivSqZeroExt.inr (coeff (Finsupp.single j 1) φ)
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_one]
      rw [MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  map_mul' φ ψ := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have h1 : coeff (Finsupp.single j 1) (φ * ψ) =
          PowerSeries.coeff 1 (lineRestrict j φ * lineRestrict j ψ) := by
        rw [← map_mul, lineRestrict_coeff]
      rw [h1, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      change PowerSeries.coeff 0 (lineRestrict j φ) * PowerSeries.coeff 1 (lineRestrict j ψ) +
          PowerSeries.coeff 1 (lineRestrict j φ) * PowerSeries.coeff 0 (lineRestrict j ψ) = _
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        lineRestrict_constantCoeff, lineRestrict_constantCoeff, lineRestrict_coeff, lineRestrict_coeff]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' φ ψ := by apply TrivSqZeroExt.ext <;> simp

theorem truncDual_fst (j : Fin n) (φ : MvPowerSeries (Fin n) K) :
    (truncDual j φ).fst = constantCoeff φ := by
  change (TrivSqZeroExt.inl (constantCoeff φ) + TrivSqZeroExt.inr (coeff (Finsupp.single j 1) φ)).fst = _
  simp

theorem truncDual_snd (j : Fin n) (φ : MvPowerSeries (Fin n) K) :
    (truncDual j φ).snd = coeff (Finsupp.single j 1) φ := by
  change (TrivSqZeroExt.inl (constantCoeff φ) + TrivSqZeroExt.inr (coeff (Finsupp.single j 1) φ)).snd = _
  simp

theorem truncDual_C (j : Fin n) (c : K) :
    truncDual j (C c) = TrivSqZeroExt.inl c := by
  apply TrivSqZeroExt.ext
  · rw [truncDual_fst, constantCoeff_C, TrivSqZeroExt.fst_inl]
  · rw [truncDual_snd, TrivSqZeroExt.snd_inl, MvPowerSeries.coeff_C,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]

end TruncDual

section GermSpanAbstract
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] tangentModule
variable (L : IntermediateField ℚ Closure) [NumberField L]

omit [NumberField L] in
theorem exists_int_mul_mem_integers (x : L) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : L) * x ∈ (integralClosure ℤ L).toSubring := by
  obtain ⟨m, hm, hint⟩ := closure_int_mul_integral x.1
  have h1 : (m : L) * x ∈ integralClosure ℤ L := by
    rw [mem_integralClosure_iff]
    obtain ⟨P, hPm, hP⟩ := hint
    refine ⟨P, hPm, Subtype.ext ?_⟩
    change L.val.toRingHom (Polynomial.eval₂ (Int.castRingHom L) ((m : L) * x) P) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : L.val.toRingHom.comp (Int.castRingHom L) = Int.castRingHom Closure :=
      RingHom.ext fun k => by simp
    rw [hcomp]
    have hval : L.val.toRingHom ((m : L) * x) = (m : Closure) * x.1 := by
      change ((m : L) * x : L).1 = _
      rw [IntermediateField.coe_mul, SubringClass.coe_intCast]
    rw [hval]
    exact hP
  refine ⟨m.natAbs, Int.natAbs_ne_zero.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · have hcast : ((m.natAbs : ℕ) : L) = (m : L) := by rw [← Int.cast_natCast, ← h]
    rw [hcast]; exact h1
  · have hcast : ((m.natAbs : ℕ) : L) = -(m : L) := by
      have h' : (m.natAbs : ℤ) = -m := by omega
      rw [← Int.cast_natCast, h', Int.cast_neg]
    rw [hcast, neg_mul]
    exact (integralClosure ℤ L).neg_mem h1

omit [NumberField L] in
theorem exists_common_nat_mul_mem_integers {α : Type*} (s : Finset α) (f : α → L) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i ∈ s, (N : L) * f i ∈ (integralClosure ℤ L).toSubring := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨N, hN, hs⟩ := ih
    obtain ⟨M, hM, hj'⟩ := exists_int_mul_mem_integers L (f j)
    refine ⟨N * M, mul_ne_zero hN hM, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Nat.cast_mul, mul_assoc]
      exact (integralClosure ℤ L).mul_mem (natCast_mem _ N) hj'
    · rw [Nat.cast_mul, mul_comm (N : L), mul_assoc]
      exact (integralClosure ℤ L).mul_mem (natCast_mem _ M) (hs i hi)

/-- Lifting a monic integral equation along a ring hom whose image on `R` lies in `PowerSeries A`. -/
theorem exists_monic_lift_powerSeries {S A K : Type*} [CommRing S] [CommRing A] [Nontrivial A] [Field K]
    (j : A →+* K) (R : Subring S) (Φ : S →+* PowerSeries K)
    (hlift : ∀ c ∈ R, ∃ ψ : PowerSeries A, ψ.map j = Φ c)
    {s : S} (hs : s ∈ subringIntClosure R) :
    ∃ Qps : Polynomial (PowerSeries A), Qps.Monic ∧
      Qps.eval₂ (PowerSeries.map j) (Φ s) = 0 := by
  obtain ⟨Q, hQm, hQs⟩ := hs
  let liftC : R → PowerSeries A := fun c => (hlift c.1 c.2).choose
  have hliftC : ∀ c : R, (liftC c).map j = Φ c.1 := fun c => (hlift c.1 c.2).choose_spec
  let Qps : Polynomial (PowerSeries A) :=
    (∑ k ∈ Finset.range Q.natDegree, Polynomial.monomial k (liftC (Q.coeff k))) +
      Polynomial.X ^ Q.natDegree
  refine ⟨Qps, ?_, ?_⟩
  · refine Polynomial.Monic.add_of_right (Polynomial.monic_X_pow Q.natDegree) ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (by rw [Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe _)]
    intro k hk
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_monomial_le k _) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  · have hmap : Qps.map (PowerSeries.map j) = Q.map (Φ.comp R.subtype) := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      simp only [Qps, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Polynomial.coeff_X_pow]
      by_cases hk : k < Q.natDegree
      · rw [Finset.sum_eq_single k (fun i _ hik => if_neg hik)
          (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl, if_neg (by omega), add_zero]
        exact hliftC (Q.coeff k)
      · rw [Finset.sum_eq_zero (fun i hi => if_neg (by
          have := Finset.mem_range.mp hi; omega)), zero_add]
        by_cases hkeq : k = Q.natDegree
        · subst hkeq
          rw [if_pos rfl, map_one, show Q.coeff Q.natDegree = 1 from hQm.leadingCoeff, map_one]
        · rw [if_neg hkeq, map_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rw [← Polynomial.eval_map, hmap, Polynomial.eval_map]
    change Polynomial.eval₂ (Φ.comp R.subtype) (Φ s) Q = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg Φ hQs).trans (map_zero Φ)

end GermSpanAbstract

section GermSpanConcrete
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- Clearing denominators in `Algebra.adjoin L originGens` puts any `Γ(D_0, originOpen 0)`
element into `canIntegral` after multiplying by a nonzero natural number. -/
theorem exists_nat_mul_germ_mem_canIntegral
    (r : Γ((arithObject A d L 0).left, originOpen A d L 0)) :
    ∃ N : ℕ, N ≠ 0 ∧
      stalkBaseMap L (arithObject A d L 0) (N : L) *
        ((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
          (identity_mem_originOpen A d L 0)).hom r ∈ canIntegral A d L := by
  let G := arithObject A d L 0
  let U := originOpen A d L 0
  let he := identity_mem_originOpen A d L 0
  let _ : Algebra L Γ(G.left, U) := (chartBaseMap L U).toAlgebra
  let S : Subring Γ(G.left, U) :=
    { carrier := {x | ∃ N : ℕ, N ≠ 0 ∧
        stalkBaseMap L G (N : L) * (G.left.presheaf.germ U _ he).hom x ∈ canIntegral A d L}
      mul_mem' := by
        rintro a b ⟨Na, hNa, ha⟩ ⟨Nb, hNb, hb⟩
        refine ⟨Na * Nb, mul_ne_zero hNa hNb, ?_⟩
        rw [Nat.cast_mul, map_mul, map_mul]
        have h := (canIntegral A d L).mul_mem ha hb
        convert h using 1; ring
      one_mem' := ⟨1, one_ne_zero, by
        rw [Nat.cast_one, map_one, map_one, one_mul]; exact (canIntegral A d L).one_mem⟩
      add_mem' := by
        rintro a b ⟨Na, hNa, ha⟩ ⟨Nb, hNb, hb⟩
        refine ⟨Na * Nb, mul_ne_zero hNa hNb, ?_⟩
        rw [Nat.cast_mul, map_mul, map_add, mul_add]
        have h1 : stalkBaseMap L G (Na : L) * stalkBaseMap L G (Nb : L) *
            (G.left.presheaf.germ U _ he).hom a =
            stalkBaseMap L G (Nb : L) * (stalkBaseMap L G (Na : L) *
              (G.left.presheaf.germ U _ he).hom a) := by ring
        have h2 : stalkBaseMap L G (Na : L) * stalkBaseMap L G (Nb : L) *
            (G.left.presheaf.germ U _ he).hom b =
            stalkBaseMap L G (Na : L) * (stalkBaseMap L G (Nb : L) *
              (G.left.presheaf.germ U _ he).hom b) := by ring
        rw [h1, h2]
        exact (canIntegral A d L).add_mem
          ((canIntegral A d L).mul_mem (Subring.subset_closure (Or.inl ⟨Nb, natCast_mem _ Nb, rfl⟩)) ha)
          ((canIntegral A d L).mul_mem (Subring.subset_closure (Or.inl ⟨Na, natCast_mem _ Na, rfl⟩)) hb)
      zero_mem' := ⟨1, one_ne_zero, by rw [map_zero, mul_zero]; exact (canIntegral A d L).zero_mem⟩
      neg_mem' := by
        rintro a ⟨N, hN, ha⟩
        exact ⟨N, hN, by rw [map_neg, mul_neg]; exact (canIntegral A d L).neg_mem ha⟩ }
  have hmem : r ∈ Algebra.adjoin L (originGens A d L : Set Γ(G.left, U)) := by
    rw [originGens_adjoin_top A d L]; trivial
  have hadj : ∀ x ∈ Algebra.adjoin L (originGens A d L : Set Γ(G.left, U)), x ∈ S := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro g hg
      refine ⟨1, one_ne_zero, ?_⟩
      rw [Nat.cast_one, map_one, one_mul]
      exact germ_originGens_mem A d L (Subring.subset_closure hg)
    · intro c
      obtain ⟨N, hN, hNc⟩ := exists_int_mul_mem_integers L c
      refine ⟨N, hN, ?_⟩
      change stalkBaseMap L G (N : L) * (G.left.presheaf.germ U _ he).hom (chartBaseMap L U c) ∈ _
      rw [germ_chartBaseMap, ← map_mul]
      exact Subring.subset_closure (Or.inl ⟨_, hNc, rfl⟩)
    · intro x y _ _ hx hy; exact S.add_mem hx hy
    · intro x y _ _ hx hy; exact S.mul_mem hx hy
  exact hadj r hmem

end GermSpanConcrete

section GermSpanAbstract2
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] tangentModule
variable (L : IntermediateField ℚ Closure) [NumberField L]

set_option maxHeartbeats 400000 in
/-- **Abstract Stage B core** on an opaque smooth group variety `G` over `L`: avoids unfolding
`arithObject`/`originOpen` under `respectTransparency false`. -/
theorem stalk_intClosure_lattice_span_abstract
    (G : FieldVariety L) [GrpObj G] [IsCommMonObj G]
    (hGsm : Smooth G.hom) (U : G.left.Opens) (hU : IsAffineOpen U)
    (he : identityPoint L G ∈ U) (p : ℕ)
    (R : Subring (identityStalk L G))
    (gens : Finset Γ(G.left, U))
    (hgens_eval : ∀ r ∈ gens, stalkEval L G ((G.left.presheaf.germ U _ he).hom r) = 0)
    (hR_int : ∀ c ∈ integralClosure ℤ L, stalkBaseMap L G c ∈ R)
    (hR_gen : R ≤ Subring.closure
      ({s | ∃ c ∈ integralClosure ℤ L, s = stalkBaseMap L G c} ∪
        {s | ∃ (k : ℕ), ∃ r ∈ gens,
          s = (identityStalkMap L ((𝟙 G) ^ (p ^ k))).hom ((G.left.presheaf.germ U _ he).hom r)}))
    (hR_clear : ∀ r : Γ(G.left, U), ∃ N : ℕ, N ≠ 0 ∧
      stalkBaseMap L G (N : L) * (G.left.presheaf.germ U _ he).hom r ∈ R) :
    ∀ v : Additive (tangent (closedPoint L) G),
      ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ stalkLattice L G
        (subringIntClosure R : Set (identityStalk L G)) := by
  let germU : Γ(G.left, U) →+* identityStalk L G := (G.left.presheaf.germ U (identityPoint L G) he).hom
  -- 1. Smoothness of Γ(G, U) over L
  have hAppSm : (G.hom.appLE ⊤ U le_top).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth G.hom hGsm ⟨⊤, isAffineOpen_top (numberBase L)⟩ ⟨U, hU⟩ le_top
  have hIsoSm : ((Scheme.ΓSpecIso (CommRingCat.of L)).inv).hom.Smooth :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have hBaseSm : (chartBaseMap L U).Smooth := hIsoSm.comp hAppSm
  let _ : Algebra L Γ(G.left, U) := (chartBaseMap L U).toAlgebra
  have : Algebra.Smooth L Γ(G.left, U) := hBaseSm.toAlgebra
  have : Algebra.FinitePresentation L Γ(G.left, U) := Algebra.Smooth.finitePresentation
  -- 2. Localization of Γ(G, U) at p₀ = primeIdealOf ⟨e, he⟩ gives identityStalk L G
  let _ : Algebra Γ(G.left, U) (identityStalk L G) := germU.toAlgebra
  have hLocStalk : IsLocalization.AtPrime (identityStalk L G)
      (hU.primeIdealOf ⟨identityPoint L G, he⟩).asIdeal :=
    hU.isLocalization_stalk ⟨identityPoint L G, he⟩
  set p₀ : Ideal Γ(G.left, U) := (hU.primeIdealOf ⟨identityPoint L G, he⟩).asIdeal
  have : p₀.IsPrime := (hU.primeIdealOf ⟨identityPoint L G, he⟩).isPrime
  have : Algebra.IsSmoothAt L p₀ := inferInstance
  -- Characterize p₀ as ker(evU)
  let evU : Γ(G.left, U) →ₐ[L] L :=
    { toRingHom := (stalkEval L G).comp germU
      commutes' := fun c => by
        change stalkEval L G (germU (chartBaseMap L U c)) = c
        rw [germ_chartBaseMap, stalkEval_baseScalar] }
  have hp₀_iff : ∀ r : Γ(G.left, U), r ∈ p₀ ↔ evU r = 0 := by
    intro r
    have h1 : r ∈ p₀ ↔ germU r ∈ IsLocalRing.maximalIdeal (identityStalk L G) := by
      have := IsLocalization.AtPrime.map_eq_maximalIdeal p₀ (identityStalk L G)
      constructor
      · intro hr
        rw [← this]
        exact Ideal.mem_map_of_mem _ hr
      · intro hr
        rw [← this] at hr
        have hunder := IsLocalization.AtPrime.under_maximalIdeal (S := identityStalk L G) p₀
        rw [← hunder]
        exact Ideal.mem_comap.mpr (this ▸ hr)
    rw [h1]
    constructor
    · intro hr
      by_contra hne
      have hu : IsUnit (germU r) := by
        by_contra hnu
        exact hne (by
          have : stalkEval L G (germU r) = 0 := by
            have hker : RingHom.ker (stalkEval L G) = IsLocalRing.maximalIdeal (identityStalk L G) := by
              apply IsLocalRing.eq_maximalIdeal
              exact RingHom.ker_isMaximal_of_surjective (stalkEval L G) (fun c =>
                ⟨stalkBaseMap L G c, stalkEval_baseScalar L c⟩)
            rw [← RingHom.mem_ker, hker]
            exact hr
          exact this)
      exact (IsLocalRing.mem_maximalIdeal _).mp hr hu
    · intro hr
      have hker : RingHom.ker (stalkEval L G) = IsLocalRing.maximalIdeal (identityStalk L G) := by
        apply IsLocalRing.eq_maximalIdeal
        exact RingHom.ker_isMaximal_of_surjective (stalkEval L G) (fun c =>
          ⟨stalkBaseMap L G c, stalkEval_baseScalar L c⟩)
      rw [← hker, RingHom.mem_ker]
      exact hr
  -- 3. Standard étale presentation on Localization.Away f for some f ∉ p₀
  obtain ⟨f, hfp₀, n, hAlgMv, hTower, hStd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := L) (p := p₀)
  let _ := hAlgMv
  have _ := hTower
  have _ := hStd
  obtain ⟨P⟩ := hStd.nonempty_standardEtalePresentation
  -- Lift evU to B = Localization.Away f
  have hfev : IsUnit (evU f) := isUnit_iff_ne_zero.mpr (fun h => hfp₀ ((hp₀_iff f).mpr h))
  let evB : Localization.Away f →ₐ[L] L :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := evU) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow]; exact hfev.pow k)
  have hevB_map : ∀ r : Γ(G.left, U), evB (algebraMap Γ(G.left, U) (Localization.Away f) r) = evU r :=
    fun r => by rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
  -- Also lift germU to B →+* identityStalk L G
  have hf_unit_stalk : IsUnit (germU f) :=
    IsLocalization.map_units (M := p₀.primeCompl) (identityStalk L G) ⟨f, hfp₀⟩
  let toStalk : Localization.Away f →+* identityStalk L G :=
    IsLocalization.lift (M := Submonoid.powers f) (g := germU) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow]; exact hf_unit_stalk.pow k)
  have htoStalk_map : ∀ r : Γ(G.left, U),
      toStalk (algebraMap Γ(G.left, U) (Localization.Away f) r) = germU r :=
    fun r => IsLocalization.lift_eq _ r
  have hev_toStalk : ∀ b : Localization.Away f, stalkEval L G (toStalk b) = evB b := by
    intro b
    have hcomp : (stalkEval L G).comp toStalk = evB.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      refine RingHom.ext fun r => ?_
      change stalkEval L G (toStalk (algebraMap _ _ r)) = evB (algebraMap _ _ r)
      rw [htoStalk_map, hevB_map]; rfl
    exact RingHom.congr_fun hcomp b
  -- 4. Build τ_B : B →ₐ[L] MvPowerSeries (Fin n) L and lift to τ : identityStalk L G →+* MvPowerSeries (Fin n) L
  let τB : Localization.Away f →ₐ[L] MvPowerSeries (Fin n) L := standardEtaleTaylor P evB
  let τU : Γ(G.left, U) →+* MvPowerSeries (Fin n) L :=
    τB.toRingHom.comp (algebraMap Γ(G.left, U) (Localization.Away f))
  have hτU_cc : ∀ r : Γ(G.left, U), constantCoeff (τU r) = evU r := fun r => by
    change constantCoeff (τB (algebraMap _ _ r)) = evU r
    rw [standardEtaleTaylor_constantCoeff, hevB_map]
  let τ : identityStalk L G →+* MvPowerSeries (Fin n) L :=
    IsLocalization.lift (M := p₀.primeCompl) (g := τU) (by
      rintro ⟨r, hr⟩
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hτU_cc]
      exact isUnit_iff_ne_zero.mpr (fun h => hr ((hp₀_iff r).mpr h)))
  have hτ_germ : ∀ r : Γ(G.left, U), τ (germU r) = τU r := fun r => IsLocalization.lift_eq _ r
  have hτ_toStalk : ∀ b : Localization.Away f, τ (toStalk b) = τB b := by
    intro b
    have hcomp : τ.comp toStalk = τB.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      refine RingHom.ext fun r => ?_
      change τ (toStalk (algebraMap _ _ r)) = τB (algebraMap _ _ r)
      rw [htoStalk_map, hτ_germ]; rfl
    exact RingHom.congr_fun hcomp b
  have hτ_base : ∀ c : L, τ (stalkBaseMap L G c) = C c := fun c => by
    rw [← germ_chartBaseMap L U he c]
    change τ (germU (chartBaseMap L U c)) = C c
    rw [hτ_germ]
    change τB (algebraMap L (Localization.Away f) c) = C c
    exact τB.commutes c
  have hτ_cc : ∀ s : identityStalk L G, constantCoeff (τ s) = stalkEval L G s := by
    intro s
    have hcomp : constantCoeff.comp τ = stalkEval L G := by
      apply IsLocalization.ringHom_ext p₀.primeCompl
      refine RingHom.ext fun r => ?_
      change constantCoeff (τ (germU r)) = evU r
      rw [hτ_germ, hτU_cc]
    exact RingHom.congr_fun hcomp s
  let O : Subring L := (integralClosure ℤ L).toSubring
  have hden : ∀ x : L, ∃ N : ℕ, N ≠ 0 ∧ (N : L) * x ∈ O := exists_int_mul_mem_integers L
  have hτ_geom : ∀ s : identityStalk L G, τ s ∈ geomSeries O := by
    intro s
    obtain ⟨⟨a, b, hb⟩, hs⟩ := IsLocalization.surj p₀.primeCompl s
    have hmul : τ s * τ (germU b) = τ (germU a) := by
      rw [← map_mul]; exact congrArg τ hs
    have hba : τ (germU b) ∈ geomSeries O := by
      rw [hτ_germ]; exact standardEtaleTaylor_mem_geomSeries O hden P evB _
    have haa : τ (germU a) ∈ geomSeries O := by
      rw [hτ_germ]; exact standardEtaleTaylor_mem_geomSeries O hden P evB _
    have hbcc : constantCoeff (τ (germU b)) ≠ 0 := by
      rw [hτ_germ, hτU_cc]; exact fun h => hb ((hp₀_iff b).mpr h)
    have hseq : τ s = τ (germU a) * (τ (germU b))⁻¹ := by
      rw [← hmul, mul_assoc, MvPowerSeries.mul_inv_cancel _ hbcc, mul_one]
    rw [hseq]
    exact Subring.mul_mem _ haa (inv_mem_geomSeries O hden hba hbcc)
  -- 5. Build the n tangent vectors t_j and show they span T_0(G)
  have h1_fst : ∀ r : Γ(G.left, U),
      (tangentRingHom L hU he (1 : tangent (closedPoint L) G) r).fst = evU r := fun r => by
    have := congrArg TrivSqZeroExt.fst (stalkRingHom_germ L hU he (1 : tangent (closedPoint L) G) r)
    exact this.symm
  let tVec : Fin n → tangent (closedPoint L) G := fun j =>
    (tangentOfRingHom L hU he ((truncDual j).comp τU)
      (RingHom.ext fun c => by
        change truncDual j (τB (algebraMap L (Localization.Away f) c)) = TrivSqZeroExt.inl c
        rw [τB.commutes]
        exact truncDual_C j c)
      (RingHom.ext fun r => by
        change (truncDual j (τU r)).fst = (tangentRingHom L hU he (1 : tangent (closedPoint L) G) r).fst
        rw [truncDual_fst, hτU_cc, h1_fst])).1
  have htVec_ring : ∀ j, tangentRingHom L hU he (tVec j) = (truncDual j).comp τU := fun j =>
    (tangentOfRingHom L hU he _ _ _).2
  have htVec_stalk : ∀ j (s : identityStalk L G),
      stalkRingHom L (tVec j) s = truncDual j (τ s) := by
    intro j s
    have hcomp : stalkRingHom L (tVec j) = (truncDual j).comp τ := by
      apply IsLocalization.ringHom_ext p₀.primeCompl
      refine RingHom.ext fun r => ?_
      change stalkRingHom L (tVec j) (germU r) = truncDual j (τ (germU r))
      rw [stalkRingHom_germ L hU he (tVec j) r, htVec_ring j, hτ_germ]
      rfl
    exact RingHom.congr_fun hcomp s
  have htVec_deriv : ∀ j (s : identityStalk L G),
      stalkDeriv L G (Additive.ofMul (tVec j)) s = coeff (Finsupp.single j 1) (τ s) :=
    fun j s => (congrArg TrivSqZeroExt.snd (htVec_stalk j s)).trans (truncDual_snd j (τ s))
  -- Coordinate stalks x_i : identityStalk L G
  let xVar : Fin n → identityStalk L G := fun i =>
    toStalk (algebraMap (MvPolynomial (Fin n) L) (Localization.Away f) (MvPolynomial.X i))
  have hτ_xVar : ∀ i : Fin n, τ (xVar i) = C (stalkEval L G (xVar i)) + MvPowerSeries.X i := fun i => by
    change τ (toStalk _) = _
    rw [hτ_toStalk, standardEtaleTaylor_algebraMap, standardEtaleBaseMap_X, hev_toStalk]
  have htVec_xVar : ∀ i j : Fin n,
      stalkDeriv L G (Additive.ofMul (tVec j)) (xVar i) = if i = j then 1 else 0 := fun i j => by
    rw [htVec_deriv, hτ_xVar, map_add, MvPowerSeries.coeff_C,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add, MvPowerSeries.coeff_X]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (fun h => hij (by simpa [Finsupp.single_eq_single_iff] using h.symm))]
  -- Every tangent vector v is a linear combination of tVec j
  have hspan_tVec : ∀ v : Additive (tangent (closedPoint L) G),
      v = ∑ j : Fin n, stalkDeriv L G v (xVar j) • Additive.ofMul (tVec j) := by
    intro v
    set w := v - ∑ j : Fin n, stalkDeriv L G v (xVar j) • Additive.ofMul (tVec j)
    suffices hw : w = 0 by exact sub_eq_zero.mp hw
    -- Show stalkRingHom L w.toMul = stalkRingHom L 1 on B = Localization.Away f
    let ψ₁ : Localization.Away f →ₐ[L] DualNumber L :=
      { toRingHom := (stalkRingHom L w.toMul).comp toStalk
        commutes' := fun c => by
          change stalkRingHom L w.toMul (toStalk (algebraMap Γ(G.left, U) _ (chartBaseMap L U c))) = _
          rw [htoStalk_map, stalkRingHom_germ L hU he w.toMul (chartBaseMap L U c),
            tangentRingHom_chartBaseMap]
          rfl }
    let ψ₂ : Localization.Away f →ₐ[L] DualNumber L :=
      { toRingHom := (stalkRingHom L (1 : tangent (closedPoint L) G)).comp toStalk
        commutes' := fun c => by
          change stalkRingHom L (1 : tangent (closedPoint L) G)
            (toStalk (algebraMap Γ(G.left, U) _ (chartBaseMap L U c))) = _
          rw [htoStalk_map, stalkRingHom_germ L hU he _ (chartBaseMap L U c),
            tangentRingHom_chartBaseMap]
          rfl }
    have hψ_eq : ψ₁ = ψ₂ := by
      refine standardEtale_dualHom_eq_of_vars P evB ψ₁ ψ₂ (fun i => ?_)
        (fun b => by
          change (stalkRingHom L w.toMul (toStalk b)).fst = evB b
          rw [stalkRingHom_fst, hev_toStalk])
        (fun b => by
          change (stalkRingHom L (1 : tangent (closedPoint L) G) (toStalk b)).fst = evB b
          rw [stalkRingHom_fst, hev_toStalk])
      apply TrivSqZeroExt.ext
      · change (stalkRingHom L w.toMul (xVar i)).fst = (stalkRingHom L 1 (xVar i)).fst
        rw [stalkRingHom_fst, stalkRingHom_fst]
      · change stalkDeriv L G w (xVar i) = stalkDeriv L G 0 (xVar i)
        rw [map_zero, Pi.zero_apply]
        simp only [w, map_sub, map_sum, LinearMap.map_smul, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, htVec_xVar]
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (Ne.symm hji), mul_zero])
          (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, mul_one, sub_self]
    have hring_U : tangentRingHom L hU he w.toMul =
        tangentRingHom L hU he (1 : tangent (closedPoint L) G) := by
      refine RingHom.ext fun r => ?_
      have h := AlgHom.congr_fun hψ_eq (algebraMap Γ(G.left, U) (Localization.Away f) r)
      change stalkRingHom L w.toMul (toStalk (algebraMap _ _ r)) =
        stalkRingHom L 1 (toStalk (algebraMap _ _ r)) at h
      rw [htoStalk_map, stalkRingHom_germ L hU he, stalkRingHom_germ L hU he] at h
      exact h
    apply Additive.toMul.injective
    rw [toMul_zero]
    apply Subtype.ext
    apply Over.OverMorphism.ext
    rw [← liftToAffine_fac L hU w.toMul.1 (tangent_mem_open L he w.toMul),
      ← liftToAffine_fac L hU (1 : tangent (closedPoint L) G).1 (tangent_mem_open L he 1),
      ← spec_map_tangentRingHom L hU he, ← spec_map_tangentRingHom L hU he, hring_U]
  -- 6. [p]-compatibility: τ ∘ [p]^* = subst Pseq ∘ τ
  let pStalk : identityStalk L G →+* identityStalk L G :=
    (identityStalkMap L ((𝟙 G) ^ p)).hom
  let Pseq : Fin n → MvPowerSeries (Fin n) L := fun i =>
    τ (pStalk (xVar i)) - C (stalkEval L G (xVar i))
  have hPseq_geom : ∀ i, Pseq i ∈ geomSeries O := fun i =>
    Subring.sub_mem _ (hτ_geom _) (C_mem_geomSeries O hden _)
  have hPseq_cc : ∀ i, constantCoeff (Pseq i) = 0 := fun i => by
    simp only [Pseq, pStalk, map_sub, hτ_cc, constantCoeff_C, stalkEval_map, sub_self]
  have hPseq_lin : ∀ i j, coeff (Finsupp.single j 1) (Pseq i) ∈ O := fun i j => by
    simp only [Pseq, map_sub, MvPowerSeries.coeff_C,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
    rw [← htVec_deriv j (pStalk (xVar i)), stalkDeriv_pow, nsmul_eq_mul, htVec_xVar]
    split_ifs
    · rw [mul_one]; exact natCast_mem O p
    · rw [mul_zero]; exact O.zero_mem
  have hsubP : MvPowerSeries.HasSubst Pseq := MvPowerSeries.hasSubst_of_constantCoeff_zero hPseq_cc
  have hτ_p_comm : ∀ s : identityStalk L G,
      τ (pStalk s) = MvPowerSeries.subst Pseq (τ s) := by
    let φ₁ : Localization.Away f →ₐ[L] MvPowerSeries (Fin n) L :=
      { toRingHom := (τ.comp pStalk).comp toStalk
        commutes' := fun c => by
          change τ (pStalk (toStalk (algebraMap Γ(G.left, U) _ (chartBaseMap L U c)))) = C c
          rw [htoStalk_map, germ_chartBaseMap, identityStalkMap_baseScalar, hτ_base] }
    let φ₂ : Localization.Away f →ₐ[L] MvPowerSeries (Fin n) L :=
      (MvPowerSeries.substAlgHom hsubP).comp τB
    have hφ_eq : φ₁ = φ₂ := by
      refine standardEtale_hom_unique P evB φ₁ φ₂ (fun i => ?_) ?_ ?_ (fun i => ?_)
      · change τ (pStalk (xVar i)) =
          (MvPowerSeries.substAlgHom hsubP) (τB (algebraMap (MvPolynomial (Fin n) L) _ (MvPolynomial.X i)))
        rw [standardEtaleTaylor_algebraMap, standardEtaleBaseMap_X, map_add,
          MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X hsubP,
          ← hev_toStalk]
        change τ (pStalk (xVar i)) = C (stalkEval L G (xVar i)) + (τ (pStalk (xVar i)) - C (stalkEval L G (xVar i)))
        ring
      · change constantCoeff (τ (pStalk (toStalk P.x))) = evB P.x
        rw [hτ_cc, show stalkEval L G (pStalk (toStalk P.x)) = stalkEval L G (toStalk P.x) from
          stalkEval_map L _ _, hev_toStalk]
      · change constantCoeff ((MvPowerSeries.substAlgHom hsubP) (τB P.x)) = evB P.x
        have hdecomp : τB P.x = C (evB P.x) + (τB P.x - C (evB P.x)) := by ring
        rw [hdecomp, map_add, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, map_add,
          constantCoeff_C, MvPowerSeries.constantCoeff_subst_eq_zero hsubP hPseq_cc
            (by rw [map_sub, standardEtaleTaylor_constantCoeff, constantCoeff_C, sub_self]),
          add_zero]
      · change constantCoeff (τ (pStalk (xVar i))) = evB _
        rw [hτ_cc, show stalkEval L G (pStalk (xVar i)) = stalkEval L G (xVar i) from
          stalkEval_map L _ _, hev_toStalk]
    have hstalk_eq : τ.comp pStalk = (MvPowerSeries.substAlgHom hsubP).toRingHom.comp τ := by
      apply IsLocalization.ringHom_ext p₀.primeCompl
      refine RingHom.ext fun r => ?_
      have h := AlgHom.congr_fun hφ_eq (algebraMap Γ(G.left, U) (Localization.Away f) r)
      change τ (pStalk (toStalk (algebraMap _ _ r))) =
        (MvPowerSeries.substAlgHom hsubP) (τB (algebraMap _ _ r)) at h
      rw [htoStalk_map] at h
      change τ (pStalk (germU r)) = (MvPowerSeries.substAlgHom hsubP) (τ (germU r))
      rw [hτ_germ]; exact h
    intro s
    have hs := RingHom.congr_fun hstalk_eq s
    change τ (pStalk s) = (MvPowerSeries.substAlgHom hsubP) (τ s) at hs
    rwa [MvPowerSeries.coe_substAlgHom] at hs
  -- 7. Simultaneous rescaling by ONE M ≠ 0
  obtain ⟨M, hM, hMgens, hMP⟩ := exists_rescale_intSeries_and_subst O gens
    (g := fun r => τ (germU r))
    (fun r _ => hτ_geom _)
    (fun r hr => by
      rw [hτ_cc, hgens_eval r hr]; exact O.zero_mem)
    hPseq_geom hPseq_cc hPseq_lin
  let τM : identityStalk L G →+* MvPowerSeries (Fin n) L :=
    (rescale (fun _ => (M : L))).comp τ
  let Pseq' : Fin n → MvPowerSeries (Fin n) L := fun i =>
    C ((M : L)⁻¹) * rescale (fun _ => (M : L)) (Pseq i)
  have hPseq'_cc : ∀ i, constantCoeff (Pseq' i) = 0 := fun i => by
    simp only [Pseq', map_mul, constantCoeff_rescale_const, hPseq_cc i, mul_zero]
  have hτM_p : ∀ s : identityStalk L G, τM (pStalk s) = MvPowerSeries.subst Pseq' (τM s) := fun s => by
    change rescale (fun _ => (M : L)) (τ (pStalk s)) = _
    rw [hτ_p_comm, rescale_subst_comm hPseq_cc M hM]
    rfl
  have hτM_pow : ∀ (k : ℕ) (s : identityStalk L G),
      τM s ∈ intSeries O → τM ((identityStalkMap L ((𝟙 G) ^ (p ^ k))).hom s) ∈ intSeries O := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [identityStalkMap_congr L (show (𝟙 G) ^ (p ^ 0) = 𝟙 G by rw [pow_zero, pow_one]),
        identityStalkMap_id]
      exact hs
    | succ k ih =>
      intro s hs
      have hpow : (𝟙 G) ^ (p ^ (k + 1)) = ((𝟙 G) ^ p) ≫ ((𝟙 G) ^ (p ^ k)) := by
        rw [MonObj.comp_pow, Category.comp_id, ← pow_mul, ← pow_succ']
      rw [identityStalkMap_congr L hpow, identityStalkMap_comp, CommRingCat.comp_apply]
      have h1 := ih s hs
      change τM (pStalk _) ∈ intSeries O
      rw [hτM_p]
      exact subst_mem_intSeries O hPseq'_cc hMP h1
  have hτM_can : ∀ s ∈ R, τM s ∈ intSeries O := by
    have hle : Subring.closure
        ({s | ∃ c ∈ integralClosure ℤ L, s = stalkBaseMap L G c} ∪
          {s | ∃ (k : ℕ), ∃ r ∈ gens,
            s = (identityStalkMap L ((𝟙 G) ^ (p ^ k))).hom (germU r)}) ≤
        (intSeries O).comap τM := by
      rw [Subring.closure_le]
      rintro s (⟨c, hc, rfl⟩ | ⟨k, r, hr, rfl⟩)
      · change rescale (fun _ => (M : L)) (τ (stalkBaseMap L G c)) ∈ intSeries O
        rw [hτ_base]
        exact rescale_mem_intSeries O (natCast_mem O M) (C_mem_intSeries O hc)
      · exact hτM_pow k (germU r) (hMgens r hr)
    exact fun s hs => hle (hR_gen hs)
  -- 8. Apply 1-variable descent along each coordinate line j to every s ∈ subringIntClosure R
  have hM_mem : ∀ j : Fin n,
      M • Additive.ofMul (tVec j) ∈
        stalkLattice L G (subringIntClosure R : Set (identityStalk L G)) := by
    intro j s hs
    change stalkDeriv L G (M • Additive.ofMul (tVec j)) s ∈ integralClosure ℤ L
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, htVec_deriv]
    have hcoeff1 : (M : L) * coeff (Finsupp.single j 1) (τ s) =
        PowerSeries.coeff 1 (lineRestrict j (τM s)) := by
      rw [lineRestrict_coeff]
      change _ = coeff (Finsupp.single j 1) (rescale (fun _ => (M : L)) (τ s))
      rw [coeff_rescale_const, Finsupp.degree_single, pow_one]
    rw [hcoeff1]
    obtain ⟨⟨a, b, hb⟩, hsab⟩ := IsLocalization.surj p₀.primeCompl s
    obtain ⟨Na, hNa, hNga⟩ := hR_clear a
    obtain ⟨Nb, hNb, hNgb⟩ := hR_clear b
    set N := Na * Nb
    have hN : N ≠ 0 := mul_ne_zero hNa hNb
    set a' : identityStalk L G := stalkBaseMap L G (N : L) * germU a
    set b' : identityStalk L G := stalkBaseMap L G (N : L) * germU b
    have ha'_can : a' ∈ R := by
      have : a' = stalkBaseMap L G (Nb : L) * (stalkBaseMap L G (Na : L) * germU a) := by
        simp only [a', N, Nat.cast_mul, map_mul]; ring
      rw [this]
      exact R.mul_mem (hR_int Nb (natCast_mem _ Nb)) hNga
    have hb'_can : b' ∈ R := by
      have : b' = stalkBaseMap L G (Na : L) * (stalkBaseMap L G (Nb : L) * germU b) := by
        simp only [b', N, Nat.cast_mul, map_mul]; ring
      rw [this]
      exact R.mul_mem (hR_int Na (natCast_mem _ Na)) hNgb
    have hmul' : b' * s = a' := by
      simp only [a', b', mul_assoc]
      rw [mul_comm (germU b) s]
      exact congrArg (stalkBaseMap L G (N : L) * ·) hsab
    have hb'_ev : stalkEval L G b' ≠ 0 := by
      simp only [b', map_mul, stalkEval_baseScalar]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hN) (fun h => hb ((hp₀_iff b).mpr h))
    let ιO : NumberField.RingOfIntegers L →+* L := algebraMap (NumberField.RingOfIntegers L) L
    have htoO : ∀ φ ∈ intSeries O, ∃ ψ : PowerSeries (NumberField.RingOfIntegers L),
        ψ.map ιO = lineRestrict j φ := fun φ hφ => by
      refine ⟨PowerSeries.mk fun k => ⟨coeff (Finsupp.single j k) φ, hφ _⟩, PowerSeries.ext fun k => ?_⟩
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, lineRestrict_coeff]; rfl
    obtain ⟨ψa, hψa⟩ := htoO (τM a') (hτM_can a' ha'_can)
    obtain ⟨ψb, hψb⟩ := htoO (τM b') (hτM_can b' hb'_can)
    have hψb_ne : ψb ≠ 0 := by
      intro h0
      have hcc := congrArg PowerSeries.constantCoeff hψb
      rw [h0, map_zero, lineRestrict_constantCoeff] at hcc
      change 0 = constantCoeff (rescale (fun _ => (M : L)) (τ b')) at hcc
      rw [constantCoeff_rescale_const, hτ_cc] at hcc
      exact hb'_ev hcc.symm
    have hψab : ψb.map ιO * lineRestrict j (τM s) = ψa.map ιO := by
      rw [hψb, hψa, ← map_mul, ← map_mul, hmul']
    obtain ⟨Qps', hQps'_monic, hQps'_eval⟩ := exists_monic_lift_powerSeries ιO R
      ((lineRestrict j).comp τM) (fun c hc => htoO (τM c) (hτM_can c hc)) hs
    have hmem_range := coeff_mem_of_powerSeries_integral (R := NumberField.RingOfIntegers L) (K := L)
      hψb_ne hψab hQps'_monic hQps'_eval 1
    obtain ⟨r, hr⟩ := hmem_range
    rw [← hr]
    exact r.2
  -- 9. Combine hspan_tVec and hM_mem to span all of T_0(G)
  intro v
  obtain ⟨N, hN, hNcoeff⟩ := exists_common_nat_mul_mem_integers L (Finset.univ : Finset (Fin n))
    (fun j => stalkDeriv L G v (xVar j))
  refine ⟨N * M, mul_ne_zero hN hM, ?_⟩
  have hsum : (N * M) • v =
      ∑ j : Fin n, ((N : L) * stalkDeriv L G v (xVar j)) • (M • Additive.ofMul (tVec j)) := by
    conv_lhs => rw [hspan_tVec v]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, smul_comm M (stalkDeriv L G v (xVar j)),
      ← Nat.cast_smul_eq_nsmul L N, ← mul_smul]
  rw [hsum]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  have hcj : (N : L) * stalkDeriv L G v (xVar j) ∈ integralClosure ℤ L :=
    hNcoeff j (Finset.mem_univ j)
  intro s hs
  rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  exact (integralClosure ℤ L).mul_mem hcj (hM_mem j s hs)

end GermSpanAbstract2

section GermSpanInst
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L]

/-- **Stage B core**: `stalkLattice L D_0 intClosureStalk` spans `T_0(D_0)` over `L`. -/
theorem intClosureStalk_lattice_span :
    ∀ v : Additive (tangent (closedPoint L) (arithObject A d L 0)),
      ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ stalkLattice L (arithObject A d L 0)
        (intClosureStalk A d L : Set (identityStalk L (arithObject A d L 0))) :=
  stalk_intClosure_lattice_span_abstract L (arithObject A d L 0) (arithmetic_smooth A d L 0)
    (originOpen A d L 0) (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0) p
    (canIntegral A d L) (originGens A d L) (originGens_eval_zero A d L)
    (fun c hc => Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))
    (by
      rw [canIntegral, integralStalkSubring, Subring.closure_le]
      rintro s (⟨c, hc, rfl⟩ | ⟨k, r, hr, rfl⟩)
      · exact Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩)
      · rw [originGens_eval_zero A d L r hr, map_zero, sub_zero]
        exact Subring.subset_closure (Or.inr ⟨k, r, hr, rfl⟩))
    (exists_nat_mul_germ_mem_canIntegral A d L)

end GermSpanInst

section GermTowerSpecs
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

/-- **Stage B main theorem**: every `intGermTowerLattice n` spans `T_0(D_0)` over `L`. -/
theorem intGermTower_span (n : ℕ) (v : TT) :
    ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ intGermTowerLattice A d L eq n := by
  obtain ⟨m, hm, hmv⟩ := intClosureStalk_lattice_span A d L v
  refine ⟨m, hm, ?_⟩
  have h0 : m • v ∈ intGermTowerLattice A d L eq 0 := intClosureStalk_lattice_le A d L eq hmv
  induction n with
  | zero => exact h0
  | succ n ih => exact intGermTower_mono A d L eq n ih

omit [NumberField L] in
/-- **The integral germ lattices are `𝒪_L`-stable.** -/
theorem intGermTower_smul_mem (n : ℕ) {c : L} (hc : c ∈ integralClosure ℤ L) {x : TT}
    (hx : x ∈ intGermTowerLattice A d L eq n) : c • x ∈ intGermTowerLattice A d L eq n := by
  intro s hs
  change stalkDeriv L _ (tangentLinearMap L (canMap A d L eq n) (c • x)) s ∈ _
  rw [LinearMap.map_smul, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  exact (integralClosure ℤ L).mul_mem hc (hx s hs)

/-- **Step-exponent balance on `intGermTowerLattice`.** -/
theorem intGermTower_balance (n : ℕ) :
    Finite (intGermTowerLattice A d L eq (n + 1) ⧸
      (intGermTowerLattice A d L eq n).addSubgroupOf (intGermTowerLattice A d L eq (n + 1))) ∧
    Finite (intGermTowerLattice A d L eq n ⧸
      (smulSubgroup p (intGermTowerLattice A d L eq (n + 1))).addSubgroupOf
        (intGermTowerLattice A d L eq n)) ∧
    ∃ a b : ℕ,
      Nat.card (intGermTowerLattice A d L eq (n + 1) ⧸
        (intGermTowerLattice A d L eq n).addSubgroupOf (intGermTowerLattice A d L eq (n + 1))) =
        p ^ a ∧
      Nat.card (intGermTowerLattice A d L eq n ⧸
        (smulSubgroup p (intGermTowerLattice A d L eq (n + 1))).addSubgroupOf
          (intGermTowerLattice A d L eq n)) = p ^ b ∧
      a + b = Module.finrank L TT * Module.finrank ℚ L := by
  have : Module.Finite ℚ TT := tangent_finiteQ A d L eq
  have : Module.Finite ℤ (intGermTowerLattice A d L eq 0) := intGermTower_fg A d L eq 0
  obtain ⟨hfin0, hcard0⟩ := fullRank_lattice_mod_p_card (p := p) (intGermTowerLattice A d L eq 0)
    (intGermTower_span A d L eq 0)
  have hfinrank : Module.finrank ℚ TT = Module.finrank L TT * Module.finrank ℚ L := by
    rw [mul_comm]
    exact (Module.finrank_mul_finrank ℚ L _).symm
  rw [hfinrank] at hcard0
  have htf : ∀ x : TT, p • x = 0 → x = 0 := by
    intro x hx
    have h0 : (p : L) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact chain_step_exp_balance htf (intGermTowerLattice A d L eq) (intGermTower_mono A d L eq)
    (intGermTower_p A d L eq) _ hcard0 n

/-- The integral germ step exponent `log_p [L_{n+1}^{germ} : L_n^{germ}]`. -/
def intGermStepExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (intGermTowerLattice A d L eq (n + 1) ⧸
    (intGermTowerLattice A d L eq n).addSubgroupOf (intGermTowerLattice A d L eq (n + 1))))

/-- The integral germ dual exponent `log_p [L_n^{germ} : p L_{n+1}^{germ}]`. -/
def intGermDualExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (intGermTowerLattice A d L eq n ⧸
    (smulSubgroup p (intGermTowerLattice A d L eq (n + 1))).addSubgroupOf
      (intGermTowerLattice A d L eq n)))

/-- **`intGermStepExp n + intGermDualExp n = dim_ℚ T_0(D_0)`**, with exact indices. -/
theorem intGermTower_exponent_spec (n : ℕ) :
    Nat.card (intGermTowerLattice A d L eq (n + 1) ⧸
        (intGermTowerLattice A d L eq n).addSubgroupOf (intGermTowerLattice A d L eq (n + 1))) =
      p ^ intGermStepExp A d L eq n ∧
    Nat.card (intGermTowerLattice A d L eq n ⧸
        (smulSubgroup p (intGermTowerLattice A d L eq (n + 1))).addSubgroupOf
          (intGermTowerLattice A d L eq n)) = p ^ intGermDualExp A d L eq n ∧
    intGermStepExp A d L eq n + intGermDualExp A d L eq n =
      Module.finrank L TT * Module.finrank ℚ L := by
  obtain ⟨-, -, a, b, ha, hb, hab⟩ := intGermTower_balance A d L eq n
  have one : 1 < p := (Fact.out : p.Prime).one_lt
  have ea : intGermStepExp A d L eq n = a := by unfold intGermStepExp; rw [ha, Nat.log_pow one]
  have eb : intGermDualExp A d L eq n = b := by unfold intGermDualExp; rw [hb, Nat.log_pow one]
  rw [ea, eb]
  exact ⟨ha, hb, hab⟩

/-- **The step index of the `ℤ`-dual integral germ tower:**
`#(L_n^{germ,∨} ⧸ L_{n+1}^{germ,∨}) = p ^ intGermStepExp n`. -/
theorem intGermZDual_step_card (n : ℕ) :
    Nat.card (zDualLattice (intGermTowerLattice A d L eq n) ⧸
      (zDualLattice (intGermTowerLattice A d L eq (n + 1))).addSubgroupOf
        (zDualLattice (intGermTowerLattice A d L eq n))) = p ^ intGermStepExp A d L eq n := by
  have : Module.Finite ℚ TT := tangent_finiteQ A d L eq
  have : Module.Finite ℤ (intGermTowerLattice A d L eq n) := intGermTower_fg A d L eq n
  have : Module.Finite ℤ (intGermTowerLattice A d L eq (n + 1)) :=
    intGermTower_fg A d L eq (n + 1)
  rw [zDual_quotient_card (intGermTowerLattice A d L eq n) (intGermTowerLattice A d L eq (n + 1))
    (intGermTower_span A d L eq n) (intGermTower_mono A d L eq n) (intGermTower_p A d L eq n)]
  exact (intGermTower_exponent_spec A d L eq n).1

/-- **The step index of the `𝒪_L`-dual integral germ tower:**
`#(L_n^{germ,*} ⧸ L_{n+1}^{germ,*}) = p ^ intGermStepExp n`. -/
theorem intGermLDual_step_card (n : ℕ) :
    Nat.card (intGermLDual A d L eq n ⧸
      (intGermLDual A d L eq (n + 1)).addSubgroupOf (intGermLDual A d L eq n)) =
      p ^ intGermStepExp A d L eq n := by
  obtain ⟨α, hα, δ, hδ, b, hb, hab⟩ := exists_codiff_coprime L p (Fact.out : p.Prime).ne_zero
  have e₁ := Nat.card_congr (Equiv.ofBijective _
    (alphaStep_bijective A d L hα hδ hb hab (intGermTower_p A d L eq n)))
  have e₂ := Nat.card_congr (Equiv.ofBijective _
    (traceDinvStep_bijective A d L (fun c hc x hx => intGermTower_smul_mem A d L eq n hc hx)
      (fun c hc x hx => intGermTower_smul_mem A d L eq (n + 1) hc hx)))
  rw [← e₁, e₂]
  exact intGermZDual_step_card A d L eq n

end GermTowerSpecs

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
