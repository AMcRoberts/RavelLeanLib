/- Ravel Project, various models
**Global formal tower stabilization, local-to-global `p`-power index sum, and Arakelov height law.**

Connects `IntegralFormalTowerStab.formal_tower_stabilizes` at all places `v ∣ p` of a number field
`F` directly to `LatticeCovolumeHeight.stepHeightDefect_dual_neg` and
`StepExponentStabilization.towerHeight_eventually_linear` / `towerHeight_bounded_of_balanced`:

* `adicInt_quot_pow_equiv`: `𝓞 F ⧸ v.asIdeal ^ k ≃+* 𝒪_v ⧸ 𝔪_v ^ k`, giving
  `Nat.card (𝒪_v ⧸ 𝔪_v ^ k) = (Ideal.absNorm v.asIdeal) ^ k`.
* `adicInt_quot_span_p_card`: for any prime `p` and `v : HeightOneSpectrum (𝓞 F)`,
  `Nat.card (𝒪_v ⧸ Ideal.span {(p : 𝒪_v)})` equals `(Ideal.absNorm v.asIdeal) ^ e_v`, and the
  product over all primes `v ∣ p` equals `p ^ [F : ℚ]` (`prod_adicInt_quot_p_card`).
* `pi_quot_smul_p_card`: `Nat.card ((σ → 𝒪_v) ⧸ p • (σ → 𝒪_v)) = (Nat.card (𝒪_v ⧸ (p))) ^ |σ|`.
* `global_formal_tower_height_stabilizes`: given at each `v ∣ p` an `IntFGL 𝒪_v (Fin g)` with a
  saturated nested chain of finite `p`-subgroups `H_v(n)` (`p • H_v(n+1) ≤ H_v(n)`), the global
  formal step exponent `e_step n` and dual exponent `e_dual n` satisfy:
  1. `e_step n + e_dual n = g * [F : ℚ]` at every level `n`;
  2. eventual constancy `e_step n = d_∞` and `e_dual n = dDual_∞` for all `n ≥ n₀`;
  3. for `g = 8`, exact forward/backward defect antisymmetry
     `stepHeightDefect F p (16 - r) d_∞ + stepHeightDefect F p r dDual_∞ = 0`,
     eventual linearity of `towerHeight F p (fun _ => 16 - r) e_step`, and constancy/boundedness
     at the exact balance `2 * d_∞ = (16 - r) * [F : ℚ]`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalTowerStab
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StepExponentStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries IsLocalRing IsDedekindDomain HeightOneSpectrum NumberField
open scoped BigOperators

section LocalQuotCard
variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Ov" => v.adicCompletionIntegers F
local notation "Kv" => v.adicCompletion F

private theorem val_global_eq (x : F) : Valued.v (algebraMap F Kv x) = v.valuation F x :=
  valuedAdicCompletion_eq_valuation' v x

private theorem adicInt_approx_pow (k : ℕ) (y : Ov) :
    ∃ a : 𝓞 F, algebraMap (𝓞 F) Ov a - y ∈ maximalIdeal Ov ^ k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
  have hϖ0 : (ϖ : Kv) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hvpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v ((ϖ : Kv) ^ k) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero k hϖ0))
  let γ : (WithZero (Multiplicative ℤ))ˣ := Units.mk0 _ hvpos.ne'
  have hopen : IsOpen {z : Kv | Valued.v (z - y.1) < γ.1} := by
    have hball : IsOpen {w : Kv | Valued.v w < γ.1} := by
      have h0 : {w : Kv | Valued.v w < γ.1} =
          {w : Kv | Valued.v.restrict w < Valued.v.restrict ((ϖ : Kv) ^ k)} := by
        ext w
        change Valued.v w < Valued.v ((ϖ : Kv) ^ k) ↔ _
        exact (Valuation.restrict_lt_iff _).symm
      rw [h0]
      exact Valued.isOpen_ball Kv (Valued.v.restrict ((ϖ : Kv) ^ k))
    simpa [Set.preimage] using hball.preimage (continuous_id.sub continuous_const)
  have hy_mem : y.1 ∈ {z : Kv | Valued.v (z - y.1) < γ.1} := by
    simpa [γ] using hvpos
  obtain ⟨x, hx⟩ := (denseRange_algebraMap F v).exists_mem_open hopen ⟨y.1, hy_mem⟩
  have hnear : Valued.v (algebraMap F Kv x - y.1) < γ.1 := hx
  have hγle : γ.1 ≤ 1 := by
    change Valued.v ((ϖ : Kv) ^ k) ≤ 1
    rw [map_pow]
    exact pow_le_one' ϖ.2 k
  have hint : v.valuation F x ≤ 1 := by
    rw [← val_global_eq v]
    have h := Valued.v.map_add_le (le_trans hnear.le hγle) (show Valued.v y.1 ≤ 1 from y.2)
    rwa [sub_add_cancel] at h
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hint γ
  rw [← val_global_eq v, map_sub] at ha
  refine ⟨a, (adicInt_mem_pow_iff v hϖ k _).mpr ?_⟩
  have hsub : (algebraMap (𝓞 F) Ov a - y : Ov).1 =
      (algebraMap F Kv (algebraMap (𝓞 F) F a) - algebraMap F Kv x) +
        (algebraMap F Kv x - y.1) := by
    change algebraMap F Kv (algebraMap (𝓞 F) F a) - y.1 = _
    ring
  rw [hsub]
  have hlt := Valued.v.map_add_lt ha hnear
  simpa [γ, map_pow] using hlt.le

/-- **Ring isomorphism `𝓞 F ⧸ v.asIdeal ^ k ≃+* 𝒪_v ⧸ 𝔪_v ^ k`.** -/
def adicInt_quot_pow_equiv (k : ℕ) :
    (𝓞 F ⧸ v.asIdeal ^ k) ≃+* (Ov ⧸ maximalIdeal Ov ^ k) := by
  let φ : 𝓞 F →+* (Ov ⧸ maximalIdeal Ov ^ k) :=
    (Ideal.Quotient.mk (maximalIdeal Ov ^ k)).comp (algebraMap (𝓞 F) Ov)
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := adicInt_approx_pow v k y
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    exact ha
  have hker : RingHom.ker φ = v.asIdeal ^ k := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
    have hϖ_val : Valued.v (ϖ : Kv) = WithZero.exp (-1 : ℤ) := by
      -- Since `v` is a height-1 prime, `Valued.v` on `Kv` has image `≤ 1` generated by `exp (-1)`
      have hlt : Valued.v (ϖ : Kv) < 1 := adicInt_uniformizer_lt_one v hϖ
      have h0 : (ϖ : Kv) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
      have hne : Valued.v (ϖ : Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
      have hm_lt : (Multiplicative.toAdd m) < 0 := by
        have : WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (0 : ℤ) := by
          simpa [WithZero.exp, ← hm] using hlt
        exact WithZero.exp_lt_exp.mp this
      -- Also pick `π ∈ v.asIdeal \ v.asIdeal^2` so `v.intValuation π = exp (-1)`
      obtain ⟨π, hπ1, hπ2⟩ : ∃ π : 𝓞 F, π ∈ v.asIdeal ∧ π ∉ v.asIdeal ^ 2 := by
        by_contra hall
        push Not at hall
        have hle : v.asIdeal ≤ v.asIdeal ^ 2 := fun x hx => hall x hx
        have hsq : v.asIdeal ^ 2 = v.asIdeal := le_antisymm (Ideal.pow_le_self (by norm_num)) hle
        have h1 : v.asIdeal = ⊤ := by
          have hne0 : v.asIdeal ≠ ⊥ := v.ne_bot
          have hmul : v.asIdeal * v.asIdeal = v.asIdeal * ⊤ := by
            rw [← pow_two, hsq, Ideal.mul_top]
          exact mul_left_cancel₀ hne0 hmul
        exact v.isPrime.ne_top h1
      have hπv : Valued.v (algebraMap (𝓞 F) Ov π : Kv) = WithZero.exp (-1 : ℤ) := by
        change Valued.v (algebraMap F Kv (algebraMap (𝓞 F) F π)) = _
        rw [val_global_eq v, valuation_of_algebraMap]
        have hle1 : v.intValuation π ≤ WithZero.exp (-1 : ℤ) :=
          (v.intValuation_le_pow_iff_mem π 1).mpr (by simpa using hπ1)
        have hgt2 : ¬ v.intValuation π ≤ WithZero.exp (-2 : ℤ) := fun h =>
          hπ2 ((v.intValuation_le_pow_iff_mem π 2).mp (by simpa using h))
        have hπ0 : v.intValuation π ≠ 0 := by
          intro h0
          exact hgt2 (by rw [h0]; exact bot_le)
        obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hπ0
        have hn1 : Multiplicative.toAdd n ≤ -1 := by
          have : WithZero.exp (Multiplicative.toAdd n) ≤ WithZero.exp (-1 : ℤ) := by
            simpa [WithZero.exp, ← hn] using hle1
          exact WithZero.exp_le_exp.mp this
        have hn2 : ¬ Multiplicative.toAdd n ≤ -2 := by
          intro h
          apply hgt2
          have : WithZero.exp (Multiplicative.toAdd n) ≤ WithZero.exp (-2 : ℤ) :=
            WithZero.exp_le_exp.mpr h
          simpa [WithZero.exp, ← hn] using this
        have hneq : Multiplicative.toAdd n = -1 := by omega
        rw [← hn, ← hneq]; rfl
      have hπ_mem : algebraMap (𝓞 F) Ov π ∈ maximalIdeal Ov := by
        have hπ_lt : Valued.v (algebraMap (𝓞 F) Ov π : Kv) < 1 := by
          rw [hπv]; exact WithZero.exp_lt_exp.mpr (by omega)
        exact (Valuation.mem_maximalIdeal_iff Kv Valued.v).mpr hπ_lt
      have hle_m : Valued.v (algebraMap (𝓞 F) Ov π : Kv) ≤ Valued.v (ϖ : Kv) := by
        have := (adicInt_mem_pow_iff v hϖ 1 (algebraMap (𝓞 F) Ov π)).mp (by simpa using hπ_mem)
        simpa using this
      rw [hπv] at hle_m
      have hge : (-1 : ℤ) ≤ Multiplicative.toAdd m := by
        have : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (Multiplicative.toAdd m) := by
          simpa [WithZero.exp, ← hm] using hle_m
        exact WithZero.exp_le_exp.mp this
      have hmeq : Multiplicative.toAdd m = -1 := by omega
      rw [← hm, ← hmeq]; rfl
    ext a
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [adicInt_mem_pow_iff v hϖ k, hϖ_val, ← WithZero.exp_nsmul]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    change Valued.v (algebraMap F Kv (algebraMap (𝓞 F) F a)) ≤ WithZero.exp (-(k : ℤ)) ↔ _
    rw [val_global_eq v, valuation_of_algebraMap, v.intValuation_le_pow_iff_mem a k]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem adicInt_quot_pow_equiv_mk (k : ℕ) (a : 𝓞 F) :
    adicInt_quot_pow_equiv v k (Ideal.Quotient.mk (v.asIdeal ^ k) a) =
      Ideal.Quotient.mk (maximalIdeal Ov ^ k) (algebraMap (𝓞 F) Ov a) := rfl

/-- **Cardinality of `𝒪_v ⧸ 𝔪_v ^ k`** equals `(Ideal.absNorm v.asIdeal) ^ k`. -/
theorem adicInt_quot_pow_card (k : ℕ) :
    Nat.card (Ov ⧸ maximalIdeal Ov ^ k) = (Ideal.absNorm v.asIdeal) ^ k := by
  rw [← Nat.card_congr (adicInt_quot_pow_equiv v k).toEquiv, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply, map_pow]

/-- **Ideal `(p)` in `𝒪_v` is `𝔪_v ^ e_v`** where `e_v` is the multiplicity of `v` in `(p)`. -/
theorem adicInt_span_nat_eq_pow {p : ℕ} (hp : p ≠ 0) :
    ∃ e : ℕ, Ideal.span {(p : Ov)} = maximalIdeal Ov ^ e ∧
      Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ^ e ∧
      ¬ Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ^ (e + 1) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
  have hp0 : (p : Ov) ≠ 0 := Nat.cast_ne_zero.mpr hp
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hm : maximalIdeal Ov = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hspan : Ideal.span {(p : Ov)} = maximalIdeal Ov ^ e := by
    rw [hm, Ideal.span_singleton_pow, hu, Ideal.span_singleton_mul_left_unit u.isUnit]
  refine ⟨e, hspan, ?_, ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : (p : Ov) ∈ maximalIdeal Ov ^ e := by rw [← hspan]; exact Ideal.mem_span_singleton_self _
    have h0 : Ideal.Quotient.mk (v.asIdeal ^ e) (p : 𝓞 F) = 0 := by
      apply (adicInt_quot_pow_equiv v e).injective
      rw [map_zero, adicInt_quot_pow_equiv_mk, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro hle
    have hmem : (p : 𝓞 F) ∈ v.asIdeal ^ (e + 1) := hle (Ideal.mem_span_singleton_self _)
    have h0 : Ideal.Quotient.mk (maximalIdeal Ov ^ (e + 1)) (p : Ov) = 0 := by
      have := congrArg (adicInt_quot_pow_equiv v (e + 1))
        (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
      rw [adicInt_quot_pow_equiv_mk, map_natCast, map_zero] at this
      exact this
    have hp_mem : (p : Ov) ∈ maximalIdeal Ov ^ (e + 1) := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [hm, Ideal.span_singleton_pow, hu, Ideal.mem_span_singleton] at hp_mem
    obtain ⟨c, hc⟩ := hp_mem
    have h1 : (u : Ov) = ϖ * c := by
      have hne : ϖ ^ e ≠ 0 := pow_ne_zero e hϖ.ne_zero
      apply mul_left_cancel₀ hne
      calc ϖ ^ e * (u : Ov) = (u : Ov) * ϖ ^ e := mul_comm _ _
        _ = ϖ ^ (e + 1) * c := hc
        _ = ϖ ^ e * (ϖ * c) := by rw [pow_succ, mul_assoc]
    have hunit : IsUnit ϖ := isUnit_of_mul_isUnit_left (h1 ▸ u.isUnit)
    exact hϖ.not_isUnit hunit

/-- **Cardinality of `(σ → A) ⧸ (p • id)` is `(Nat.card (A ⧸ (p))) ^ |σ|`.** -/
theorem pi_quot_smul_p_card {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] (p : ℕ) :
    Nat.card ((σ → A) ⧸ LinearMap.range ((p : A) • (LinearMap.id : (σ → A) →ₗ[A] (σ → A)))) =
      (Nat.card (A ⧸ Ideal.span {(p : A)})) ^ Fintype.card σ := by
  let f : (σ → A) →+ (σ → (A ⧸ Ideal.span {(p : A)})) :=
    { toFun := fun x i => Ideal.Quotient.mk _ (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  have hsurj : Function.Surjective f := fun y => by
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    exact ⟨x, funext hx⟩
  have hker : f.ker = (LinearMap.range ((p : A) • (LinearMap.id : (σ → A) →ₗ[A] (σ → A)))).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff,
      Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Submodule.mem_toAddSubgroup, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · intro hx
      choose c hc using hx
      exact ⟨c, fun i => (hc i).symm⟩
    · rintro ⟨c, hc⟩ i
      exact ⟨c i, (hc i).symm⟩
  have heqv : ((σ → A) ⧸ LinearMap.range ((p : A) • (LinearMap.id : (σ → A) →ₗ[A] (σ → A)))) ≃+
      (σ → (A ⧸ Ideal.span {(p : A)})) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)
  rw [Nat.card_congr heqv.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := σ)]

end LocalQuotCard

section GlobalProduct
variable {F : Type*} [Field F] [NumberField F]

/-- **Product of local `p`-quotient cardinalities over all primes dividing `p` equals `p ^ [F : ℚ]`.** -/
theorem prod_adicInt_quot_p_card {p : ℕ} (hp : p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ S, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal → v ∈ S) ∧
      (∏ v ∈ S, Nat.card (v.adicCompletionIntegers F ⧸
          Ideal.span {(p : v.adicCompletionIntegers F)})) =
        p ^ Module.finrank ℚ F := by
  classical
  set I : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI0 : I ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  -- Prime factors of `I` as a `Finset (HeightOneSpectrum (𝓞 F))`
  let fac := UniqueFactorizationMonoid.normalizedFactors I
  let S : Finset (HeightOneSpectrum (𝓞 F)) :=
    fac.toFinset.attach.image fun q =>
      ⟨q.1, Ideal.isPrime_of_prime
          (UniqueFactorizationMonoid.prime_of_normalized_factor q.1 (Multiset.mem_toFinset.mp q.2)),
        (UniqueFactorizationMonoid.prime_of_normalized_factor q.1
          (Multiset.mem_toFinset.mp q.2)).ne_zero⟩
  have hmemS : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ S ↔ v.asIdeal ∈ fac := by
    intro v
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Multiset.mem_toFinset]
    constructor
    · rintro ⟨q, hq, heq⟩
      have : v.asIdeal = q := congrArg HeightOneSpectrum.asIdeal heq.symm
      rwa [this]
    · intro hv
      exact ⟨v.asIdeal, hv, by cases v; rfl⟩
  have hdvd_iff : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal ↔ v ∈ S := by
    intro v
    rw [hmemS, Ideal.mem_normalizedFactors_iff hI0]
    exact ⟨fun h => ⟨v.isPrime, h⟩, fun h => h.2⟩
  refine ⟨S, fun v hv => (hdvd_iff v).mpr hv, fun v hv => (hdvd_iff v).mp hv, ?_⟩
  -- For each `v ∈ S`, `Nat.card (𝒪_v ⧸ (p)) = (absNorm v.asIdeal) ^ (fac.count v.asIdeal)`
  have hlocal : ∀ v ∈ S, Nat.card (v.adicCompletionIntegers F ⧸
      Ideal.span {(p : v.adicCompletionIntegers F)}) =
      (Ideal.absNorm v.asIdeal) ^ (fac.count v.asIdeal) := by
    intro v hv
    obtain ⟨e, hspan, hle, hnot⟩ := adicInt_span_nat_eq_pow v hp.ne_zero
    rw [hspan, adicInt_quot_pow_card v e]
    congr 1
    exact (Ideal.count_normalizedFactors_eq (p := v.asIdeal) (x := I) (hp := v.isPrime) (n := e)
      hle hnot).symm
  rw [Finset.prod_congr rfl hlocal]
  have hprod_I : (∏ v ∈ S, v.asIdeal ^ (fac.count v.asIdeal)) = I := by
    have hfac : fac.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
    rw [← hfac, Finset.prod_multiset_count]
    refine Finset.prod_bij (fun v _ => v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv; exact Multiset.mem_toFinset.mpr ((hmemS v).mp hv)
    · intro v₁ _ v₂ _ h; cases v₁; cases v₂; cases h; rfl
    · intro q hq
      have hqp := UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)
      exact ⟨⟨q, Ideal.isPrime_of_prime hqp, hqp.ne_zero⟩,
        (hmemS _).mpr (Multiset.mem_toFinset.mp hq), rfl⟩
    · intro _ _; rfl
  have hnorm : (∏ v ∈ S, (Ideal.absNorm v.asIdeal) ^ (fac.count v.asIdeal)) = Ideal.absNorm I := by
    rw [← hprod_I, map_prod]
    exact Finset.prod_congr rfl fun v _ => (map_pow Ideal.absNorm v.asIdeal _).symm
  rw [hnorm, Ideal.absNorm_span_singleton]
  have hnorm_p : Algebra.norm ℤ (p : 𝓞 F) = (p : ℤ) ^ Module.finrank ℚ F := by
    have h1 : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [h1, Algebra.norm_algebraMap]
    have hrank : Module.finrank ℤ (𝓞 F) = Module.finrank ℚ F :=
      NumberField.RingOfIntegers.rank F
    rw [hrank]
  rw [hnorm_p, Int.natAbs_pow, Int.natAbs_natCast]

end GlobalProduct

section GlobalFormalTower
variable {F : Type*} [Field F] [NumberField F]

/-- If `a * b = p ^ N` with `p` prime, then `a = p ^ Nat.log p a` and `b = p ^ Nat.log p b`
and `Nat.log p a + Nat.log p b = N`. -/
theorem nat_log_add_of_mul_eq_pow {p a b N : ℕ} (hp : p.Prime) (h : a * b = p ^ N) :
    a = p ^ Nat.log p a ∧ b = p ^ Nat.log p b ∧ Nat.log p a + Nat.log p b = N := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨b, h.symm⟩
  obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ k, by rw [mul_comm, h]⟩
  rw [← pow_add] at h
  have hkm : k + m = N := Nat.pow_right_injective hp.two_le h
  rw [Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt]
  exact ⟨rfl, rfl, hkm⟩

/-- **Global Formal Tower Stabilization and Arakelov Height Balance Law.**
For a number field `F`, prime `p`, dimension `g`, and at each prime `v ∣ p` an integral formal
group law `G_v : IntFGL 𝒪_v (Fin g)` equipped with a saturated nested chain of finite `p`-subgroups
`H_v(n) ⊆ G_v(𝔪_v)` (`p • H_v(n+1) ≤ H_v(n)`):
1. At every level `n`, the global formal step exponent `e_step n` and dual exponent `e_dual n`
   satisfy `e_step n + e_dual n = g * [F : ℚ]`;
2. Both `e_step` and `e_dual` stabilize at constants `d_∞, dDual_∞` beyond some `n₀`;
3. For `g = 8` and any `r ≤ 16`, `stepHeightDefect F p (16 - r) d_∞ + stepHeightDefect F p r dDual_∞ = 0`,
   the cumulative height `towerHeight F p (fun _ => 16 - r) e_step` is strictly linear beyond `n₀`,
   and becomes identically constant and uniformly bounded on all of `ℕ` at the exact balance
   `2 * d_∞ = (16 - r) * [F : ℚ]`. -/
theorem global_formal_tower_height_stabilizes {p : ℕ} [Fact p.Prime] (g : ℕ)
    (G : ∀ v : HeightOneSpectrum (𝓞 F), IntFGL (v.adicCompletionIntegers F) (Fin g))
    (H : ∀ v : HeightOneSpectrum (𝓞 F),
      ℕ → AddSubgroup ((G v).Pt (adicMaxTopNil (K := F) v)))
    (hle : ∀ v n, H v n ≤ H v (n + 1))
    (hcard : ∀ v n, ∃ e, Nat.card (H v n) = p ^ e)
    (hstep_p : ∀ v n, ∀ s ∈ H v (n + 1), p • s ∈ H v n)
    (hsat : ∀ v, ∃ M, ∀ n ≥ M, ∀ s ∈ H v (n + 2), p • s ∈ H v n → s ∈ H v (n + 1)) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (e_step e_dual : ℕ → ℕ) (n₀ d_inf dDual_inf : ℕ),
      (∀ v, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ↔ v ∈ S) ∧
      (∀ n, e_step n + e_dual n = g * Module.finrank ℚ F) ∧
      (∀ n ≥ n₀, e_step n = d_inf ∧ e_dual n = dDual_inf) ∧
      d_inf + dDual_inf = g * Module.finrank ℚ F ∧
      (g = 8 → ∀ r ≤ 16,
        stepHeightDefect F p (16 - r) d_inf + stepHeightDefect F p r dDual_inf = 0 ∧
        (∀ j : ℕ,
          towerHeight F p (fun _ => 16 - r) e_step (n₀ + j) =
            towerHeight F p (fun _ => 16 - r) e_step n₀ +
              (j : ℝ) * stepHeightDefect F p (16 - r) d_inf) ∧
        (2 * d_inf = (16 - r) * Module.finrank ℚ F →
          (∀ n ≥ n₀,
            towerHeight F p (fun _ => 16 - r) e_step n =
              towerHeight F p (fun _ => 16 - r) e_step n₀) ∧
          ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p (fun _ => 16 - r) e_step n| ≤ B)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨S, hS_sub, hS_sup, hprod⟩ := prod_adicInt_quot_p_card (F := F) hp
  choose Lv Sv nv hstab hdual using fun v : HeightOneSpectrum (𝓞 F) =>
    formal_tower_stabilizes v hp (G v) (H v) (hle v) (hcard v) (hstep_p v) (hsat v)
  let cF : HeightOneSpectrum (𝓞 F) → ℕ → ℕ := fun v n =>
    Nat.card (LinearMap.range (jacMap (Lv v n).Γ) ⧸
      Submodule.comap (LinearMap.range (jacMap (Lv v n).Γ)).subtype
        (LinearMap.range (jacMap (Lv v (n + 1)).Γ)))
  let cD : HeightOneSpectrum (𝓞 F) → ℕ → ℕ := fun v n =>
    Nat.card ((Fin g → v.adicCompletionIntegers F) ⧸ LinearMap.range (jacMap (Sv v n).ν))
  let e_step : ℕ → ℕ := fun n => ∑ v ∈ S, Nat.log p (cF v n)
  let e_dual : ℕ → ℕ := fun n => ∑ v ∈ S, Nat.log p (cD v n)
  -- At each `v ∈ S`, `cF v n * cD v n = (Nat.card (𝒪_v ⧸ (p))) ^ g`
  have hloc_mul : ∀ v n, cF v n * cD v n =
      (Nat.card (v.adicCompletionIntegers F ⧸
        Ideal.span {(p : v.adicCompletionIntegers F)})) ^ g := fun v n => by
    have h1 := hdual v n
    rw [pi_quot_smul_p_card, Fintype.card_fin] at h1
    exact h1
  -- Global product: `(∏ cF) * (∏ cD) = p ^ (g * [F : ℚ])`
  have hglob_mul : ∀ n, (∏ v ∈ S, cF v n) * (∏ v ∈ S, cD v n) =
      p ^ (g * Module.finrank ℚ F) := fun n => by
    rw [← Finset.prod_mul_distrib]
    calc ∏ v ∈ S, (cF v n * cD v n)
        = ∏ v ∈ S, (Nat.card (v.adicCompletionIntegers F ⧸
            Ideal.span {(p : v.adicCompletionIntegers F)})) ^ g :=
          Finset.prod_congr rfl fun v _ => hloc_mul v n
      _ = (∏ v ∈ S, Nat.card (v.adicCompletionIntegers F ⧸
            Ideal.span {(p : v.adicCompletionIntegers F)})) ^ g := Finset.prod_pow _ _ _
      _ = (p ^ Module.finrank ℚ F) ^ g := by rw [hprod]
      _ = p ^ (g * Module.finrank ℚ F) := by rw [← pow_mul, mul_comm]
  -- Each local `cF v n` and `cD v n` divides `p ^ (g * [F : ℚ])`, hence is a power of `p`!
  have hloc_pow : ∀ v ∈ S, ∀ n,
      cF v n = p ^ Nat.log p (cF v n) ∧ cD v n = p ^ Nat.log p (cD v n) := by
    intro v hv n
    have hd1 : cF v n ∣ p ^ (g * Module.finrank ℚ F) :=
      dvd_trans (Finset.dvd_prod_of_mem (fun w => cF w n) hv) ⟨_, (hglob_mul n).symm⟩
    have hd2 : cD v n ∣ p ^ (g * Module.finrank ℚ F) :=
      dvd_trans (Finset.dvd_prod_of_mem (fun w => cD w n) hv)
        ⟨_, by rw [← hglob_mul n, mul_comm]⟩
    obtain ⟨k₁, _, hk₁⟩ := (Nat.dvd_prime_pow hp).mp hd1
    obtain ⟨k₂, _, hk₂⟩ := (Nat.dvd_prime_pow hp).mp hd2
    rw [hk₁, hk₂, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt]
    exact ⟨rfl, rfl⟩
  have hsum : ∀ n, e_step n + e_dual n = g * Module.finrank ℚ F := by
    intro n
    have h1 : ∏ v ∈ S, cF v n = p ^ e_step n := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun v hv => (hloc_pow v hv n).1
    have h2 : ∏ v ∈ S, cD v n = p ^ e_dual n := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun v hv => (hloc_pow v hv n).2
    have h3 := hglob_mul n
    rw [h1, h2, ← pow_add] at h3
    exact Nat.pow_right_injective hp.two_le h3
  set n₀ := S.sup nv
  have hcF_const : ∀ v ∈ S, ∀ n ≥ n₀, cF v n = cF v n₀ := by
    intro v hv n hn
    have hnv : nv v ≤ n₀ := Finset.le_sup hv
    exact ((hstab v n (le_trans hnv hn)).2).trans ((hstab v n₀ hnv).2).symm
  have he_const : ∀ n ≥ n₀, e_step n = e_step n₀ ∧ e_dual n = e_dual n₀ := by
    intro n hn
    have hs : e_step n = e_step n₀ :=
      Finset.sum_congr rfl fun v hv => by rw [hcF_const v hv n hn]
    have hd : e_dual n = e_dual n₀ := by
      have h1 := hsum n; have h2 := hsum n₀; omega
    exact ⟨hs, hd⟩
  refine ⟨S, e_step, e_dual, n₀, e_step n₀, e_dual n₀,
    fun v => ⟨hS_sup v, hS_sub v⟩, hsum, he_const, hsum n₀, fun hg8 r hr => ?_⟩
  subst hg8
  have hsum8 : e_step n₀ + e_dual n₀ = 8 * Module.finrank ℚ F := hsum n₀
  refine ⟨stepHeightDefect_dual_neg F p (16 - r) r (e_step n₀) (e_dual n₀) (by omega) hsum8,
    fun j => towerHeight_eventually_linear p (fun _ => 16 - r) e_step n₀ (16 - r) (e_step n₀)
      (fun _ _ => rfl) (fun n hn => (he_const n hn).1) j,
    fun hbal => towerHeight_bounded_of_balanced p (fun _ => 16 - r) e_step n₀ r (e_step n₀)
      (fun _ _ => rfl) (fun n hn => (he_const n hn).1) hbal⟩

end GlobalFormalTower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
