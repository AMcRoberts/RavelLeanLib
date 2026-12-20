/- Ravel Project, various models
**The cyclic quotient** `A⟦U⟧^{⟨h⟩} = A⟦W⟧` for a translation of prime order (step (b)2).

* `decompMap Γ`: `(r_k)_{k ≤ q} ↦ ∑_k r_k(Γ) U_a^k`.
* `subst_bijective_of_tri`: a substitution `Ψ ≡ (U_i - t_i U_a)` modulo `ord 2` is bijective.
* `decomp_bijective`: if `Γ_a ≡ U_a^(q+1)` modulo `c` and `Γ_j ≡ U_j - t_j U_a` modulo
  `(c) + ord 2`, then `decompMap Γ` is bijective (`A⟦U⟧` is free over `A⟦Γ⟧` with basis
  `1, U_a, …, U_a^q`), by the model decomposition and `c`-adic lifting.
* `IntFGL.cyclicQuotient`: for `[q+1] h = 0`, `h_a = c`, the invariant ring of `T_h` is the
  image of the injective substitution `Y ↦ Γ = (N(U_a), W_j)`, and `A⟦U⟧` is free over it with
  basis `1, U_a, …, U_a^q`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientModel
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section Decomp
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `(r_k)_{k ≤ q} ↦ ∑_k r_k(Γ) U_a^k`. -/
def decompMap (Γ : σ → MvPowerSeries σ A) (hΓ : HasSubst Γ) (a : σ) (q : ℕ) :
    (Fin (q + 1) → MvPowerSeries σ A) →ₗ[A] MvPowerSeries σ A where
  toFun r := ∑ k, MvPowerSeries.subst Γ (r k) * X a ^ (k : ℕ)
  map_add' r r' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, ← coe_substAlgHom hΓ, map_add, add_mul]
  map_smul' c r := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, ← coe_substAlgHom hΓ, map_smul, RingHom.id_apply, smul_mul_assoc]

theorem decompMap_apply (Γ : σ → MvPowerSeries σ A) (hΓ : HasSubst Γ) (a : σ) (q : ℕ)
    (r : Fin (q + 1) → MvPowerSeries σ A) :
    decompMap Γ hΓ a q r = ∑ k, MvPowerSeries.subst Γ (r k) * X a ^ (k : ℕ) := rfl

theorem modelMap_eq_decompMap (a : σ) (q : ℕ) :
    modelMap (A := A) a q = decompMap (powPt a q) (hasSubst_powPt a q) a q := rfl

theorem decompMap_congr {Γ Γ' : σ → MvPowerSeries σ A} (hΓ : HasSubst Γ) (hΓ' : HasSubst Γ')
    (h : Γ = Γ') (a : σ) (q : ℕ) (r : Fin (q + 1) → MvPowerSeries σ A) :
    decompMap Γ hΓ a q r = decompMap Γ' hΓ' a q r := by
  subst h; rfl

theorem decompMap_sub_mem {Γ Γ' : σ → MvPowerSeries σ A} (hΓ : HasSubst Γ) (hΓ' : HasSubst Γ')
    (I : Ideal A) (h : ∀ i, Γ i - Γ' i ∈ coeffIdeal I) (a : σ) (q : ℕ)
    (r : Fin (q + 1) → MvPowerSeries σ A) :
    decompMap Γ hΓ a q r - decompMap Γ' hΓ' a q r ∈ coeffIdeal (σ := σ) I := by
  rw [decompMap_apply, decompMap_apply, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun k _ => by
    rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ (subst_sub_subst_mem hΓ hΓ' I h _)

theorem subst_decompMap {Ψ Γ : σ → MvPowerSeries σ A} (hΨ : HasSubst Ψ) (hΓ : HasSubst Γ)
    (hΓ' : HasSubst fun i => MvPowerSeries.subst Ψ (Γ i)) (a : σ) (q : ℕ)
    (hXa : MvPowerSeries.subst Ψ (X a : MvPowerSeries σ A) = X a)
    (r : Fin (q + 1) → MvPowerSeries σ A) :
    MvPowerSeries.subst Ψ (decompMap Γ hΓ a q r) = decompMap _ hΓ' a q r := by
  rw [decompMap_apply, decompMap_apply, ← coe_substAlgHom hΨ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, coe_substAlgHom, hXa, subst_comp_subst_apply hΓ hΨ]

theorem constantCoeff_subst_of_zero {Ψ : σ → MvPowerSeries σ A} (hΨ : HasSubst Ψ)
    (h0 : ∀ i, constantCoeff (Ψ i) = 0) (f : MvPowerSeries σ A) :
    constantCoeff (MvPowerSeries.subst Ψ f) = constantCoeff f := by
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [← coe_substAlgHom hΨ, map_add, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes,
    ← MvPowerSeries.c_eq_algebraMap, map_add, constantCoeff_C, coe_substAlgHom,
    constantCoeff_subst_eq_zero hΨ h0 (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]

/-- **A substitution `Ψ ≡ (U_i - t_i U_a)` modulo `ord 2` is bijective.** -/
theorem subst_bijective_of_tri {Ψ : σ → MvPowerSeries σ A} (a : σ) (t : σ → A) (ht : t a = 0)
    (hΨ0 : ∀ i, constantCoeff (Ψ i) = 0) (hΨ : ∀ i, Ψ i - triPt a t i ∈ ordIdeal 2) :
    Function.Bijective (MvPowerSeries.subst Ψ : MvPowerSeries σ A → MvPowerSeries σ A) := by
  have hΨs : HasSubst Ψ := hasSubst_of_constantCoeff_zero hΨ0
  set χ : σ → MvPowerSeries σ A := fun i => MvPowerSeries.subst Ψ (triPt a (-t) i) with hχ
  have hC : ∀ x : A, MvPowerSeries.subst Ψ (C x : MvPowerSeries σ A) = C x := fun x => by
    rw [← coe_substAlgHom hΨs, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
  have hχi : ∀ i, χ i = Ψ i + C (t i) * Ψ a := fun i => by
    simp only [hχ, triPt]
    rw [← coe_substAlgHom hΨs, map_sub, map_mul, coe_substAlgHom, hC, subst_X hΨs, subst_X hΨs,
      Pi.neg_apply, map_neg]
    ring
  have hΨa : Ψ a - X a ∈ ordIdeal 2 := by
    have := hΨ a
    simp only [triPt, ht, map_zero, zero_mul, sub_zero] at this
    exact this
  have hχ0 : ∀ i, constantCoeff (χ i) = 0 := fun i => by
    rw [hχi, map_add, map_mul, hΨ0, hΨ0, mul_zero, add_zero]
  have hχs : HasSubst χ := hasSubst_of_constantCoeff_zero hχ0
  have hχX : ∀ i, substAlgHom hχs (X i : MvPowerSeries σ A) - X i ∈ ordIdeal 2 := fun i => by
    rw [coe_substAlgHom, subst_X hχs, hχi]
    have e : Ψ i + C (t i) * Ψ a - X i = (Ψ i - triPt a t i) + C (t i) * (Ψ a - X a) := by
      simp only [triPt]; ring
    rw [e]
    exact Submodule.add_mem _ (hΨ i) (Ideal.mul_mem_left _ _ hΨa)
  have hB := bijective_of_X_sub_mem_ord (substAlgHom hχs) hχX fun f => by
    rw [coe_substAlgHom]; exact constantCoeff_subst_of_zero hχs hχ0 f
  have hfac : (MvPowerSeries.subst Ψ : MvPowerSeries σ A → MvPowerSeries σ A) =
      (substAlgHom hχs) ∘ MvPowerSeries.subst (triPt a t) := by
    funext f
    rw [Function.comp_apply, coe_substAlgHom, hχ,
      ← subst_comp_subst_apply (hasSubst_triPt a (-t)) hΨs]
    congr 1
    have := subst_triPt_neg a (-t) (by rw [Pi.neg_apply, ht, neg_zero]) f
    rw [neg_neg] at this
    exact this.symm
  rw [hfac]
  exact hB.comp (subst_triPt_bijective a t ht)

/-- **Freeness over the substituted ring**: `decompMap Γ` is bijective. -/
theorem decomp_bijective [IsDomain A] {c : A} (hc : c ≠ 0) (hAsep : CSep c A)
    (hAprec : CPrec c A) {q : ℕ} {a : σ} {Γ : σ → MvPowerSeries σ A} (hΓ : HasSubst Γ)
    (t : σ → A) (ht : t a = 0)
    (hΓa : Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) :
    Function.Bijective (decompMap Γ hΓ a q) := by
  have hsplit : ∀ j, ∃ ε : MvPowerSeries σ A, ε ∈ ordIdeal 2 ∧
      (j ≠ a → Γ j - triPt a t j - ε ∈ coeffIdeal (σ := σ) (Ideal.span {c})) := by
    intro j
    by_cases hj : j = a
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd hj h⟩
    · obtain ⟨u, hu, ε, hε, hue⟩ := Submodule.mem_sup.mp (hΓj j hj)
      exact ⟨ε, hε, fun _ => by rw [← hue, add_sub_cancel_right]; exact hu⟩
  choose ε hε hεc using hsplit
  have hε0 : ∀ i, constantCoeff (ε i) = 0 := fun i =>
    mem_ordIdeal_one.mp (ordIdeal_anti (by omega) (hε i))
  have htri0 : ∀ i, constantCoeff (triPt (A := A) a t i) = 0 := fun i => by
    simp [triPt, constantCoeff_X]
  let Ψ : σ → MvPowerSeries σ A := fun i => if i = a then X a else triPt a t i + ε i
  let Γ' : σ → MvPowerSeries σ A := fun i => if i = a then X a ^ (q + 1) else triPt a t i + ε i
  have hΨ0 : ∀ i, constantCoeff (Ψ i) = 0 := fun i => by
    by_cases hi : i = a
    · simp only [Ψ, if_pos hi, constantCoeff_X]
    · simp only [Ψ, if_neg hi, map_add, htri0, hε0, add_zero]
  have hΓ'0 : ∀ i, constantCoeff (Γ' i) = 0 := fun i => by
    by_cases hi : i = a
    · simp only [Γ', if_pos hi, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero q)]
    · simp only [Γ', if_neg hi, map_add, htri0, hε0, add_zero]
  have hΨs : HasSubst Ψ := hasSubst_of_constantCoeff_zero hΨ0
  have hΓ's : HasSubst Γ' := hasSubst_of_constantCoeff_zero hΓ'0
  have hXa : MvPowerSeries.subst Ψ (X a : MvPowerSeries σ A) = X a := by
    rw [subst_X hΨs]; simp [Ψ]
  have hpt : (fun i => MvPowerSeries.subst Ψ (powPt (A := A) a q i)) = Γ' := by
    funext i
    by_cases hi : i = a
    · subst hi
      simp only [powPt, Γ', ↓reduceIte]
      rw [← coe_substAlgHom hΨs, map_pow, coe_substAlgHom, hXa]
    · simp only [powPt, Γ', if_neg hi]
      rw [subst_X hΨs]; simp [Ψ, hi]
  have hpts : HasSubst fun i => MvPowerSeries.subst Ψ (powPt (A := A) a q i) := by
    rw [hpt]; exact hΓ's
  -- the comparison map is bijective
  have hΘ' : ∀ r, decompMap Γ' hΓ's a q r = MvPowerSeries.subst Ψ (modelMap a q r) := fun r => by
    rw [modelMap_eq_decompMap, subst_decompMap hΨs (hasSubst_powPt a q) hpts a q hXa,
      decompMap_congr hpts hΓ's hpt]
  have hSΨ : Function.Bijective (MvPowerSeries.subst Ψ : MvPowerSeries σ A → MvPowerSeries σ A) :=
    subst_bijective_of_tri a t ht hΨ0 fun i => by
      by_cases hi : i = a
      · subst hi; simp [Ψ, triPt, ht]
      · simp only [Ψ, if_neg hi, add_sub_cancel_left]; exact hε i
  have hB' : Function.Bijective (decompMap Γ' hΓ's a q) := by
    have : (decompMap Γ' hΓ's a q : (Fin (q + 1) → MvPowerSeries σ A) → MvPowerSeries σ A) =
        (MvPowerSeries.subst Ψ) ∘ (modelMap a q) := funext hΘ'
    rw [this]
    exact hSΨ.comp (modelMap_bijective a q)
  -- congruence modulo `c`
  have hcong : ∀ r, decompMap Γ hΓ a q r - decompMap Γ' hΓ's a q r ∈
      coeffIdeal (σ := σ) (Ideal.span {c}) := fun r =>
    decompMap_sub_mem hΓ hΓ's _ (fun i => by
      by_cases hi : i = a
      · subst hi; simp only [Γ', if_pos rfl]; exact hΓa
      · simp only [Γ', if_neg hi, ← sub_sub]; exact hεc i hi) a q r
  have hcC : ∀ x : MvPowerSeries σ A, x ∈ coeffIdeal (σ := σ) (Ideal.span {c}) →
      ∃ y, x = c • y := fun x hx => by
    obtain ⟨y, hy⟩ := coeffIdeal_span_eq hx
    exact ⟨y, by rw [hy, MvPowerSeries.smul_eq_C_mul]⟩
  refine bijective_of_bijective_modC (cSep_pi (cSep_mvPowerSeries hAsep))
    (cPrec_pi (cPrec_mvPowerSeries hAprec)) (cSep_mvPowerSeries hAsep)
    (cTorsionFree_mvPowerSeries hc) _ ?_ ?_
  · intro g
    obtain ⟨r, hr⟩ := hB'.2 g
    obtain ⟨y, hy⟩ := hcC _ (by
      have := Submodule.neg_mem _ (hcong r)
      rwa [neg_sub] at this)
    exact ⟨r, y, by rw [← hr]; exact hy⟩
  · intro r y hry
    have hmem : decompMap Γ' hΓ's a q r ∈ coeffIdeal (σ := σ) (Ideal.span {c}) := by
      have e : decompMap Γ' hΓ's a q r = c • y -
          (decompMap Γ hΓ a q r - decompMap Γ' hΓ's a q r) := by rw [← hry]; ring
      rw [e, MvPowerSeries.smul_eq_C_mul]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _
        (C_mem_coeffIdeal (Ideal.mem_span_singleton_self c))) (hcong r)
    obtain ⟨z, hz⟩ := hcC _ hmem
    obtain ⟨w, hw⟩ := hB'.2 z
    refine ⟨w, ?_⟩
    have h0 : decompMap Γ' hΓ's a q (r - c • w) = 0 := by
      rw [map_sub, map_smul, hw, hz, sub_self]
    have := hB'.1 (h0.trans (map_zero _).symm)
    rwa [sub_eq_zero] at this

theorem decompMap_single0 (Γ : σ → MvPowerSeries σ A) (hΓ : HasSubst Γ) (a : σ) (q : ℕ)
    (r : MvPowerSeries σ A) :
    decompMap Γ hΓ a q (fun k => if k = 0 then r else 0) = MvPowerSeries.subst Γ r := by
  rw [decompMap_apply, Fin.sum_univ_succ, if_pos rfl, Fin.val_zero, pow_zero, mul_one]
  have : ∀ k : Fin q, MvPowerSeries.subst Γ
      ((fun k : Fin (q + 1) => if k = 0 then r else 0) k.succ) * X a ^ ((k.succ : Fin (q + 1)) : ℕ)
        = 0 := fun k => by
    simp only [Fin.succ_ne_zero, if_false]
    rw [← coe_substAlgHom hΓ, map_zero, zero_mul]
  rw [Finset.sum_eq_zero fun k _ => this k, add_zero]

/-- `k r ∈ (c)` with `0 < k < p` and `p ∈ (c)` forces `r ∈ (c)`. -/
theorem mem_of_natCast_mul_mem {c : A} {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p)
    (hpc : (p : A) ∈ Ideal.span {c}) {r : MvPowerSeries σ A}
    (hr : C (k : A) * r ∈ coeffIdeal (σ := σ) (Ideal.span {c})) :
    r ∈ coeffIdeal (σ := σ) (Ideal.span {c}) := by
  have hcop : Nat.Coprime k p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp))
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom A)
  simp only [eq_intCast, Int.cast_natCast] at huv
  have e : r = C u * (C (k : A) * r) + C (v * p) * r := by
    rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add, huv, map_one, one_mul]
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr)
    (Ideal.mul_mem_right _ _ (C_mem_coeffIdeal (Ideal.mul_mem_left _ v hpc)))

end Decomp

section Cyclic
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ)
  (J' : TopNilIdeal A) {c : A} (hJ' : J'.I = Ideal.span {c})
  {h : σ → A} (hh : ∀ i, h i ∈ J'.I)
include hh

/-- **Substitutions of invariants are invariant.** -/
theorem trans_subst_of_invariant {Γ : σ → MvPowerSeries σ A} (hΓ : HasSubst Γ)
    (hinv : ∀ i, G.trans J' hh (Γ i) = Γ i) (r : MvPowerSeries σ A) :
    G.trans J' hh (MvPowerSeries.subst Γ r) = MvPowerSeries.subst Γ r := by
  have hE := hasEval_of_hasSubst hΓ
  rw [← aeval_eq_subst hΓ hE]
  have h1 := DFunLike.congr_fun (comp_aeval hE (G.continuous_trans J' hh)) r
  change G.trans J' hh (aeval hE r) = _ at h1
  rw [h1]
  exact aeval_congr _ _ (funext hinv) r

theorem constantCoeff_norm_X (q : ℕ) (a : σ) :
    constantCoeff (G.norm J' h hh q (X a)) = 0 := by
  unfold norm
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos q)) ?_
  rw [G.trans_congr J' _ (fun _ => J'.I.zero_mem) (rfl : (G.nsmulPt J' h hh 0).1 = 0),
    G.trans_zero, AlgHom.id_apply, constantCoeff_X]

include hJ'

theorem delta_eq_zero_of_invariant [IsDomain A] (hc : c ≠ 0) {x : MvPowerSeries σ A}
    (hx : G.trans J' hh x = x) : G.delta J' hJ' hh x = 0 :=
  (G.delta_eq_of_mul J' hJ' hh hc (by rw [mul_zero, hx, sub_self])).symm

theorem delta_invariant_mul [IsDomain A] (hc : c ≠ 0) {x : MvPowerSeries σ A}
    (hx : G.trans J' hh x = x) (y : MvPowerSeries σ A) :
    G.delta J' hJ' hh (x * y) = x * G.delta J' hJ' hh y := by
  rw [G.delta_mul J' hJ' hh hc, G.delta_eq_zero_of_invariant J' hJ' hh hc hx, zero_mul, zero_add]

/-- **The descent step**: `∑_{k<q} r_{k+1}(Γ) δ(U_a^(k+1)) ∈ (c)` forces every `r_{k+1} ∈ (c)`. -/
theorem descent_step [IsDomain A] (hc : c ≠ 0) {q : ℕ} (hp : (q + 1).Prime)
    (hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c}) {a : σ}
    (hda : IsUnit (G.delta J' hJ' hh (X a))) {Γ : σ → MvPowerSeries σ A} (hΓ : HasSubst Γ)
    (hΘ : Function.Bijective (decompMap Γ hΓ a q)) (s : Fin (q + 1) → MvPowerSeries σ A)
    (hs : ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) * G.delta J' hJ' hh (X a ^ ((k : ℕ) + 1))
      ∈ coeffIdeal (σ := σ) (Ideal.span {c})) :
    ∀ k : Fin q, ∃ y, s k.succ = c • y := by
  set Θ := decompMap Γ hΓ a q
  let r' : Fin (q + 1) → MvPowerSeries σ A :=
    Fin.lastCases 0 fun k : Fin q => (((k : ℕ) + 1 : ℕ) : A) • s k.succ
  have hsubC : ∀ (m : A) (x : MvPowerSeries σ A),
      MvPowerSeries.subst Γ (m • x) = C m * MvPowerSeries.subst Γ x := fun m x => by
    rw [← coe_substAlgHom hΓ, map_smul, MvPowerSeries.smul_eq_C_mul]
  have hΘr : Θ r' = ∑ k : Fin q, C ((((k : ℕ) + 1 : ℕ) : A)) *
      MvPowerSeries.subst Γ (s k.succ) * X a ^ (k : ℕ) := by
    rw [decompMap_apply, Fin.sum_univ_castSucc]
    simp only [r', Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc]
    rw [← coe_substAlgHom hΓ, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_substAlgHom, hsubC]
  have hJc : coeffIdeal (σ := σ) J'.I = coeffIdeal (Ideal.span {c}) := by rw [hJ']
  have hmem : G.delta J' hJ' hh (X a) * Θ r' ∈ coeffIdeal (σ := σ) (Ideal.span {c}) := by
    have e : G.delta J' hJ' hh (X a) * Θ r' =
        ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) * G.delta J' hJ' hh (X a ^ ((k : ℕ) + 1)) -
        ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) * (G.delta J' hJ' hh (X a ^ ((k : ℕ) + 1)) -
          (((k : ℕ) + 1 : ℕ) : MvPowerSeries σ A) * X a ^ (k : ℕ) * G.delta J' hJ' hh (X a)) := by
      rw [hΘr, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_natCast]
      ring
    rw [e]
    refine Ideal.sub_mem _ hs (Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ ?_)
    rw [← hJc]
    exact G.delta_X_pow_sub_mem J' hJ' hh hc a k
  have hΘmem : Θ r' ∈ coeffIdeal (σ := σ) (Ideal.span {c}) := by
    obtain ⟨u, hu⟩ := hda
    have e : Θ r' = ↑u⁻¹ * (G.delta J' hJ' hh (X a) * Θ r') := by
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e]; exact Ideal.mul_mem_left _ _ hmem
  obtain ⟨y, hy⟩ := coeffIdeal_span_eq hΘmem
  obtain ⟨w, hw⟩ := hΘ.2 y
  have hrw : r' = c • w := hΘ.1 (by rw [map_smul, hw, hy, MvPowerSeries.smul_eq_C_mul])
  intro k
  have hk := congrFun hrw (Fin.castSucc k)
  simp only [r', Fin.lastCases_castSucc, Pi.smul_apply] at hk
  have hkm : C ((((k : ℕ) + 1 : ℕ) : A)) * s k.succ ∈ coeffIdeal (σ := σ) (Ideal.span {c}) := by
    rw [← MvPowerSeries.smul_eq_C_mul, hk, MvPowerSeries.smul_eq_C_mul]
    exact Ideal.mul_mem_right _ _ (C_mem_coeffIdeal (Ideal.mem_span_singleton_self c))
  obtain ⟨z, hz⟩ := coeffIdeal_span_eq (mem_of_natCast_mul_mem hp (Nat.succ_pos _)
    (by omega) hpc hkm)
  exact ⟨z, by rw [hz, MvPowerSeries.smul_eq_C_mul]⟩

/-- **The cyclic quotient** `A⟦U⟧^{⟨h⟩} = A⟦Γ⟧`: for a point `h` with `[q+1] h = 0`
(`q + 1` prime) and `h_a = c`, there are invariant series `Γ = (N(U_a), W_j)` such that
`A⟦U⟧` is free over `A⟦Γ⟧` with basis `1, U_a, …, U_a^q`, the substitution `Y ↦ Γ` is injective,
and its image is exactly the ring of `T_h`-invariants. -/
theorem cyclicQuotient [IsDomain A] [ValuationRing A] [CharZero A] (hc : c ≠ 0)
    (hAsep : CSep c A) (hAprec : CPrec c A) {q : ℕ} (hp : (q + 1).Prime)
    (hord : (G.nsmulPt J' h hh (q + 1)).1 = 0) {a : σ} (ha : h a = c) :
    ∃ (Γ : σ → MvPowerSeries σ A) (hΓ : HasSubst Γ),
      (∀ i, G.trans J' hh (Γ i) = Γ i) ∧
      Function.Bijective (decompMap Γ hΓ a q) ∧
      Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A) ∧
      ∀ f : MvPowerSeries σ A, G.trans J' hh f = f ↔
        ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst Γ r := by
  obtain ⟨lam, hlam⟩ := G.pow_dvd_prime J' hJ' hh hc hp hord ha
  have hlam' : c ^ (q + 1 - 1) * lam = ((q + 1 : ℕ) : A) := hlam.symm
  have hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c} := by
    have hq1 : 1 ≤ q := by have := hp.two_le; omega
    rw [← hlam', show q + 1 - 1 = (q - 1) + 1 by omega, pow_succ, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c))
  have ht : ∀ j, ∃ s : A, h j = c * s := fun j => by
    have hj := hh j
    rw [hJ'] at hj
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hj
    exact ⟨s, by rw [← hs, mul_comm]⟩
  choose t0 ht0 using ht
  let t : σ → A := Function.update t0 a 0
  have hta : t a = 0 := by simp [t]
  choose W hWinv hW0 hWc using fun j =>
    G.exists_invariant_coord J' hJ' hh hc hp hord hlam' ha (ht0 j)
  let Γ : σ → MvPowerSeries σ A := fun i => if i = a then G.norm J' h hh q (X a) else W i
  have hΓ0 : ∀ i, constantCoeff (Γ i) = 0 := fun i => by
    by_cases hi : i = a
    · simp only [Γ, if_pos hi]; exact G.constantCoeff_norm_X J' hh q a
    · simp only [Γ, if_neg hi]; exact hW0 i
  have hΓs : HasSubst Γ := hasSubst_of_constantCoeff_zero hΓ0
  have hinv : ∀ i, G.trans J' hh (Γ i) = Γ i := fun i => by
    by_cases hi : i = a
    · simp only [Γ, if_pos hi]; exact G.norm_invariant J' h hh q hord (X a)
    · simp only [Γ, if_neg hi]; exact hWinv i
  have hJc : coeffIdeal (σ := σ) J'.I = coeffIdeal (Ideal.span {c}) := by rw [hJ']
  have hΘ : Function.Bijective (decompMap Γ hΓs a q) := by
    refine decomp_bijective hc hAsep hAprec hΓs t hta ?_ ?_
    · simp only [Γ, if_pos rfl]
      rw [← hJc]
      exact G.norm_sub_pow_mem J' h hh q (X a)
    · intro j hj
      simp only [Γ, if_neg hj, triPt, t, Function.update_of_ne hj]
      rw [← hJc]
      exact hWc j
  have hda : IsUnit (G.delta J' hJ' hh (X a)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have := G.constantCoeff_delta_X J' hJ' hh a
    rw [ha] at this
    rw [mul_left_cancel₀ hc (this.trans (mul_one c).symm)]
    exact isUnit_one
  have hd1 : G.delta J' hJ' hh (1 : MvPowerSeries σ A) = 0 := by
    simpa using G.delta_C J' hJ' hh hc 1
  have hδ : ∀ s : Fin (q + 1) → MvPowerSeries σ A,
      G.trans J' hh (decompMap Γ hΓs a q s) = decompMap Γ hΓs a q s →
      ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) *
        G.delta J' hJ' hh (X a ^ ((k : ℕ) + 1)) = 0 := by
    intro s hs
    have e1 : ∀ k : Fin (q + 1), G.delta J' hJ' hh (MvPowerSeries.subst Γ (s k) * X a ^ (k : ℕ)) =
        MvPowerSeries.subst Γ (s k) * G.delta J' hJ' hh (X a ^ (k : ℕ)) := fun k =>
      G.delta_invariant_mul J' hJ' hh hc (G.trans_subst_of_invariant J' hh hΓs hinv (s k)) _
    have h0 := G.delta_eq_zero_of_invariant J' hJ' hh hc hs
    rw [decompMap_apply, ← G.deltaLin_apply J' hJ' hh hc, map_sum] at h0
    simp only [G.deltaLin_apply J' hJ' hh hc, e1] at h0
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, hd1, mul_zero, zero_add] at h0
    simpa only [Fin.val_succ] using h0
  have hdesc : ∀ n, ∀ s : Fin (q + 1) → MvPowerSeries σ A,
      ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) *
        G.delta J' hJ' hh (X a ^ ((k : ℕ) + 1)) = 0 →
      ∀ k : Fin q, ∃ y, s k.succ = c ^ n • y := by
    intro n
    induction n with
    | zero => intro s _ k; exact ⟨s k.succ, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro s hs k
      have hst := G.descent_step J' hJ' hh hc hp hpc hda hΓs hΘ s
        (by rw [hs]; exact Submodule.zero_mem _)
      choose y hy using hst
      let s' : Fin (q + 1) → MvPowerSeries σ A := Fin.cases 0 y
      have hs' : ∑ k : Fin q, MvPowerSeries.subst Γ (s' k.succ) *
          G.delta J' hJ' hh (X a ^ ((k : ℕ) + 1)) = 0 := by
        apply cTorsionFree_mvPowerSeries hc
        rw [Finset.smul_sum, ← hs]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [s', Fin.cases_succ]
        rw [hy k, ← coe_substAlgHom hΓs, map_smul, smul_mul_assoc]
      obtain ⟨z, hz⟩ := ih s' hs' k
      simp only [s', Fin.cases_succ] at hz
      exact ⟨z, by rw [hy k, hz, smul_smul, ← pow_succ']⟩
  refine ⟨Γ, hΓs, hinv, hΘ, ?_, ?_⟩
  · intro r r' hrr
    have := hΘ.1 (show decompMap Γ hΓs a q (fun k => if k = 0 then r else 0) =
        decompMap Γ hΓs a q (fun k => if k = 0 then r' else 0) by
      rw [decompMap_single0, decompMap_single0, hrr])
    simpa using congrFun this 0
  · intro f
    constructor
    · intro hf
      obtain ⟨r, rfl⟩ := hΘ.2 f
      have hzero : ∀ k : Fin q, r k.succ = 0 := fun k =>
        cSep_mvPowerSeries hAsep _ fun n => hdesc n r (hδ r hf) k
      refine ⟨r 0, ?_⟩
      have hr : r = fun k => if k = 0 then r 0 else 0 := by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp
        · simp [hzero k, Fin.succ_ne_zero]
      conv_lhs => rw [hr]
      exact decompMap_single0 Γ hΓs a q (r 0)
    · rintro ⟨r, rfl⟩
      exact G.trans_subst_of_invariant J' hh hΓs hinv r

end IntFGL

end Cyclic

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
