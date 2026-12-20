/- Ravel Project, various models
**Invariants of an abstract automorphism `T ≡ id (mod c)`** (step (b)3).

For an `A`-algebra endomorphism `T` of `A⟦U⟧` with `T x ≡ x` modulo `c` for all `x`:
* `adelta`: `δ x = (T x - x)/c`, with `C_mul_adelta`, `adelta_eq_of_mul`, `adelta_mul` (twisted
  Leibniz), `adeltaLin`, `adelta_X_pow_sub_mem`, `adelta_invariant_mul`.
* `invariant_mem_range`: if `δ U_a` is a unit, `Γ` is `T`-invariant and `decompMap Γ` is
  bijective, every `T`-invariant series lies in the image of `subst Γ`.
* `subst_injective_of_decomp`: `decompMap Γ` bijective ⇒ `subst Γ` injective.
* `rename_mem_coeffIdeal`, `rename_mem_ordIdeal`: renaming preserves the filtrations.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientCyclic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section Abstract
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [IsDomain A] {τ : Type*} {c : A} (hc : c ≠ 0)
  (T : MvPowerSeries τ A →ₐ[A] MvPowerSeries τ A)
  (hT : ∀ x, T x - x ∈ coeffIdeal (σ := τ) (Ideal.span {c}))
include hc hT

/-- `δ x = (T x - x) / c`. -/
def adelta (x : MvPowerSeries τ A) : MvPowerSeries τ A := (coeffIdeal_span_eq (hT x)).choose

theorem C_mul_adelta (x : MvPowerSeries τ A) : C c * adelta T hT x = T x - x :=
  (coeffIdeal_span_eq (hT x)).choose_spec.symm

theorem adelta_eq_of_mul {x y : MvPowerSeries τ A} (hy : C c * y = T x - x) :
    y = adelta T hT x := by
  ext d
  have h1 := congrArg (coeff d) (hy.trans (C_mul_adelta hc T hT x).symm)
  rw [coeff_C_mul, coeff_C_mul] at h1
  exact mul_left_cancel₀ hc h1

theorem adelta_add (x y : MvPowerSeries τ A) :
    adelta T hT (x + y) = adelta T hT x + adelta T hT y :=
  (adelta_eq_of_mul hc T hT (by rw [mul_add, C_mul_adelta hc T hT, C_mul_adelta hc T hT, map_add]; ring)).symm

theorem adelta_smul (m : A) (x : MvPowerSeries τ A) :
    adelta T hT (m • x) = m • adelta T hT x := by
  refine (adelta_eq_of_mul hc T hT ?_).symm
  rw [map_smul, ← smul_sub, ← C_mul_adelta hc T hT, MvPowerSeries.smul_eq_C_mul,
    MvPowerSeries.smul_eq_C_mul]
  ring

theorem adelta_mul (x y : MvPowerSeries τ A) :
    adelta T hT (x * y) = adelta T hT x * T y + x * adelta T hT y := by
  refine (adelta_eq_of_mul hc T hT ?_).symm
  rw [mul_add, ← mul_assoc, C_mul_adelta hc T hT, mul_left_comm, C_mul_adelta hc T hT, map_mul]; ring

theorem adelta_one : adelta T hT 1 = 0 :=
  (adelta_eq_of_mul hc T hT (by rw [mul_zero, map_one, sub_self])).symm

/-- `δ` as a linear map. -/
def adeltaLin : Module.End A (MvPowerSeries τ A) where
  toFun := adelta T hT
  map_add' := adelta_add hc T hT
  map_smul' := adelta_smul hc T hT

theorem adeltaLin_apply (x : MvPowerSeries τ A) : adeltaLin hc T hT x = adelta T hT x := rfl

theorem adelta_eq_zero_of_invariant {x : MvPowerSeries τ A} (hx : T x = x) :
    adelta T hT x = 0 :=
  (adelta_eq_of_mul hc T hT (by rw [mul_zero, hx, sub_self])).symm

theorem adelta_invariant_mul {x : MvPowerSeries τ A} (hx : T x = x) (y : MvPowerSeries τ A) :
    adelta T hT (x * y) = x * adelta T hT y := by
  rw [adelta_mul hc T hT, adelta_eq_zero_of_invariant hc T hT hx, zero_mul, zero_add]

theorem adelta_X_pow_sub_mem (a : τ) (k : ℕ) :
    adelta T hT (X a ^ (k + 1)) - ((k + 1 : ℕ) : MvPowerSeries τ A) * X a ^ k *
      adelta T hT (X a) ∈ coeffIdeal (σ := τ) (Ideal.span {c}) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hL : adelta T hT (X a ^ (k + 1) * X a) - (adelta T hT (X a ^ (k + 1)) * X a +
        X a ^ (k + 1) * adelta T hT (X a)) ∈ coeffIdeal (σ := τ) (Ideal.span {c}) := by
      rw [adelta_mul hc T hT, add_sub_add_right_eq_sub, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (hT _)
    have e : adelta T hT (X a ^ (k + 1 + 1)) - ((k + 1 + 1 : ℕ) : MvPowerSeries τ A) *
        X a ^ (k + 1) * adelta T hT (X a) =
        (adelta T hT (X a ^ (k + 1) * X a) - (adelta T hT (X a ^ (k + 1)) * X a +
          X a ^ (k + 1) * adelta T hT (X a))) +
        (adelta T hT (X a ^ (k + 1)) - ((k + 1 : ℕ) : MvPowerSeries τ A) * X a ^ k *
          adelta T hT (X a)) * X a := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Ideal.add_mem _ hL (Ideal.mul_mem_right _ _ ih)

variable [Fintype τ] [DecidableEq τ]

/-- **Abstract descent step.** -/
theorem adescent_step {q : ℕ} (hp : (q + 1).Prime) (hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c})
    {a : τ} (hda : IsUnit (adelta T hT (X a))) {Γ : τ → MvPowerSeries τ A} (hΓ : HasSubst Γ)
    (hΘ : Function.Bijective (decompMap Γ hΓ a q)) (s : Fin (q + 1) → MvPowerSeries τ A)
    (hs : ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) * adelta T hT (X a ^ ((k : ℕ) + 1))
      ∈ coeffIdeal (σ := τ) (Ideal.span {c})) :
    ∀ k : Fin q, ∃ y, s k.succ = c • y := by
  set Θ := decompMap Γ hΓ a q
  let r' : Fin (q + 1) → MvPowerSeries τ A :=
    Fin.lastCases 0 fun k : Fin q => (((k : ℕ) + 1 : ℕ) : A) • s k.succ
  have hsubC : ∀ (m : A) (x : MvPowerSeries τ A),
      MvPowerSeries.subst Γ (m • x) = C m * MvPowerSeries.subst Γ x := fun m x => by
    rw [← coe_substAlgHom hΓ, map_smul, MvPowerSeries.smul_eq_C_mul]
  have hΘr : Θ r' = ∑ k : Fin q, C ((((k : ℕ) + 1 : ℕ) : A)) *
      MvPowerSeries.subst Γ (s k.succ) * X a ^ (k : ℕ) := by
    rw [decompMap_apply, Fin.sum_univ_castSucc]
    simp only [r', Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc]
    rw [← coe_substAlgHom hΓ, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_substAlgHom, hsubC]
  have hmem : adelta T hT (X a) * Θ r' ∈ coeffIdeal (σ := τ) (Ideal.span {c}) := by
    have e : adelta T hT (X a) * Θ r' =
        ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) * adelta T hT (X a ^ ((k : ℕ) + 1)) -
        ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) * (adelta T hT (X a ^ ((k : ℕ) + 1)) -
          (((k : ℕ) + 1 : ℕ) : MvPowerSeries τ A) * X a ^ (k : ℕ) * adelta T hT (X a)) := by
      rw [hΘr, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_natCast]
      ring
    rw [e]
    exact Ideal.sub_mem _ hs (Submodule.sum_mem _ fun k _ =>
      Ideal.mul_mem_left _ _ (adelta_X_pow_sub_mem hc T hT a k))
  have hΘmem : Θ r' ∈ coeffIdeal (σ := τ) (Ideal.span {c}) := by
    obtain ⟨u, hu⟩ := hda
    have e : Θ r' = ↑u⁻¹ * (adelta T hT (X a) * Θ r') := by
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e]; exact Ideal.mul_mem_left _ _ hmem
  obtain ⟨y, hy⟩ := coeffIdeal_span_eq hΘmem
  obtain ⟨w, hw⟩ := hΘ.2 y
  have hrw : r' = c • w := hΘ.1 (by rw [map_smul, hw, hy, MvPowerSeries.smul_eq_C_mul])
  intro k
  have hk := congrFun hrw (Fin.castSucc k)
  simp only [r', Fin.lastCases_castSucc, Pi.smul_apply] at hk
  have hkm : C ((((k : ℕ) + 1 : ℕ) : A)) * s k.succ ∈ coeffIdeal (σ := τ) (Ideal.span {c}) := by
    rw [← MvPowerSeries.smul_eq_C_mul, hk, MvPowerSeries.smul_eq_C_mul]
    exact Ideal.mul_mem_right _ _ (C_mem_coeffIdeal (Ideal.mem_span_singleton_self c))
  obtain ⟨z, hz⟩ := coeffIdeal_span_eq (mem_of_natCast_mul_mem hp (Nat.succ_pos _)
    (by omega) hpc hkm)
  exact ⟨z, by rw [hz, MvPowerSeries.smul_eq_C_mul]⟩

/-- **Invariants lie in the image** of `subst Γ`. -/
theorem invariant_mem_range (hAsep : CSep c A) {q : ℕ} (hp : (q + 1).Prime)
    (hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c}) {a : τ} (hda : IsUnit (adelta T hT (X a)))
    {Γ : τ → MvPowerSeries τ A} (hΓ : HasSubst Γ)
    (hΓT : ∀ r : MvPowerSeries τ A, T (MvPowerSeries.subst Γ r) = MvPowerSeries.subst Γ r)
    (hΘ : Function.Bijective (decompMap Γ hΓ a q)) {f : MvPowerSeries τ A} (hf : T f = f) :
    ∃ r : MvPowerSeries τ A, f = MvPowerSeries.subst Γ r := by
  have hδ : ∀ s : Fin (q + 1) → MvPowerSeries τ A,
      T (decompMap Γ hΓ a q s) = decompMap Γ hΓ a q s →
      ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) *
        adelta T hT (X a ^ ((k : ℕ) + 1)) = 0 := by
    intro s hs
    have e1 : ∀ k : Fin (q + 1), adelta T hT (MvPowerSeries.subst Γ (s k) * X a ^ (k : ℕ)) =
        MvPowerSeries.subst Γ (s k) * adelta T hT (X a ^ (k : ℕ)) := fun k =>
      adelta_invariant_mul hc T hT (hΓT (s k)) _
    have h0 := adelta_eq_zero_of_invariant hc T hT hs
    rw [decompMap_apply, ← adeltaLin_apply hc T hT, map_sum] at h0
    simp only [adeltaLin_apply hc T hT, e1] at h0
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, adelta_one hc T hT, mul_zero, zero_add] at h0
    simpa only [Fin.val_succ] using h0
  have hdesc : ∀ n, ∀ s : Fin (q + 1) → MvPowerSeries τ A,
      ∑ k : Fin q, MvPowerSeries.subst Γ (s k.succ) *
        adelta T hT (X a ^ ((k : ℕ) + 1)) = 0 →
      ∀ k : Fin q, ∃ y, s k.succ = c ^ n • y := by
    intro n
    induction n with
    | zero => intro s _ k; exact ⟨s k.succ, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro s hs k
      have hst := adescent_step hc T hT hp hpc hda hΓ hΘ s (by rw [hs]; exact Submodule.zero_mem _)
      choose y hy using hst
      let s' : Fin (q + 1) → MvPowerSeries τ A := Fin.cases 0 y
      have hs' : ∑ k : Fin q, MvPowerSeries.subst Γ (s' k.succ) *
          adelta T hT (X a ^ ((k : ℕ) + 1)) = 0 := by
        apply cTorsionFree_mvPowerSeries hc
        rw [Finset.smul_sum, ← hs]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [s', Fin.cases_succ]
        rw [hy k, ← coe_substAlgHom hΓ, map_smul, smul_mul_assoc]
      obtain ⟨z, hz⟩ := ih s' hs' k
      simp only [s', Fin.cases_succ] at hz
      exact ⟨z, by rw [hy k, hz, smul_smul, ← pow_succ']⟩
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
  exact decompMap_single0 Γ hΓ a q (r 0)

end Abstract

section Inj
variable {A : Type*} [CommRing A] {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem subst_injective_of_decomp {Γ : τ → MvPowerSeries τ A} (hΓ : HasSubst Γ) {a : τ} {q : ℕ}
    (hΘ : Function.Bijective (decompMap Γ hΓ a q)) :
    Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries τ A → MvPowerSeries τ A) := by
  intro r r' hrr
  have := hΘ.1 (show decompMap Γ hΓ a q (fun k => if k = 0 then r else 0) =
      decompMap Γ hΓ a q (fun k => if k = 0 then r' else 0) by
    rw [decompMap_single0, decompMap_single0, hrr])
  simpa using congrFun this 0

end Inj

section Rename
variable {A : Type*} [CommRing A] {σ τ : Type*}

theorem rename_mem_coeffIdeal (e : σ ↪ τ) (I : Ideal A) {f : MvPowerSeries σ A}
    (hf : f ∈ coeffIdeal I) : rename e f ∈ coeffIdeal (σ := τ) I := by
  classical
  rw [mem_coeffIdeal] at hf ⊢
  intro d
  by_cases hd : ∃ x, Finsupp.embDomain e x = d
  · obtain ⟨x, rfl⟩ := hd
    rw [coeff_embDomain_rename]; exact hf x
  · rw [coeff_rename_eq_zero]
    · exact I.zero_mem
    · rintro ⟨x, hx⟩; exact hd ⟨x, by rw [Finsupp.embDomain_eq_mapDomain]; exact hx⟩

theorem rename_mem_ordIdeal (e : σ ↪ τ) {r : ℕ} {f : MvPowerSeries σ A}
    (hf : f ∈ ordIdeal r) : rename e f ∈ ordIdeal (σ := τ) r := by
  classical
  intro d hd
  by_cases hdd : ∃ x, Finsupp.embDomain e x = d
  · obtain ⟨x, rfl⟩ := hdd
    rw [coeff_embDomain_rename]
    refine hf x ?_
    have : Finsupp.degree (Finsupp.embDomain e x) = Finsupp.degree x := by
      simp [Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
    omega
  · rw [coeff_rename_eq_zero]
    rintro ⟨x, hx⟩; exact hdd ⟨x, by rw [Finsupp.embDomain_eq_mapDomain]; exact hx⟩

end Rename

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
