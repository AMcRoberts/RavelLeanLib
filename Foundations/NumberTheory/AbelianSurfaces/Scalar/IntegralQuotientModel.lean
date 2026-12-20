/- Ravel Project, various models
**The model decomposition** `A⟦U⟧ = ⊕_{k ≤ q} A⟦U_a^(q+1), U_j⟧ · U_a^k` (step (b)2).

* `powPt a q`: the substitution `U_a ↦ U_a^(q+1)`, `U_j ↦ U_j`; `coeff_subst_powPt`.
* `modelMap a q`: `(r_k)_{k ≤ q} ↦ ∑_k r_k(U_a^(q+1), U_j) U_a^k`; `modelMap_bijective`.
* `triPt t`: `U_i ↦ U_i - t_i U_a` (`t_a = 0`); `subst_triPt_bijective`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientLift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section Model
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] [DecidableEq σ] (a : σ) (q : ℕ)

/-- `U_a ↦ U_a^(q+1)`, `U_j ↦ U_j`. -/
def powPt : σ → MvPowerSeries σ A := fun i => if i = a then X a ^ (q + 1) else X i

theorem hasSubst_powPt : HasSubst (powPt (A := A) a q) :=
  hasSubst_of_constantCoeff_zero fun i => by
    unfold powPt
    split_ifs
    · rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero q)]
    · exact constantCoeff_X i

/-- Exponent scaling `e ↦ e + q e_a δ_a`. -/
def scl (e : σ →₀ ℕ) : σ →₀ ℕ := e + Finsupp.single a (q * e a)

theorem scl_apply_self (e : σ →₀ ℕ) : scl a q e a = (q + 1) * e a := by
  simp [scl]; ring

theorem scl_apply_ne (e : σ →₀ ℕ) {i : σ} (hi : i ≠ a) : scl a q e i = e i := by
  simp [scl, Ne.symm hi]

theorem scl_add (e e' : σ →₀ ℕ) : scl a q (e + e') = scl a q e + scl a q e' := by
  ext i
  by_cases hi : i = a
  · subst hi; simp only [Finsupp.add_apply, scl_apply_self]; ring
  · simp only [Finsupp.add_apply, scl_apply_ne a q _ hi]

theorem prod_powPt (e : σ →₀ ℕ) :
    (e.prod fun s n => (powPt (A := A) a q s) ^ n) = monomial (scl a q e) 1 := by
  induction e using Finsupp.induction_linear with
  | zero => simp [scl]
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hf, hg,
      monomial_mul_monomial, one_mul, scl_add]
  | single i n =>
    rw [Finsupp.prod_single_index (h := fun s n => powPt (A := A) a q s ^ n) (pow_zero _)]
    unfold powPt
    split_ifs with h
    · subst h
      rw [← pow_mul, X_pow_eq]
      have hs : scl i q (Finsupp.single i n) = Finsupp.single i ((q + 1) * n) := by
        ext j
        by_cases hj : j = i
        · subst hj; rw [scl_apply_self]; simp
        · rw [scl_apply_ne _ _ _ hj]; simp [Ne.symm hj]
      rw [hs]
    · rw [X_pow_eq]
      have hs : scl a q (Finsupp.single i n) = Finsupp.single i n := by
        ext j
        by_cases hj : j = a
        · subst hj; rw [scl_apply_self]; simp [Ne.symm h]
        · rw [scl_apply_ne _ _ _ hj]
      rw [hs]

theorem scl_update {d : σ →₀ ℕ} {m : ℕ} (hm : d a = (q + 1) * m) :
    scl a q (Finsupp.update d a m) = d := by
  ext i
  by_cases hi : i = a
  · subst hi; rw [scl_apply_self, Finsupp.update_apply, if_pos rfl, hm]
  · rw [scl_apply_ne _ _ _ hi, Finsupp.update_apply, if_neg hi]

theorem scl_injective : Function.Injective (scl a q) := by
  intro e e' h
  ext i
  by_cases hi : i = a
  · subst hi
    have := congrArg (· i) h
    simp only [scl_apply_self] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) this
  · have := congrArg (· i) h
    simpa only [scl_apply_ne _ _ _ hi] using this

/-- **Coefficients after `U_a ↦ U_a^(q+1)`.** -/
theorem coeff_subst_powPt (r : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (MvPowerSeries.subst (powPt a q) r) =
      if (q + 1) ∣ d a then coeff (Finsupp.update d a (d a / (q + 1))) r else 0 := by
  rw [coeff_subst (hasSubst_powPt a q)]
  simp only [prod_powPt, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hdv
  · have he : d = scl a q (Finsupp.update d a (d a / (q + 1))) :=
      (scl_update a q (Nat.mul_div_cancel' hdv).symm).symm
    rw [finsum_eq_single _ (Finsupp.update d a (d a / (q + 1)))]
    · rw [if_pos he]
    · intro e he'
      rw [if_neg]
      intro hd
      exact he' (scl_injective a q (hd.symm.trans he))
  · refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    rw [if_neg]
    intro hd
    apply hdv
    rw [hd, scl_apply_self]
    exact dvd_mul_right _ _

theorem coeff_subst_powPt_mul_X_pow (r : MvPowerSeries σ A) (d : σ →₀ ℕ) (k : ℕ) :
    coeff d (MvPowerSeries.subst (powPt a q) r * X a ^ k) =
      if k ≤ d a ∧ (q + 1) ∣ d a - k then
        coeff (Finsupp.update d a ((d a - k) / (q + 1))) r else 0 := by
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases hk : k ≤ d a
  · rw [if_pos (Finsupp.single_le_iff.mpr hk), coeff_subst_powPt]
    have hda : (d - Finsupp.single a k) a = d a - k := by simp
    have hup : Finsupp.update (d - Finsupp.single a k) a ((d a - k) / (q + 1)) =
        Finsupp.update d a ((d a - k) / (q + 1)) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp [Finsupp.update_apply]
      · rw [Finsupp.update_apply, Finsupp.update_apply, if_neg hi, if_neg hi]
        simp [Ne.symm hi]
    rw [hda, hup]
    by_cases hdv : (q + 1) ∣ d a - k
    · rw [if_pos hdv, if_pos ⟨hk, hdv⟩]
    · rw [if_neg hdv, if_neg (fun h => hdv h.2)]
  · rw [if_neg (fun h => hk (Finsupp.single_le_iff.mp h)), if_neg (fun h => hk h.1)]

theorem cond_iff_mod {D k : ℕ} (hk : k < q + 1) :
    (k ≤ D ∧ (q + 1) ∣ D - k) ↔ k = D % (q + 1) := by
  constructor
  · rintro ⟨h1, ⟨m, hm⟩⟩
    have : D = k + (q + 1) * m := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · rintro rfl
    exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod D⟩

/-- **The model map** `(r_k) ↦ ∑_k r_k(U_a^(q+1), U_j) U_a^k`. -/
def modelMap : (Fin (q + 1) → MvPowerSeries σ A) →ₗ[A] MvPowerSeries σ A where
  toFun r := ∑ k, MvPowerSeries.subst (powPt a q) (r k) * X a ^ (k : ℕ)
  map_add' r r' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, ← coe_substAlgHom (hasSubst_powPt a q), map_add, add_mul]
  map_smul' c r := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, ← coe_substAlgHom (hasSubst_powPt a q), map_smul, RingHom.id_apply,
      smul_mul_assoc]

theorem modelMap_apply (r : Fin (q + 1) → MvPowerSeries σ A) :
    modelMap a q r = ∑ k, MvPowerSeries.subst (powPt a q) (r k) * X a ^ (k : ℕ) := rfl

/-- The inverse of the model map: extract `r_k`. -/
def modelInv (f : MvPowerSeries σ A) : Fin (q + 1) → MvPowerSeries σ A := fun k e =>
  coeff (scl a q e + Finsupp.single a (k : ℕ)) f

theorem coeff_modelMap (r : Fin (q + 1) → MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (modelMap a q r) = coeff (Finsupp.update d a ((d a - d a % (q + 1)) / (q + 1)))
      (r ⟨d a % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
  rw [modelMap_apply, map_sum]
  simp only [coeff_subst_powPt_mul_X_pow]
  rw [Finset.sum_eq_single ⟨d a % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩]
  · rw [if_pos ((cond_iff_mod q (Nat.mod_lt _ (Nat.succ_pos q))).mpr rfl)]
  · intro k _ hk
    rw [if_neg]
    intro h
    exact hk (Fin.ext ((cond_iff_mod q k.isLt).mp h))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem modelMap_modelInv (f : MvPowerSeries σ A) : modelMap a q (modelInv a q f) = f := by
  ext d
  rw [coeff_modelMap]
  change coeff (scl a q _ + Finsupp.single a (d a % (q + 1))) f = _
  have hm : d a - d a % (q + 1) = (q + 1) * ((d a - d a % (q + 1)) / (q + 1)) :=
    (Nat.mul_div_cancel' (Nat.dvd_sub_mod _)).symm
  have hexp : scl a q (Finsupp.update d a ((d a - d a % (q + 1)) / (q + 1))) +
      Finsupp.single a (d a % (q + 1)) = d := by
    ext i
    by_cases hi : i = a
    · subst hi
      rw [Finsupp.add_apply, scl_apply_self, Finsupp.update_apply, if_pos rfl, ← hm,
        Finsupp.single_eq_same]
      exact Nat.sub_add_cancel (Nat.mod_le _ _)
    · rw [Finsupp.add_apply, scl_apply_ne _ _ _ hi, Finsupp.update_apply, if_neg hi,
        Finsupp.single_eq_of_ne hi, add_zero]
  rw [hexp]

theorem modelInv_modelMap (r : Fin (q + 1) → MvPowerSeries σ A) :
    modelInv a q (modelMap a q r) = r := by
  funext k
  ext e
  change coeff (scl a q e + Finsupp.single a (k : ℕ)) (modelMap a q r) = _
  rw [coeff_modelMap]
  have hD : (scl a q e + Finsupp.single a (k : ℕ)) a = (q + 1) * e a + k := by
    rw [Finsupp.add_apply, scl_apply_self, Finsupp.single_eq_same]
  have hmod : ((q + 1) * e a + k) % (q + 1) = k := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  have hk : (⟨(scl a q e + Finsupp.single a (k : ℕ)) a % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ :
      Fin (q + 1)) = k := Fin.ext (by
        show (scl a q e + Finsupp.single a (k : ℕ)) a % (q + 1) = k
        rw [hD, hmod])
  rw [hk]
  have hexp : Finsupp.update (scl a q e + Finsupp.single a (k : ℕ)) a
      (((scl a q e + Finsupp.single a (k : ℕ)) a -
        (scl a q e + Finsupp.single a (k : ℕ)) a % (q + 1)) / (q + 1)) = e := by
    ext i
    by_cases hi : i = a
    · subst hi
      rw [Finsupp.update_apply, if_pos rfl, hD, hmod, Nat.add_sub_cancel,
        Nat.mul_div_cancel_left _ (Nat.succ_pos q)]
    · rw [Finsupp.update_apply, if_neg hi, Finsupp.add_apply, scl_apply_ne _ _ _ hi,
        Finsupp.single_eq_of_ne hi, add_zero]
  rw [hexp]

/-- **The model decomposition is bijective.** -/
theorem modelMap_bijective : Function.Bijective (modelMap (A := A) a q) :=
  ⟨Function.LeftInverse.injective (modelInv_modelMap a q),
    Function.RightInverse.surjective (modelMap_modelInv a q)⟩

/-- `U_i ↦ U_i - t_i U_a`. -/
def triPt (t : σ → A) : σ → MvPowerSeries σ A := fun i => X i - C (t i) * X a

theorem hasSubst_triPt (t : σ → A) : HasSubst (triPt a t) :=
  hasSubst_of_constantCoeff_zero fun i => by
    simp [triPt, constantCoeff_X]

theorem subst_triPt_X_self (t : σ → A) (ht : t a = 0) :
    MvPowerSeries.subst (triPt a t) (X a : MvPowerSeries σ A) = X a := by
  rw [subst_X (hasSubst_triPt a t)]
  simp [triPt, ht]

theorem subst_triPt_neg (t : σ → A) (ht : t a = 0) (f : MvPowerSeries σ A) :
    MvPowerSeries.subst (triPt a t) (MvPowerSeries.subst (triPt a (-t)) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_triPt a (-t)) (hasSubst_triPt a t)]
  have hC : ∀ c : A, MvPowerSeries.subst (triPt a t) (C c : MvPowerSeries σ A) = C c := fun c => by
    rw [← coe_substAlgHom (hasSubst_triPt a t), MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
  have : (fun i => MvPowerSeries.subst (triPt a t) (triPt (A := A) a (-t) i)) = X := by
    funext i
    simp only [triPt]
    rw [← coe_substAlgHom (hasSubst_triPt a t), map_sub, map_mul, coe_substAlgHom, hC,
      subst_triPt_X_self a t ht, subst_X (hasSubst_triPt a t)]
    simp only [triPt, Pi.neg_apply, map_neg]
    ring
  rw [this, subst_self]
  rfl

/-- **The triangular substitution is bijective.** -/
theorem subst_triPt_bijective (t : σ → A) (ht : t a = 0) :
    Function.Bijective
      (MvPowerSeries.subst (triPt a t) : MvPowerSeries σ A → MvPowerSeries σ A) := by
  have ht' : (-t) a = 0 := by rw [Pi.neg_apply, ht, neg_zero]
  refine ⟨Function.LeftInverse.injective (g := MvPowerSeries.subst (triPt a (-t))) fun f => ?_,
    Function.RightInverse.surjective (subst_triPt_neg a t ht)⟩
  have := subst_triPt_neg a (-t) ht' f
  rwa [neg_neg] at this

end Model

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
