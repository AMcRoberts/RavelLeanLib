/- Ravel Project, various models
**Lifting bijectivity**: `c`-adic and `U`-adic Neumann arguments (step (b)2).

* `CSep`, `CPrec`, `CTorsionFree`: `c`-adic separation, precompleteness, torsion-freeness;
  inherited by `MvPowerSeries σ A` and by `ι → M`.
* `bijective_of_bijective_modC`: an `A`-linear map between `c`-adically separated modules
  (precomplete source, torsion-free target) which is bijective modulo `c` is bijective.
* `subst_sub_subst_mem`: substitutions of congruent arguments are congruent modulo `I`.
* `bijective_of_X_sub_mem_ord`: an `A`-algebra endomorphism of `A⟦U⟧` with
  `S(U_i) ≡ U_i` modulo `ord 2` that preserves constant terms is bijective (formal inverse
  function theorem, exact `U`-adic Neumann series).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientInvariants
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section CAdic
variable {A : Type*} [CommRing A] (c : A)

/-- `c`-adically separated. -/
def CSep (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ x : M, (∀ n : ℕ, ∃ y : M, x = c ^ n • y) → x = 0

/-- `c`-adically precomplete. -/
def CPrec (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ f : ℕ → M, (∀ n, ∃ y : M, f (n + 1) - f n = c ^ n • y) →
    ∃ L : M, ∀ n, ∃ y : M, f n - L = c ^ n • y

/-- `c` is a non-zero-divisor on `M`. -/
def CTorsionFree (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ x : M, c • x = 0 → x = 0

variable {c}

theorem CTorsionFree.pow {M : Type*} [AddCommGroup M] [Module A M] (h : CTorsionFree c M)
    (n : ℕ) (x : M) (hx : c ^ n • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => rwa [pow_zero, one_smul] at hx
  | succ n ih =>
    rw [pow_succ, mul_smul] at hx
    exact h x (ih _ hx)

/-- **Lifting bijectivity from `M / c` to `M`.** -/
theorem bijective_of_bijective_modC {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (hsep : CSep c M) (hprec : CPrec c M) (hsep' : CSep c M')
    (htor' : CTorsionFree c M') (S : M →ₗ[A] M')
    (hsurj : ∀ g : M', ∃ f : M, ∃ y : M', g - S f = c • y)
    (hinj : ∀ (f : M) (y : M'), S f = c • y → ∃ f' : M, f = c • f') : Function.Bijective S := by
  constructor
  · refine (injective_iff_map_eq_zero S).mpr fun f hf => hsep f fun n => ?_
    induction n with
    | zero => exact ⟨f, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have hSy : S y = c • 0 := by
        rw [smul_zero]
        exact htor'.pow n _ (by rw [← map_smul, ← hy]; exact hf)
      obtain ⟨y', hy'⟩ := hinj y 0 hSy
      exact ⟨y', by rw [hy, hy', pow_succ, mul_smul]⟩
  · intro g
    choose F Y hFY using hsurj
    let gs : ℕ → M' := fun n => Y^[n] g
    let P : ℕ → M := fun n => ∑ k ∈ Finset.range n, c ^ k • F (gs k)
    have hP : ∀ n, g - S (P n) = c ^ n • gs n := by
      intro n
      induction n with
      | zero => simp [P, gs]
      | succ n ih =>
        have hg : gs (n + 1) = Y (gs n) := Function.iterate_succ_apply' Y n g
        rw [show P (n + 1) = P n + c ^ n • F (gs n) from Finset.sum_range_succ _ _, map_add,
          map_smul, ← sub_sub, ih, ← smul_sub, hFY, smul_smul, ← pow_succ, hg]
    obtain ⟨L, hL⟩ := hprec P fun n => ⟨F (gs n), by simp [P, Finset.sum_range_succ]⟩
    refine ⟨L, ?_⟩
    rw [eq_comm, ← sub_eq_zero]
    refine hsep' _ fun n => ?_
    obtain ⟨y, hy⟩ := hL n
    refine ⟨gs n + S y, ?_⟩
    rw [smul_add, ← map_smul, ← hy, ← hP n, map_sub]
    abel

variable {σ : Type*}

theorem cSep_mvPowerSeries (hA : CSep c A) : CSep c (MvPowerSeries σ A) := by
  intro x hx
  ext d
  rw [map_zero]
  refine hA _ fun n => ?_
  obtain ⟨y, hy⟩ := hx n
  exact ⟨coeff d y, by rw [hy, coeff_smul]; rfl⟩

theorem cPrec_mvPowerSeries (hA : CPrec c A) : CPrec c (MvPowerSeries σ A) := by
  intro f hf
  choose y hy using hf
  have hd : ∀ d : σ →₀ ℕ, ∃ L : A, ∀ n, ∃ z : A, coeff d (f n) - L = c ^ n • z := fun d =>
    hA (fun n => coeff d (f n)) fun n => ⟨coeff d (y n), by rw [← map_sub, hy, coeff_smul]; rfl⟩
  choose L hL using hd
  choose z hz using hL
  refine ⟨show MvPowerSeries σ A from fun d => L d,
    fun n => ⟨show MvPowerSeries σ A from fun d => z d n, ?_⟩⟩
  ext d
  rw [map_sub, coeff_smul]
  exact hz d n

theorem cTorsionFree_mvPowerSeries [IsDomain A] (hc : c ≠ 0) :
    CTorsionFree c (MvPowerSeries σ A) := by
  intro x hx
  ext d
  have := congrArg (coeff d) hx
  rw [coeff_smul, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.mp this).resolve_left hc

theorem cSep_pi {ι M : Type*} [AddCommGroup M] [Module A M] (hM : CSep c M) :
    CSep c (ι → M) := by
  intro x hx
  funext i
  refine hM _ fun n => ?_
  obtain ⟨y, hy⟩ := hx n
  exact ⟨y i, by rw [hy]; rfl⟩

theorem cPrec_pi {ι M : Type*} [AddCommGroup M] [Module A M] (hM : CPrec c M) :
    CPrec c (ι → M) := by
  intro f hf
  choose y hy using hf
  have hd : ∀ i : ι, ∃ L : M, ∀ n, ∃ z : M, f n i - L = c ^ n • z := fun i =>
    hM (fun n => f n i) fun n => ⟨y n i, by rw [← Pi.sub_apply, hy]; rfl⟩
  choose L hL using hd
  choose z hz using hL
  exact ⟨L, fun n => ⟨fun i => z i n, funext fun i => hz i n⟩⟩

end CAdic

section Congr
variable {A : Type*} [CommRing A]

theorem mem_coeffIdeal_iff_map {σ : Type*} (I : Ideal A) (x : MvPowerSeries σ A) :
    x ∈ coeffIdeal I ↔ MvPowerSeries.map (Ideal.Quotient.mk I) x = 0 := by
  constructor
  · intro hx
    ext d
    rw [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hx d
  · intro hx d
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hx, map_zero]

/-- **Substitution respects congruences** of the arguments modulo `I`. -/
theorem subst_sub_subst_mem {σ τ : Type*} {a a' : σ → MvPowerSeries τ A} (ha : HasSubst a)
    (ha' : HasSubst a') (I : Ideal A) (h : ∀ i, a i - a' i ∈ coeffIdeal I)
    (f : MvPowerSeries σ A) :
    MvPowerSeries.subst a f - MvPowerSeries.subst a' f ∈ coeffIdeal (σ := τ) I := by
  rw [mem_coeffIdeal_iff_map, map_sub, map_subst ha, map_subst ha', sub_eq_zero]
  congr 1
  funext i
  rw [← sub_eq_zero, ← map_sub]
  exact (mem_coeffIdeal_iff_map I _).mp (h i)

end Congr

section Neumann
variable {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem eq_zero_of_forall_mem_ordIdeal {f : MvPowerSeries σ A} (hf : ∀ n, f ∈ ordIdeal n) :
    f = 0 := by
  ext d
  rw [map_zero]
  exact hf (Finsupp.degree d + 1) d (Nat.lt_succ_self _)

/-- **Formal inverse function theorem**: `S(U_i) ≡ U_i` modulo `ord 2` and `S` preserves constant
terms, then `S` is bijective. -/
theorem bijective_of_X_sub_mem_ord (S : MvPowerSeries σ A →ₐ[A] MvPowerSeries σ A)
    (hX : ∀ i, S (X i) - X i ∈ ordIdeal 2) (hcc : ∀ f, constantCoeff (S f) = constantCoeff f) :
    Function.Bijective S := by
  have hN : ∀ n (f : MvPowerSeries σ A), f ∈ ordIdeal n → S f - f ∈ ordIdeal (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro f _
      rw [mem_ordIdeal_one, map_sub, hcc, sub_self]
    | succ n ih =>
      intro f hf
      obtain ⟨g, hg, rfl⟩ := exists_eq_sum_X_mul hf
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hSg : S (g i) ∈ ordIdeal n := by
        have := Submodule.add_mem _ (ordIdeal_anti (Nat.le_succ n) (ih _ (hg i))) (hg i)
        rwa [sub_add_cancel] at this
      have e : S (X i * g i) - X i * g i =
          X i * (S (g i) - g i) + (S (X i) - X i) * S (g i) := by rw [map_mul]; ring
      rw [e]
      refine Submodule.add_mem _ ?_ ?_
      · have := mul_mem_ordIdeal (X_mem_ordIdeal_one (A := A) i) (ih _ (hg i))
        rwa [show 1 + (n + 1) = n + 1 + 1 by omega] at this
      · have := mul_mem_ordIdeal (hX i) hSg
        rwa [show 2 + n = n + 1 + 1 by omega] at this
  have hSord : ∀ n (f : MvPowerSeries σ A), f ∈ ordIdeal n → S f ∈ ordIdeal n := fun n f hf => by
    have := Submodule.add_mem _ (ordIdeal_anti (Nat.le_succ n) (hN n f hf)) hf
    rwa [sub_add_cancel] at this
  constructor
  · refine (injective_iff_map_eq_zero S).mpr fun f hf => eq_zero_of_forall_mem_ordIdeal fun n => ?_
    induction n with
    | zero => rw [ordIdeal_zero]; trivial
    | succ n ih =>
      have := Submodule.neg_mem _ (hN n f ih)
      rwa [hf, zero_sub, neg_neg] at this
  · intro g
    let Nl : Module.End A (MvPowerSeries σ A) := S.toLinearMap - 1
    have hNl : ∀ n f, f ∈ ordIdeal n → Nl f ∈ ordIdeal (n + 1) := fun n f hf => hN n f hf
    have hpow : ∀ k, ((-Nl) ^ k) g ∈ ordIdeal k := by
      intro k
      induction k with
      | zero => rw [ordIdeal_zero]; trivial
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply]
        exact Submodule.neg_mem _ (hNl k _ ih)
    let F : ℕ → MvPowerSeries σ A := fun m => ∑ k ∈ Finset.range (m + 1), ((-Nl) ^ k) g
    let f : MvPowerSeries σ A := fun d => coeff d (F (Finsupp.degree d))
    have hfF : ∀ m, f - F m ∈ ordIdeal (m + 1) := by
      intro m d hd
      rw [map_sub, sub_eq_zero]
      change coeff d (F (Finsupp.degree d)) = coeff d (F m)
      have hle : Finsupp.degree d ≤ m := Nat.lt_succ_iff.mp hd
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      have : F m = F (Finsupp.degree d) + ∑ k ∈ Finset.range r,
          ((-Nl) ^ (Finsupp.degree d + 1 + k)) g := by
        simp only [F]
        rw [show m + 1 = Finsupp.degree d + 1 + r by omega, Finset.sum_range_add]
      have h0 : coeff d (∑ k ∈ Finset.range r, ((-Nl) ^ (Finsupp.degree d + 1 + k)) g) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun k _ =>
          ordIdeal_anti (a := Finsupp.degree d + 1) (by omega) (hpow _) d (Nat.lt_succ_self _)
      rw [this, map_add, h0, add_zero]
    have hSF : ∀ m, S (F m) = g - ((-Nl) ^ (m + 1)) g := by
      intro m
      have h1 : S.toLinearMap = 1 - (-Nl) := by simp [Nl]
      have h2 := LinearMap.congr_fun (mul_neg_geom_sum (-Nl) (m + 1)) g
      rw [← h1, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.sum_apply] at h2
      exact h2
    refine ⟨f, ?_⟩
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_mem_ordIdeal fun n => ?_
    cases n with
    | zero => rw [ordIdeal_zero]; trivial
    | succ m =>
      have e : S f - g = S (f - F m) - ((-Nl) ^ (m + 1)) g := by
        rw [map_sub, hSF]; abel
      rw [e]
      exact Submodule.sub_mem _ (hSord _ _ (hfF m)) (hpow _)

end Neumann

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
