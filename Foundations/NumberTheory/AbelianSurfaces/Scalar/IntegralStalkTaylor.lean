/- Ravel Project, various models
**Exported stalk Taylor map** on a smooth group variety (Stage B's `τ` as a definition).

* `standardEtale_hom_unique'`: uniqueness of standard étale maps into `K⟦σ⟧` for any `σ`.
* `StalkTaylor L G n`: a ring hom `τ : 𝒪_{G,0} →+* L⟦X₁,…,Xₙ⟧` with `τ ∘ base = C`,
  `constantCoeff ∘ τ = stalkEval`, geometric denominators over `𝒪_L`, coordinates `x i` with
  `τ (x i) = x i(0) + X i`, and the extension principle `StalkTaylor.ext`: two `L`-algebra maps
  `𝒪_{G,0} → L⟦σ⟧` centred at `0` agreeing on the `x i` are equal.
* `exists_stalkTaylor`, `stalkTaylorDim`, `stalkTaylor`: existence and the chosen exported map.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalSpan
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPowerSeries
open scoped CategoryTheory.MonObj
noncomputable section

section HomUnique
variable {K : Type*} [Field K] {n : ℕ} {σ : Type*}
variable {B : Type*} [CommRing B] [Algebra K B]
  [Algebra (MvPolynomial (Fin n) K) B] [IsScalarTower K (MvPolynomial (Fin n) K) B]

/-- **Uniqueness of standard étale maps into `K⟦σ⟧`** for an arbitrary variable type `σ`. -/
theorem standardEtale_hom_unique' (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B)
    (ev : B →ₐ[K] K) (φ₁ φ₂ : B →ₐ[K] MvPowerSeries σ K)
    (hvar : ∀ i : Fin n, φ₁ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i)) =
      φ₂ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i)))
    (hcc₁ : constantCoeff (φ₁ P.x) = ev P.x)
    (hcc₂ : constantCoeff (φ₂ P.x) = ev P.x)
    (hvar_cc : ∀ i : Fin n,
      constantCoeff (φ₁ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i))) =
        ev (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i))) :
    φ₁ = φ₂ := by
  have hR : φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) =
      φ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) := by
    have : φ₁.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) =
        φ₂.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) := by
      apply MvPolynomial.algHom_ext; intro i; exact hvar i
    exact congrArg AlgHom.toRingHom this
  let _ : Algebra (MvPolynomial (Fin n) K) (MvPowerSeries σ K) :=
    (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)).toAlgebra
  let ψ₁ : B →ₐ[MvPolynomial (Fin n) K] MvPowerSeries σ K :=
    { toRingHom := φ₁.toRingHom, commutes' := fun _ => rfl }
  let ψ₂ : B →ₐ[MvPolynomial (Fin n) K] MvPowerSeries σ K :=
    { toRingHom := φ₂.toRingHom, commutes' := fun p => (RingHom.congr_fun hR p).symm }
  set F : Polynomial (MvPowerSeries σ K) :=
    P.f.map (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
  have h1 : F.eval (φ₁ P.x) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (φ₁.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have h2 : F.eval (φ₂ P.x) = 0 := by
    have hF2 : F = P.f.map (φ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) := by
      simp only [F, hR]
    rw [hF2, Polynomial.eval_map]
    change Polynomial.eval₂ (φ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (φ₂.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have hRcc : constantCoeff.comp (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) =
      ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) := by
    let ccAlg : MvPowerSeries σ K →ₐ[K] K :=
      { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
    have : ccAlg.comp (φ₁.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B)) =
        ev.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) := by
      apply MvPolynomial.algHom_ext; intro i; exact hvar_cc i
    exact congrArg AlgHom.toRingHom this
  have hd : constantCoeff (F.derivative.eval (φ₁ P.x)) ≠ 0 := by
    rw [Polynomial.derivative_map, constantCoeff_eval, hcc₁, Polynomial.map_map, hRcc,
      Polynomial.eval_map]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (ev.toRingHom P.x) P.f.derivative ≠ 0
    rw [← Polynomial.hom_eval₂]
    have hu := P.hasMap.isUnit_derivative_f.map ev
    rw [Polynomial.aeval_def] at hu
    exact hu.ne_zero
  have hx : ψ₁ P.x = ψ₂ P.x := root_mvPowerSeries_unique h1 h2 (hcc₁.trans hcc₂.symm) hd
  have hψ : ψ₁ = ψ₂ := P.hom_ext hx
  exact AlgHom.ext fun b => AlgHom.congr_fun hψ b

end HomUnique

section StalkTaylorExport
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : IntermediateField ℚ Closure)

/-- **Stalk Taylor data** of dimension `n` on the identity stalk of `G`. -/
structure StalkTaylor (G : FieldVariety L) [GrpObj G] (n : ℕ) where
  τ : identityStalk L G →+* MvPowerSeries (Fin n) L
  x : Fin n → identityStalk L G
  base : ∀ c : L, τ (stalkBaseMap L G c) = C c
  cc : ∀ s, constantCoeff (τ s) = stalkEval L G s
  geom : ∀ s, τ s ∈ geomSeries (integralClosure ℤ L).toSubring
  x_eq : ∀ i, τ (x i) = C (stalkEval L G (x i)) + MvPowerSeries.X i
  ext : ∀ {σ : Type} (φ₁ φ₂ : identityStalk L G →+* MvPowerSeries σ L),
    (∀ c : L, φ₁ (stalkBaseMap L G c) = C c) → (∀ c : L, φ₂ (stalkBaseMap L G c) = C c) →
    (∀ s, constantCoeff (φ₁ s) = stalkEval L G s) → (∀ s, constantCoeff (φ₂ s) = stalkEval L G s) →
    (∀ i, φ₁ (x i) = φ₂ (x i)) → φ₁ = φ₂

set_option maxHeartbeats 400000 in
/-- **Existence of stalk Taylor data** on any smooth group variety with an affine open at `0`. -/
theorem exists_stalkTaylor (G : FieldVariety L) [GrpObj G]
    (hGsm : Smooth G.hom) (U : G.left.Opens) (hU : IsAffineOpen U)
    (he : identityPoint L G ∈ U) : ∃ n, Nonempty (StalkTaylor L G n) := by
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
  let xVar : Fin n → identityStalk L G := fun i =>
    toStalk (algebraMap (MvPolynomial (Fin n) L) (Localization.Away f) (MvPolynomial.X i))
  have hτ_xVar : ∀ i : Fin n, τ (xVar i) = C (stalkEval L G (xVar i)) + MvPowerSeries.X i :=
    fun i => by
      change τ (toStalk _) = _
      rw [hτ_toStalk, standardEtaleTaylor_algebraMap, standardEtaleBaseMap_X, hev_toStalk]
  refine ⟨n, ⟨⟨τ, xVar, hτ_base, hτ_cc, hτ_geom, hτ_xVar, ?_⟩⟩⟩
  intro σ φ₁ φ₂ hb₁ hb₂ hc₁ hc₂ hx
  let ψ₁ : Localization.Away f →ₐ[L] MvPowerSeries σ L :=
    { toRingHom := φ₁.comp toStalk
      commutes' := fun c => by
        change φ₁ (toStalk (algebraMap Γ(G.left, U) _ (chartBaseMap L U c))) = C c
        rw [htoStalk_map, germ_chartBaseMap, hb₁] }
  let ψ₂ : Localization.Away f →ₐ[L] MvPowerSeries σ L :=
    { toRingHom := φ₂.comp toStalk
      commutes' := fun c => by
        change φ₂ (toStalk (algebraMap Γ(G.left, U) _ (chartBaseMap L U c))) = C c
        rw [htoStalk_map, germ_chartBaseMap, hb₂] }
  have hψ : ψ₁ = ψ₂ := by
    refine standardEtale_hom_unique' P evB ψ₁ ψ₂ (fun i => hx i) ?_ ?_ (fun i => ?_)
    · change constantCoeff (φ₁ (toStalk P.x)) = evB P.x
      rw [hc₁, hev_toStalk]
    · change constantCoeff (φ₂ (toStalk P.x)) = evB P.x
      rw [hc₂, hev_toStalk]
    · change constantCoeff (φ₁ (toStalk _)) = evB _
      rw [hc₁, hev_toStalk]
  apply IsLocalization.ringHom_ext p₀.primeCompl
  refine RingHom.ext fun r => ?_
  have h := AlgHom.congr_fun hψ (algebraMap Γ(G.left, U) (Localization.Away f) r)
  change φ₁ (toStalk (algebraMap _ _ r)) = φ₂ (toStalk (algebraMap _ _ r)) at h
  rw [htoStalk_map] at h
  exact h

/-- The dimension of the exported stalk Taylor map. -/
def stalkTaylorDim (G : FieldVariety L) [GrpObj G]
    (hGsm : Smooth G.hom) (U : G.left.Opens) (hU : IsAffineOpen U)
    (he : identityPoint L G ∈ U) : ℕ :=
  (exists_stalkTaylor L G hGsm U hU he).choose

/-- **Stage B's `τ`, exported**: the chosen stalk Taylor data. -/
def stalkTaylor (G : FieldVariety L) [GrpObj G]
    (hGsm : Smooth G.hom) (U : G.left.Opens) (hU : IsAffineOpen U)
    (he : identityPoint L G ∈ U) : StalkTaylor L G (stalkTaylorDim L G hGsm U hU he) :=
  (exists_stalkTaylor L G hGsm U hU he).choose_spec.some

end StalkTaylorExport

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
