/- Ravel Project
Canonical continuous adelic multiplier-norm central character `multiplierNorm F : Global F →* ℂ`:
  `multiplierNorm F (a, b) = |μ(a)|_∞ · |μ(b)|_f`.

Discharges the normalizer hypotheses of `Cusp.occurs`, `CuspidalSpectrum`, and
`FiniteSurvivalModularity` unconditionally over every number field `F`:
1. `multiplierNorm_continuous`: continuous on `Global F = Arch F × FinitePart F`
   (the finite factor is locally constant on cosets of `∏_v 𝓞_vˣ`);
2. `multiplierNorm_rat`: trivial on every rational diagonal point `γ ∈ Rational F`
   by the Artin product formula (`InfiniteAdeleRing.coe_norm_eq_abs_norm` ×
   `FinitePlace.prod_eq_inv_abs_norm`);
3. `multiplierNorm_triv_integral` / `multiplierNorm_triv_of_le`: trivial on `(1, k)` for every
   `k ∈ integralLevel F` (hence every subgroup `K ≤ integralLevel F`, including every
   `congruenceLevel F S e`);
4. `multiplierNorm_hecke_central`: equals `q_v⁻²` on the central local Hecke element
   `heckeElement F p bad (v, 0) = diag(ϖ_v, ϖ_v, ϖ_v, ϖ_v)`, matching `integralReading`! -/
import Mathlib.NumberTheory.NumberField.ProductFormula
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CompactOpenLevel

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Places

open NumberField IsDedekindDomain Betti ArithmeticDiagram Filter Topology
open scoped NumberField.AdeleRing WithZero Classical

noncomputable section

variable (F : Type) [Field F] [NumberField F]

/-! ### 1. Archimedean idele norm on `(InfiniteAdeleRing F)ˣ` -/

/-- The normalized archimedean idele norm `a ↦ ∏ v, ‖a v‖ ^ v.mult` as a group homomorphism
`(InfiniteAdeleRing F)ˣ →* ℝ`. -/
def infiniteIdeleNorm : (InfiniteAdeleRing F)ˣ →* ℝ where
  toFun a := ‖a.val‖
  map_one' := by
    rw [Units.val_one, InfiniteAdeleRing.norm_def]
    refine Finset.prod_eq_one fun v _ => ?_
    change ‖(1 : v.Completion)‖ ^ v.mult = 1
    simp
  map_mul' a b := by
    rw [Units.val_mul, InfiniteAdeleRing.norm_def, InfiniteAdeleRing.norm_def,
      InfiniteAdeleRing.norm_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    change ‖a.val v * b.val v‖ ^ v.mult = ‖a.val v‖ ^ v.mult * ‖b.val v‖ ^ v.mult
    rw [norm_mul, mul_pow]

theorem infiniteIdeleNorm_continuous : Continuous (infiniteIdeleNorm F) := by
  have hval : Continuous (fun a : (InfiniteAdeleRing F)ˣ => a.val) := Units.continuous_val
  change Continuous (fun a : (InfiniteAdeleRing F)ˣ =>
    ∏ v : InfinitePlace F, ‖a.val v‖ ^ v.mult)
  refine continuous_finsetProd Finset.univ fun v _ => ?_
  exact (((continuous_apply v).comp hval).norm).pow _

theorem infiniteIdeleNorm_algebraMap (q : Fˣ) :
    infiniteIdeleNorm F (Units.map (algebraMap F (InfiniteAdeleRing F)).toMonoidHom q) =
      |(Algebra.norm ℚ) q.val| := by
  change ‖algebraMap F (InfiniteAdeleRing F) q.val‖ = |(Algebra.norm ℚ) q.val|
  exact InfiniteAdeleRing.coe_norm_eq_abs_norm q.val

/-! ### 2. Finite idele norm on `𝔸ᶠ[F]ˣ` -/

theorem finiteUnit_norm_eq_one_of_int {x : 𝔸ᶠ[F]ˣ} {v : HeightOneSpectrum (𝓞 F)}
    (h1 : x.val v ∈ v.adicCompletionIntegers F)
    (h2 : x⁻¹.val v ∈ v.adicCompletionIntegers F) :
    ‖x.val v‖ = 1 := by
  have hv1 : Valued.v (x.val v) ≤ 1 := h1
  have hv2 : Valued.v (x⁻¹.val v) ≤ 1 := h2
  have hmul : Valued.v (x.val v) * Valued.v (x⁻¹.val v) = 1 := by
    rw [← map_mul]
    have hprod : x.val v * x⁻¹.val v = (1 : v.adicCompletion F) :=
      congrArg (fun a : 𝔸ᶠ[F] => a v) x.val_inv
    rw [hprod, map_one]
  have hge : (1 : WithZero (Multiplicative ℤ)) ≤ Valued.v (x.val v) := by
    calc (1 : WithZero (Multiplicative ℤ))
        = Valued.v (x.val v) * Valued.v (x⁻¹.val v) := hmul.symm
      _ ≤ Valued.v (x.val v) * 1 := mul_le_mul_of_nonneg_left hv2 zero_le
      _ = Valued.v (x.val v) := mul_one _
  have hv : Valued.v (x.val v) = 1 := le_antisymm hv1 hge
  rw [FinitePlace.norm_def, hv, map_one, NNReal.coe_one]

theorem finiteUnit_mulSupport_finite (x : 𝔸ᶠ[F]ˣ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖x.val v‖).Finite := by
  have h1 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, x.val v ∈ v.adicCompletionIntegers F :=
    x.val.2
  have h2 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, x⁻¹.val v ∈ v.adicCompletionIntegers F :=
    x⁻¹.val.2
  have h12 := h1.and h2
  rw [Filter.eventually_cofinite] at h12
  refine h12.subset fun v hv => ?_
  intro ⟨ha, hb⟩
  exact hv (finiteUnit_norm_eq_one_of_int F ha hb)

/-- The finite idele norm `x ↦ ∏ᶠ v, ‖x v‖` as a group homomorphism `𝔸ᶠ[F]ˣ →* ℝ`. -/
def finiteIdeleNorm : 𝔸ᶠ[F]ˣ →* ℝ where
  toFun x := ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖x.val v‖
  map_one' := by
    change ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖(1 : v.adicCompletion F)‖ = 1
    simp
  map_mul' x y := by
    have hfin1 := finiteUnit_mulSupport_finite F x
    have hfin2 := finiteUnit_mulSupport_finite F y
    change ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖x.val v * y.val v‖ = _
    simp_rw [norm_mul]
    exact finprod_mul_distrib hfin1 hfin2

theorem finiteIdeleNorm_eq_one_of_int {x : 𝔸ᶠ[F]ˣ}
    (h1 : x.val ∈ intSubring F) (h2 : x⁻¹.val ∈ intSubring F) :
    finiteIdeleNorm F x = 1 := by
  change ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖x.val v‖ = 1
  exact finprod_eq_one_of_forall_eq_one fun v => finiteUnit_norm_eq_one_of_int F (h1 v) (h2 v)

/-- The open subgroup of integral finite ideles `∏_v 𝓞_vˣ ⊆ 𝔸ᶠ[F]ˣ`. -/
def intUnitSet : Set 𝔸ᶠ[F]ˣ :=
  { w | w.val ∈ intSubring F ∧ w⁻¹.val ∈ intSubring F }

theorem intUnitSet_isOpen : IsOpen (intUnitSet F) :=
  ((intSubring_isOpen F).preimage Units.continuous_val).inter
    ((intSubring_isOpen F).preimage (Units.continuous_val.comp continuous_inv))

theorem one_mem_intUnitSet : (1 : 𝔸ᶠ[F]ˣ) ∈ intUnitSet F :=
  ⟨(intSubring F).one_mem, by simp [(intSubring F).one_mem]⟩

/-- `finiteIdeleNorm` is locally constant on `𝔸ᶠ[F]ˣ` (invariant under `∏_v 𝓞_vˣ`),
hence continuous. -/
theorem finiteIdeleNorm_continuous : Continuous (finiteIdeleNorm F) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen ((fun y : 𝔸ᶠ[F]ˣ => x⁻¹ * y) ⁻¹' intUnitSet F) :=
    (intUnitSet_isOpen F).preimage (continuous_const.mul continuous_id)
  have hmem : x ∈ (fun y : 𝔸ᶠ[F]ˣ => x⁻¹ * y) ⁻¹' intUnitSet F := by
    simpa [Set.mem_preimage] using one_mem_intUnitSet F
  have hev : ∀ᶠ y in 𝓝 x, finiteIdeleNorm F y = finiteIdeleNorm F x := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have hmul : y = x * (x⁻¹ * y) := by simp
    rw [hmul, map_mul, finiteIdeleNorm_eq_one_of_int F hy.1 hy.2, mul_one]
  exact continuousAt_const.congr (hev.mono fun _ h => h.symm)

theorem finiteIdeleNorm_algebraMap (q : Fˣ) :
    finiteIdeleNorm F (Units.map (algebraMap F 𝔸ᶠ[F]).toMonoidHom q) =
      |(Algebra.norm ℚ) q.val|⁻¹ := by
  have hterm : ∀ v : HeightOneSpectrum (𝓞 F),
      ‖(Units.map (algebraMap F 𝔸ᶠ[F]).toMonoidHom q).val v‖ =
        (FinitePlace.equivHeightOneSpectrum.symm v) q.val := by
    intro v
    change ‖algebraMap F (v.adicCompletion F) q.val‖ = ‖FinitePlace.embedding v q.val‖
    rw [FinitePlace.norm_def, val_global, FinitePlace.norm_embedding']
  change ∏ᶠ v : HeightOneSpectrum (𝓞 F),
      ‖(Units.map (algebraMap F 𝔸ᶠ[F]).toMonoidHom q).val v‖ = _
  simp_rw [hterm]
  exact (finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm
    (f := fun w : FinitePlace F => w q.val)).trans (FinitePlace.prod_eq_inv_abs_norm q.ne_zero)

theorem finiteIdeleNorm_localUniformizer (v : Surface.Place F) :
    finiteIdeleNorm F (localUniformizer F v) = (Surface.cardinal F v : ℝ)⁻¹ := by
  let w := placeSpectrum F v
  have hne : ∀ u : HeightOneSpectrum (𝓞 F), u ≠ w → ‖(localUniformizer F v).val u‖ = 1 := by
    intro u hu
    have heq : (localUniformizer F v).val u = 1 := by
      change RestrictedProduct.mulSingle (fun w' : HeightOneSpectrum (𝓞 F) =>
        w'.adicCompletionIntegers F) w _ u = 1
      simp [hu]
    rw [heq, norm_one]
  have hfin : ∏ᶠ u : HeightOneSpectrum (𝓞 F), ‖(localUniformizer F v).val u‖ =
      ‖(localUniformizer F v).val w‖ :=
    finprod_eq_single (fun u => ‖(localUniformizer F v).val u‖) w hne
  change ∏ᶠ u : HeightOneSpectrum (𝓞 F), ‖(localUniformizer F v).val u‖ = _
  rw [hfin]
  have hat : (localUniformizer F v).val w =
      algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F (uniformizer F v)) := by
    change RestrictedProduct.mulSingle (fun w' : HeightOneSpectrum (𝓞 F) =>
      w'.adicCompletionIntegers F) w _ w = _
    simp [w]
  rw [hat, FinitePlace.norm_def, val_global, HeightOneSpectrum.valuation_of_algebraMap,
    uniformizer_valuation F v]
  have hexp : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (WithZero.exp (-1 : ℤ)) = ((Ideal.absNorm w.asIdeal : NNReal) ^ (-1 : ℤ)) := by
    change WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) = _
    rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero w)
      WithZero.coe_ne_zero, WithZero.unzero_coe, toAdd_ofAdd]
  rw [hexp, NNReal.coe_zpow, zpow_neg_one]
  have habs : Ideal.absNorm w.asIdeal = Surface.cardinal F v := by
    rw [Ideal.absNorm_apply, Surface.cardinal]
    rfl
  rw [habs]
  simp

/-! ### 3. Canonical central character `multiplierNorm F : Global F →* ℂ` -/

/-- **Canonical adelic multiplier-norm character** on `Global F = Arch F × FinitePart F`:
  `multiplierNorm F (a, b) = (|μ(a)|_∞ · |μ(b)|_f : ℂ)`. -/
def multiplierNorm : Global F →* ℂ where
  toFun g := ((infiniteIdeleNorm F (multiplier _ g.1) *
    finiteIdeleNorm F (multiplier _ g.2) : ℝ) : ℂ)
  map_one' := by
    simp
  map_mul' g h := by
    change (((infiniteIdeleNorm F (multiplier _ (g.1 * h.1)) *
      finiteIdeleNorm F (multiplier _ (g.2 * h.2)) : ℝ) : ℂ)) = _
    rw [map_mul, map_mul, map_mul, map_mul]
    push_cast
    ring

theorem multiplierNorm_continuous : Continuous (multiplierNorm F) := by
  have hc1 : Continuous (fun g : Global F => infiniteIdeleNorm F (multiplier _ g.1)) :=
    (infiniteIdeleNorm_continuous F).comp ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)
  have hc2 : Continuous (fun g : Global F => finiteIdeleNorm F (multiplier _ g.2)) :=
    (finiteIdeleNorm_continuous F).comp ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)
  exact Complex.continuous_ofReal.comp (hc1.mul hc2)

/-- Triviality of `multiplierNorm F` on every rational diagonal point `γ ∈ Rational F`,
proved directly from the Artin product formula. -/
theorem multiplierNorm_rat (γ : Rational F) :
    multiplierNorm F (Betti.diagonal (archMap F) (finiteMap F) γ) = 1 := by
  let q : Fˣ := multiplier F γ
  have h1 : multiplier _ (archMap F γ) =
      Units.map (algebraMap F (InfiniteAdeleRing F)).toMonoidHom q := rfl
  have h2 : multiplier _ (finiteMap F γ) =
      Units.map (algebraMap F 𝔸ᶠ[F]).toMonoidHom q := rfl
  change ((infiniteIdeleNorm F (multiplier _ (archMap F γ)) *
    finiteIdeleNorm F (multiplier _ (finiteMap F γ)) : ℝ) : ℂ) = 1
  rw [h1, h2, infiniteIdeleNorm_algebraMap, finiteIdeleNorm_algebraMap]
  have hne : ((|(Algebra.norm ℚ) q.val| : ℚ) : ℝ) ≠ 0 := by
    have hq : |(Algebra.norm ℚ) q.val| ≠ 0 := by
      rw [abs_ne_zero]
      exact (Algebra.norm_ne_zero_iff (R := ℚ) (S := F)).mpr q.ne_zero
    exact_mod_cast hq
  rw [Rat.cast_inv, mul_inv_cancel₀ hne, Complex.ofReal_one]

/-- Triviality of `multiplierNorm F` on `(1, k)` for every `k ∈ integralLevel F`. -/
theorem multiplierNorm_triv_integral (k : FinitePart F) (hk : k ∈ integralLevel F) :
    multiplierNorm F ((1 : Arch F), k) = 1 := by
  change ((infiniteIdeleNorm F (multiplier _ (1 : Arch F)) *
    finiteIdeleNorm F (multiplier _ k) : ℝ) : ℂ) = 1
  rw [map_one, map_one, one_mul]
  have hm : (multiplier 𝔸ᶠ[F] k).val ∈ intSubring F := hk.2.2.1
  have hmi : (multiplier 𝔸ᶠ[F] k)⁻¹.val ∈ intSubring F := by
    rw [← map_inv]
    exact hk.2.2.2
  rw [finiteIdeleNorm_eq_one_of_int F hm hmi, Complex.ofReal_one]

/-- Triviality of `multiplierNorm F` on `(1, k)` for any subgroup `K ≤ integralLevel F`
(in particular every `congruenceLevel F S e`). -/
theorem multiplierNorm_triv_of_le {K : Subgroup (FinitePart F)} (hsub : K ≤ integralLevel F)
    (k : K) :
    multiplierNorm F ((1 : Arch F), k.val) = 1 :=
  multiplierNorm_triv_integral F k.val (hsub k.property)

/-- Exact evaluation of `multiplierNorm F` on the central standard local Hecke element
`heckeElement F p bad (v, 0) = diag(ϖ_v, ϖ_v, ϖ_v, ϖ_v)`: equals `q_v⁻²`. -/
theorem multiplierNorm_hecke_central (p : ℕ) (bad : Finset (Surface.Place F))
    (v : Surface.Away F p bad) :
    multiplierNorm F ((1 : Arch F), heckeElement F p bad (v, 0)) =
      ((Surface.placesNorm F p bad v : ℂ) ^ 2)⁻¹ := by
  change ((infiniteIdeleNorm F (multiplier _ (1 : Arch F)) *
    finiteIdeleNorm F (multiplier _ (heckeElement F p bad (v, 0))) : ℝ) : ℂ) = _
  rw [map_one, map_one, one_mul]
  have hm : multiplier _ (heckeElement F p bad (v, 0)) = (localUniformizer F v.val) ^ 2 := rfl
  rw [hm, map_pow, finiteIdeleNorm_localUniformizer]
  change (((Surface.placesNorm F p bad v : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) = _
  push_cast
  rw [inv_pow]

/-- Exact evaluation of `multiplierNorm F` on the spin standard local Hecke element
`heckeElement F p bad (v, 1) = diag(1, 1, ϖ_v, ϖ_v)`: equals `q_v⁻¹`. -/
theorem multiplierNorm_hecke_spin (p : ℕ) (bad : Finset (Surface.Place F))
    (v : Surface.Away F p bad) :
    multiplierNorm F ((1 : Arch F), heckeElement F p bad (v, 1)) =
      (Surface.placesNorm F p bad v : ℂ)⁻¹ := by
  change ((infiniteIdeleNorm F (multiplier _ (1 : Arch F)) *
    finiteIdeleNorm F (multiplier _ (heckeElement F p bad (v, 1))) : ℝ) : ℂ) = _
  rw [map_one, map_one, one_mul]
  have hm : multiplier _ (heckeElement F p bad (v, 1)) = localUniformizer F v.val := rfl
  rw [hm, finiteIdeleNorm_localUniformizer]
  change (((Surface.placesNorm F p bad v : ℝ)⁻¹ : ℝ) : ℂ) = _
  push_cast
  rfl

#print axioms infiniteIdeleNorm_continuous
#print axioms finiteIdeleNorm_continuous
#print axioms multiplierNorm_continuous
#print axioms multiplierNorm_rat
#print axioms multiplierNorm_triv_integral
#print axioms multiplierNorm_hecke_central
#print axioms multiplierNorm_hecke_spin

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
