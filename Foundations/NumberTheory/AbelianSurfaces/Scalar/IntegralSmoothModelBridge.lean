/- Ravel Project, various models
**Smooth `𝒪_v`-models into the orbit-kernel formal tower** (Piece 1.2a).

1. `smoothG8`, `formalQuadHom`, `formalQuadHom_injective`: at each finite place `v` of a number
   field `F`, a commutative group scheme `𝒢_v → Spec 𝒪_v` with an unrescaled
   `SmoothChartData` of dimension `2` and an injective identification
   `emb_v : 𝒢_v(𝒪_v) ↪ A(Q̄)` give the 8-dimensional formal group law `G_v⁴ : IntFGL 𝒪_v (Fin 8)`
   and the injective group homomorphism `G_v⁴(𝔪_v) ↪ Quad A = A⁴` (`prod4FormalPointHom`
   followed by `emb_v` on each factor).
2. `orbitKernel_formal_tower_height_stabilizes_unified`, `smoothModel_orbitKernel_height_stabilizes`:
   the pulled-back orbit kernels `H_v n = (orbitKernel n).comap formalQuadHom_v` satisfy the
   global Raynaud–Faltings stabilization and Arakelov height law with the unified carrier rank
   `r = carrierRank A d`.
3. `smoothModel_orbitKernel_height_bounded_of_weil_reciprocity`: with
   `detCharKernel_inv_norm_sq_of_weil_purity` and `raynaud_weil_balance_eq_int`, Weil purity of
   `matrixAction` and reciprocity for `detCharKernel` at a rational prime `ℓ` give
   `2 d_∞ = (16 - r) [F : ℚ]`, constancy of `towerHeight` beyond `n₀` and its uniform bound.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralSmoothFGL
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralOrbitFormalTower
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralRaynaudFrobeniusBridge
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section
open IsDedekindDomain HeightOneSpectrum NumberField

section UnifiedOrbitFormalTower
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- **`orbitKernel_formal_tower_height_stabilizes` with the unified rank `r = carrierRank A d`.** -/
theorem orbitKernel_formal_tower_height_stabilizes_unified (F : Type*) [Field F] [NumberField F]
    (G : ∀ v : HeightOneSpectrum (𝓞 F), IntFGL (v.adicCompletionIntegers F) (Fin 8))
    (emb : ∀ v : HeightOneSpectrum (𝓞 F), (G v).Pt (adicMaxTopNil (K := F) v) →+ Quad A)
    (hemb : ∀ v, Function.Injective (emb v)) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (e_step e_dual : ℕ → ℕ) (n₀ d_inf dDual_inf : ℕ),
      (∀ v, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ↔ v ∈ S) ∧
      (∀ n, e_step n + e_dual n = 8 * Module.finrank ℚ F) ∧
      (∀ n ≥ n₀, e_step n = d_inf ∧ e_dual n = dDual_inf) ∧
      d_inf + dDual_inf = 8 * Module.finrank ℚ F ∧
      stepHeightDefect F p (16 - carrierRank A d) d_inf +
        stepHeightDefect F p (carrierRank A d) dDual_inf = 0 ∧
      (∀ j : ℕ,
        towerHeight F p (fun _ => 16 - carrierRank A d) e_step (n₀ + j) =
          towerHeight F p (fun _ => 16 - carrierRank A d) e_step n₀ +
            (j : ℝ) * stepHeightDefect F p (16 - carrierRank A d) d_inf) ∧
      (2 * d_inf = (16 - carrierRank A d) * Module.finrank ℚ F →
        (∀ n ≥ n₀,
          towerHeight F p (fun _ => 16 - carrierRank A d) e_step n =
            towerHeight F p (fun _ => 16 - carrierRank A d) e_step n₀) ∧
        ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p (fun _ => 16 - carrierRank A d) e_step n| ≤ B) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, -, -, -, hsatK⟩ := orbitKernel_eventually_saturated A d
  let H : ∀ v : HeightOneSpectrum (𝓞 F),
      ℕ → AddSubgroup ((G v).Pt (adicMaxTopNil (K := F) v)) :=
    fun v n => (orbitKernel A d.basis (principalFrame A d.basis) n).comap (emb v)
  have hle : ∀ v n, H v n ≤ H v (n + 1) := fun v n s hs => orbitKernel_le_succ A d n hs
  have hcard : ∀ v n, ∃ e, Nat.card (H v n) = p ^ e := fun v n => by
    obtain ⟨e, he⟩ := orbitKernel_card_pow A d n
    exact comap_p_subgroup_card_pow hp (hemb v) he
  have hstep_p : ∀ v n, ∀ s ∈ H v (n + 1), p • s ∈ H v n := fun v n s hs => by
    change emb v (p • s) ∈ orbitKernel A d.basis (principalFrame A d.basis) n
    rw [map_nsmul]
    exact orbitKernel_step_p A d n hs
  have hsat : ∀ v, ∃ M', ∀ n ≥ M', ∀ s ∈ H v (n + 2), p • s ∈ H v n → s ∈ H v (n + 1) :=
    fun v => ⟨M, fun n hn s hs hps => by
      change emb v s ∈ orbitKernel A d.basis (principalFrame A d.basis) (n + 1)
      have hps' : p • emb v s ∈ orbitKernel A d.basis (principalFrame A d.basis) n := by
        rw [← map_nsmul]; exact hps
      exact hsatK n hn (emb v s) hs hps'⟩
  obtain ⟨S, e_step, e_dual, n₀, d_inf, dDual_inf, hS, hsum, hconst, hsum0, h8⟩ :=
    global_formal_tower_height_stabilizes (F := F) 8 G H hle hcard hstep_p hsat
  have hr : carrierRank A d ≤ 16 := by have := (carrierRank_spec A d).2.2.1; omega
  obtain ⟨hneg, hlin, hbal⟩ := h8 rfl (carrierRank A d) hr
  exact ⟨S, e_step, e_dual, n₀, d_inf, dDual_inf, hS, hsum, hconst, hsum0, hneg, hlin, hbal⟩

end UnifiedOrbitFormalTower

section SmoothModel
variable {F : Type} [Field F] [NumberField F]
  (𝒢 : ∀ v : HeightOneSpectrum (𝓞 F), Over (ringBase (v.adicCompletionIntegers F)))
  [∀ v, GrpObj (𝒢 v)] [∀ v, IsCommMonObj (𝒢 v)]
  {U : ∀ v, (𝒢 v).left.Opens} {hU : ∀ v, IsAffineOpen (U v)}
  (C : ∀ v, SmoothChartData (v.adicCompletionIntegers F) (𝒢 v) (U v) (hU v) (Fin 2))

/-- The 8-dimensional formal group law `G_v⁴ = (C_v.toIntFGL).prod4` over `𝒪_v` (base-changed
along `algebraMap 𝒪_v 𝒪_v`, the form in which `prod4FormalPointHom` embeds its points). -/
def smoothG8 (v : HeightOneSpectrum (𝓞 F)) : IntFGL (v.adicCompletionIntegers F) (Fin 8) :=
  (C v).toIntFGL.prod4.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletionIntegers F))

variable {𝒢}
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- **The formal-point embedding `G_v⁴(𝔪_v) ↪ Quad A`**: `prod4FormalPointHom` into
`Fin 4 → 𝒢_v(𝒪_v)`, followed by `emb_v` on each factor (factors ordered by `fourIndex`). -/
def formalQuadHom (v : HeightOneSpectrum (𝓞 F))
    (emb : Additive (specObjOver (v.adicCompletionIntegers F) (v.adicCompletionIntegers F) ⟶ 𝒢 v)
      →+ Points A) :
    (smoothG8 𝒢 C v).Pt (adicMaxTopNil (K := F) v) →+ Quad A :=
  (AddMonoidHom.pi fun i : Index => emb.comp (Pi.evalAddMonoidHom _ (fourIndex.symm i))).comp
    ((C v).prod4FormalPointHom (adicMaxTopNil (K := F) v))

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem formalQuadHom_apply (v : HeightOneSpectrum (𝓞 F))
    (emb : Additive (specObjOver (v.adicCompletionIntegers F) (v.adicCompletionIntegers F) ⟶ 𝒢 v)
      →+ Points A) (s : (smoothG8 𝒢 C v).Pt (adicMaxTopNil (K := F) v)) (i : Index) :
    formalQuadHom C A v emb s i =
      emb ((C v).prod4FormalPointHom (adicMaxTopNil (K := F) v) s (fourIndex.symm i)) := rfl

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem formalQuadHom_injective (v : HeightOneSpectrum (𝓞 F))
    (emb : Additive (specObjOver (v.adicCompletionIntegers F) (v.adicCompletionIntegers F) ⟶ 𝒢 v)
      →+ Points A) (hemb : Function.Injective emb) :
    Function.Injective (formalQuadHom C A v emb) := by
  intro s t hst
  apply (C v).prod4FormalPointHom_injective (adicMaxTopNil (K := F) v)
  funext k
  have h := congrFun hst (fourIndex k)
  rw [formalQuadHom_apply, formalQuadHom_apply, Equiv.symm_apply_apply] at h
  exact hemb h

end SmoothModel

section SmoothModelTower
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  {𝒢 : ∀ v : HeightOneSpectrum (𝓞 F), Over (ringBase (v.adicCompletionIntegers F))}
  [∀ v, GrpObj (𝒢 v)] [∀ v, IsCommMonObj (𝒢 v)]
  {U : ∀ v, (𝒢 v).left.Opens} {hU : ∀ v, IsAffineOpen (U v)}
  (C : ∀ v, SmoothChartData (v.adicCompletionIntegers F) (𝒢 v) (U v) (hU v) (Fin 2))
  (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- **The pulled-back formal kernels form a saturated nested chain of finite `p`-subgroups**:
`H_v n = (orbitKernel n).comap (formalQuadHom C A v (emb v))` satisfies all hypotheses of
`global_formal_tower_height_stabilizes`. -/
theorem smoothModel_formalKernel_props
    (emb : ∀ v : HeightOneSpectrum (𝓞 F),
      Additive (specObjOver (v.adicCompletionIntegers F) (v.adicCompletionIntegers F) ⟶ 𝒢 v)
        →+ Points A)
    (hemb : ∀ v, Function.Injective (emb v)) :
    let Hv := fun (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) =>
      (orbitKernel A d.basis (principalFrame A d.basis) n).comap (formalQuadHom C A v (emb v))
    (∀ v n, Hv v n ≤ Hv v (n + 1)) ∧ (∀ v n, ∃ e, Nat.card (Hv v n) = p ^ e) ∧
      (∀ v n, ∀ s ∈ Hv v (n + 1), p • s ∈ Hv v n) ∧
      (∀ v, ∃ M, ∀ n ≥ M, ∀ s ∈ Hv v (n + 2), p • s ∈ Hv v n → s ∈ Hv v (n + 1)) := by
  intro Hv
  have hp : p.Prime := Fact.out
  obtain ⟨M, -, -, -, hsatK⟩ := orbitKernel_eventually_saturated A d
  refine ⟨fun v n s hs => orbitKernel_le_succ A d n hs, fun v n => ?_, fun v n s hs => ?_,
    fun v => ⟨M, fun n hn s hs hps => ?_⟩⟩
  · obtain ⟨e, he⟩ := orbitKernel_card_pow A d n
    exact comap_p_subgroup_card_pow hp (formalQuadHom_injective C A v (emb v) (hemb v)) he
  · change formalQuadHom C A v (emb v) (p • s) ∈ orbitKernel A d.basis (principalFrame A d.basis) n
    rw [map_nsmul]
    exact orbitKernel_step_p A d n hs
  · change formalQuadHom C A v (emb v) s ∈
      orbitKernel A d.basis (principalFrame A d.basis) (n + 1)
    have hps' : p • formalQuadHom C A v (emb v) s ∈
        orbitKernel A d.basis (principalFrame A d.basis) n := by
      rw [← map_nsmul]; exact hps
    exact hsatK n hn _ hs hps'

include C in
/-- **Smooth models give the global formal tower law on the orbit kernels.** With smooth
`𝒪_v`-models `𝒢_v` (chart dimension `2`) and injective `emb_v : 𝒢_v(𝒪_v) ↪ A(Q̄)` at all `v`, the
formal kernels `H_v n = (orbitKernel n).comap (formalQuadHom C A v (emb v))` satisfy
`e_step n + e_dual n = 8 [F : ℚ]`, eventual constancy at `d_∞, dDual_∞`, defect antisymmetry and
eventual linearity of `towerHeight` with slope `stepHeightDefect F p (16 - r) d_∞`, for
`r = carrierRank A d`, plus constancy and boundedness at the exact balance. -/
theorem smoothModel_orbitKernel_height_stabilizes
    (emb : ∀ v : HeightOneSpectrum (𝓞 F),
      Additive (specObjOver (v.adicCompletionIntegers F) (v.adicCompletionIntegers F) ⟶ 𝒢 v)
        →+ Points A)
    (hemb : ∀ v, Function.Injective (emb v)) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (e_step e_dual : ℕ → ℕ) (n₀ d_inf dDual_inf : ℕ),
      (∀ v, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ↔ v ∈ S) ∧
      (∀ n, e_step n + e_dual n = 8 * Module.finrank ℚ F) ∧
      (∀ n ≥ n₀, e_step n = d_inf ∧ e_dual n = dDual_inf) ∧
      d_inf + dDual_inf = 8 * Module.finrank ℚ F ∧
      stepHeightDefect F p (16 - carrierRank A d) d_inf +
        stepHeightDefect F p (carrierRank A d) dDual_inf = 0 ∧
      (∀ j : ℕ,
        towerHeight F p (fun _ => 16 - carrierRank A d) e_step (n₀ + j) =
          towerHeight F p (fun _ => 16 - carrierRank A d) e_step n₀ +
            (j : ℝ) * stepHeightDefect F p (16 - carrierRank A d) d_inf) ∧
      (2 * d_inf = (16 - carrierRank A d) * Module.finrank ℚ F →
        (∀ n ≥ n₀,
          towerHeight F p (fun _ => 16 - carrierRank A d) e_step n =
            towerHeight F p (fun _ => 16 - carrierRank A d) e_step n₀) ∧
        ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p (fun _ => 16 - carrierRank A d) e_step n| ≤ B) :=
  orbitKernel_formal_tower_height_stabilizes_unified A d F (smoothG8 𝒢 C)
    (fun v => formalQuadHom C A v (emb v)) (fun v => formalQuadHom_injective C A v (emb v) (hemb v))

include C in
/-- **Smooth-model tower height bounded under Weil reciprocity.** In the setting of
`smoothModel_orbitKernel_height_stabilizes`, choose at the primes `w ∣ ℓ` elements
`g w ∈ principalFrame` whose `matrixAction` eigenvalues have `‖z‖ ^ 2 = absNorm w`. If
`detCharKernel (g w)⁻¹` satisfies reciprocity at `ℓ ^ t` for the stabilized exponent `d_∞`, then
`2 d_∞ = (16 - r) [F : ℚ]`, and the cumulative `towerHeight` is constant beyond `n₀` and
uniformly bounded. -/
theorem smoothModel_orbitKernel_height_bounded_of_weil_reciprocity
    (emb : ∀ v : HeightOneSpectrum (𝓞 F),
      Additive (specObjOver (v.adicCompletionIntegers F) (v.adicCompletionIntegers F) ⟶ 𝒢 v)
        →+ Points A)
    (hemb : ∀ v, Function.Injective (emb v)) {l : ℕ} (hl : l.Prime) (φ : ℚ_[p] →+* ℂ) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (e_step e_dual : ℕ → ℕ) (n₀ d_inf dDual_inf : ℕ),
      (∀ v, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ↔ v ∈ S) ∧
      (∀ n ≥ n₀, e_step n = d_inf ∧ e_dual n = dDual_inf) ∧
      d_inf + dDual_inf = 8 * Module.finrank ℚ F ∧
      ∃ (Sl : Finset (HeightOneSpectrum (𝓞 F))) (el : HeightOneSpectrum (𝓞 F) → ℕ),
        (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ Sl) ∧
        ∏ w ∈ Sl, Ideal.absNorm w.asIdeal ^ el w = l ^ Module.finrank ℚ F ∧
        ∀ (m t : ℕ) (g : HeightOneSpectrum (𝓞 F) → principalFrame A d.basis) (ζ : ℤ_[p]),
          1 ≤ t → ‖φ (algebraMap ℤ_[p] ℚ_[p] ζ)‖ = 1 →
          (∀ w ∈ Sl, ∀ z ∈ ((matrixAction d.basis (action A) (g w).val).charpoly.map φ).roots,
            ‖z‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ)) →
          ∏ w ∈ Sl, (detCharKernel A d m (g w)⁻¹ : ℤ_[p]) ^ (t * el w) =
            ζ * (l : ℤ_[p]) ^ (t * d_inf) →
          2 * d_inf = (16 - carrierRank A d) * Module.finrank ℚ F ∧
          (∀ n ≥ n₀,
            towerHeight F p (fun _ => 16 - carrierRank A d) e_step n =
              towerHeight F p (fun _ => 16 - carrierRank A d) e_step n₀) ∧
          ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p (fun _ => 16 - carrierRank A d) e_step n| ≤ B := by
  obtain ⟨S, e_step, e_dual, n₀, d_inf, dDual_inf, hS, -, hconst, hsum0, -, -, hbounded⟩ :=
    smoothModel_orbitKernel_height_stabilizes C A d emb hemb
  obtain ⟨Sl, el, hSl, hprod, hbal⟩ := raynaud_weil_balance_eq_int (F := F) hl φ
  refine ⟨S, e_step, e_dual, n₀, d_inf, dDual_inf, hS, hconst, hsum0, Sl, el, hSl, hprod,
    fun m t g ζ ht hζ hroots hrec => ?_⟩
  have hb := (hbal t (16 - carrierRank A d) d_inf
    (fun w => (detCharKernel A d m (g w)⁻¹ : ℤ_[p])) ζ ht hζ
    (fun w hw => detCharKernel_inv_norm_sq_of_weil_purity A d m (g w) φ _ (hroots w hw)) hrec).2
  exact ⟨hb, (hbounded hb).1, (hbounded hb).2⟩

end SmoothModelTower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
