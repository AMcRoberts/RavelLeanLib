/- Ravel Project, various models
**Group-law axioms of the integral formal group law** (associativity, commutativity).

* `FGLData`: coordinates `τ`, comultiplication `Φ = F ∘ τ`, coordinate germs `x` with
  `τ (x i) = x i(0) + m X i`, and `Spec Φ = μ ∘ (block points)`.
* `FGLData.point`, `FGLData.point_mul`: power-series points `a ↦ Spec(subst a ∘ τ)`, and
  `point a * point b = point (F(a, b))` in the monoid `Hom(Spec T, G)`.
* `FGLData.point_inj`: points determine their coordinates.
* `FGLData.assoc`: `F(F(U, V), W) = F(U, F(V, W))`; `FGLData.comm`: `F(U, V) = F(V, U)`.
* `exists_integral_formalGroupLaw_axioms`, `arith_integral_formalGroupLaw_axioms`: the integral
  formal group law `F ∈ 𝒪_L⟦U, V⟧ⁿ` of a commutative group variety (and of `D_0`) is
  associative and commutative with `F(U, 0) = U`, `F(0, V) = V`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralComultiplication
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section GroupAxioms
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable (L : IntermediateField ℚ Closure)

/-- **Formal group law presentation** of `G` in chart coordinates `τ`. -/
structure FGLData (G : FieldVariety L) [GrpObj G] (U : G.left.Opens) (hU : IsAffineOpen U)
    (he : identityPoint L G ∈ U) (σ : Type) where
  τ : identityStalk L G →+* MvPowerSeries σ L
  base : ∀ c : L, τ (stalkBaseMap L G c) = C c
  Φ : identityStalk L G →+* MvPowerSeries (σ ⊕ σ) L
  F : σ → MvPowerSeries (σ ⊕ σ) L
  F0 : ∀ i, constantCoeff (F i) = 0
  hΦ : ∀ s, Φ s = MvPowerSeries.subst F (τ s)
  x : σ → identityStalk L G
  m : L
  hm : m ≠ 0
  hx : ∀ i, τ (x i) = C (stalkEval L G (x i)) + C m * X i
  h₀ : (Φ.comp (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
    algebraMap L (MvPowerSeries (σ ⊕ σ) L)
  h₁ : (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp
    (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
    algebraMap L (MvPowerSeries (σ ⊕ σ) L)
  h₂ : (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp
    (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
    algebraMap L (MvPowerSeries (σ ⊕ σ) L)
  spec : specPoint L hU (Φ.comp (G.left.presheaf.germ U _ he).hom) h₀ =
    lift (specPoint L hU (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp
        τ).comp (G.left.presheaf.germ U _ he).hom) h₁)
      (specPoint L hU (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp
        τ).comp (G.left.presheaf.germ U _ he).hom) h₂) ≫ μ[G]

namespace FGLData
variable {L} {G : FieldVariety L} [GrpObj G] {U : G.left.Opens} {hU : IsAffineOpen U}
  {he : identityPoint L G ∈ U} {σ : Type} [Finite σ] (D : FGLData L G U hU he σ)

theorem point_base {ρ : Type} (a : σ → MvPowerSeries ρ L) (ha : ∀ i, constantCoeff (a i) = 0) :
    (((MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)).toRingHom.comp
      D.τ).comp (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
      algebraMap L (MvPowerSeries ρ L) := RingHom.ext fun c => by
  change MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) (D.τ ((G.left.presheaf.germ U _ he).hom
    (chartBaseMap L U c))) = _
  rw [germ_chartBaseMap, D.base, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C,
    ← MvPowerSeries.c_eq_algebraMap]

/-- The `L⟦ρ⟧`-point of `G` with coordinates `a`. -/
def point {ρ : Type} (a : σ → MvPowerSeries ρ L) (ha : ∀ i, constantCoeff (a i) = 0) :
    specObj L (MvPowerSeries ρ L) ⟶ G :=
  specPoint L hU (((MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)).toRingHom.comp D.τ).comp
      (G.left.presheaf.germ U _ he).hom) (D.point_base a ha)

theorem F_subst_cc {ρ : Type} (e : σ ⊕ σ → MvPowerSeries ρ L)
    (he0 : ∀ k, constantCoeff (e k) = 0) (j : σ) :
    constantCoeff (MvPowerSeries.subst e (D.F j)) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero he0)
    he0 (D.F0 j)

omit [Finite σ] in
theorem elim_cc {ρ : Type} {a b : σ → MvPowerSeries ρ L} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) : ∀ k, constantCoeff (Sum.elim a b k) = 0
  | Sum.inl i => ha i
  | Sum.inr i => hb i

/-- **Product of points is the formal group law**: `point a * point b = point (F(a, b))`. -/
theorem point_mul {ρ : Type} (a b : σ → MvPowerSeries ρ L) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    lift (D.point a ha) (D.point b hb) ≫ μ[G] =
      D.point (fun j => MvPowerSeries.subst (Sum.elim a b) (D.F j))
        (D.F_subst_cc _ (elim_cc ha hb)) := by
  have hE := MvPowerSeries.hasSubst_of_constantCoeff_zero (elim_cc ha hb)
  let g := (MvPowerSeries.substAlgHom (R := L) hE).toRingHom
  have hg : g.comp (algebraMap L (MvPowerSeries (σ ⊕ σ) L)) = algebraMap L (MvPowerSeries ρ L) :=
    (MvPowerSeries.substAlgHom (R := L) hE).comp_algebraMap
  have hren : ∀ (f : σ → σ ⊕ σ) [Filter.TendstoCofinite f] (φ : MvPowerSeries σ L),
      MvPowerSeries.subst (Sum.elim a b) (rename f φ) =
        MvPowerSeries.subst (fun s => Sum.elim a b (f s)) φ := by
    intro f _ φ
    rw [rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (HasSubst.X_comp f) hE]
    congr 1
    funext s
    rw [Function.comp_apply, MvPowerSeries.subst_X hE]
  have h1 : specMapOver L g hg ≫ specPoint L hU (((rename (Function.Embedding.inl :
      σ ↪ σ ⊕ σ)).toRingHom.comp D.τ).comp (G.left.presheaf.germ U _ he).hom) D.h₁ =
      D.point a ha := by
    rw [specMapOver_specPoint]
    apply specPoint_congr
    refine RingHom.ext fun r => ?_
    change MvPowerSeries.substAlgHom hE (rename _ (D.τ _)) =
      MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) (D.τ _)
    rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coe_substAlgHom, hren]
    rfl
  have h2 : specMapOver L g hg ≫ specPoint L hU (((rename (Function.Embedding.inr :
      σ ↪ σ ⊕ σ)).toRingHom.comp D.τ).comp (G.left.presheaf.germ U _ he).hom) D.h₂ =
      D.point b hb := by
    rw [specMapOver_specPoint]
    apply specPoint_congr
    refine RingHom.ext fun r => ?_
    change MvPowerSeries.substAlgHom hE (rename _ (D.τ _)) =
      MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hb) (D.τ _)
    rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coe_substAlgHom, hren]
    rfl
  rw [← h1, ← h2, ← comp_lift, Category.assoc, ← D.spec, specMapOver_specPoint]
  apply specPoint_congr
  refine RingHom.ext fun r => ?_
  have hF := MvPowerSeries.hasSubst_of_constantCoeff_zero D.F0
  change MvPowerSeries.substAlgHom hE (D.Φ _) = MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (D.F_subst_cc _ (elim_cc ha hb))) (D.τ _)
  rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coe_substAlgHom, D.hΦ,
    MvPowerSeries.subst_comp_subst_apply hF hE]

/-- **Points determine their coordinates.** -/
theorem point_inj {ρ : Type} (a b : σ → MvPowerSeries ρ L) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (h : D.point a ha = D.point b hb) : a = b := by
  have hring := specPoint_injective L hU _ _ h
  let germU : Γ(G.left, U) →+* identityStalk L G := (G.left.presheaf.germ U _ he).hom
  let _ : Algebra Γ(G.left, U) (identityStalk L G) := germU.toAlgebra
  have hLoc : IsLocalization.AtPrime (identityStalk L G)
      (hU.primeIdealOf ⟨identityPoint L G, he⟩).asIdeal :=
    hU.isLocalization_stalk ⟨identityPoint L G, he⟩
  have hstalk : (MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)).toRingHom.comp D.τ =
      (MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hb)).toRingHom.comp D.τ :=
    IsLocalization.ringHom_ext (hU.primeIdealOf ⟨identityPoint L G, he⟩).asIdeal.primeCompl hring
  funext i
  have hi := RingHom.congr_fun hstalk (D.x i)
  change MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) (D.τ (D.x i)) =
    MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hb) (D.τ (D.x i)) at hi
  rw [D.hx, map_add, map_add, map_mul, map_mul] at hi
  simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C] at hi
  rw [    MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero ha),
    MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hb), add_right_inj] at hi
  have hmC : C (D.m)⁻¹ * C D.m = (1 : MvPowerSeries ρ L) := by
    rw [← map_mul, inv_mul_cancel₀ D.hm, map_one]
  calc a i = C (D.m)⁻¹ * (C D.m * a i) := by rw [← mul_assoc, hmC, one_mul]
    _ = C (D.m)⁻¹ * (C D.m * b i) := by rw [hi]
    _ = b i := by rw [← mul_assoc, hmC, one_mul]

/-- The three blocks of variables `U, V, W` in `L⟦σ ⊕ (σ ⊕ σ)⟧`. -/
abbrev blockU (K : Type*) [CommRing K] (σ : Type*) : σ → MvPowerSeries (σ ⊕ (σ ⊕ σ)) K :=
  fun j => X (Sum.inl j)
abbrev blockV (K : Type*) [CommRing K] (σ : Type*) : σ → MvPowerSeries (σ ⊕ (σ ⊕ σ)) K :=
  fun j => X (Sum.inr (Sum.inl j))
abbrev blockW (K : Type*) [CommRing K] (σ : Type*) : σ → MvPowerSeries (σ ⊕ (σ ⊕ σ)) K :=
  fun j => X (Sum.inr (Sum.inr j))

/-- **Associativity**: `F(F(U, V), W) = F(U, F(V, W))`. -/
theorem assoc (i : σ) :
    MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst (Sum.elim (blockU L σ) (blockV L σ)) (D.F j))
      (blockW L σ)) (D.F i) =
    MvPowerSeries.subst (Sum.elim (blockU L σ)
      (fun j => MvPowerSeries.subst (Sum.elim (blockV L σ) (blockW L σ)) (D.F j))) (D.F i) := by
  have hX : ∀ (k : σ ⊕ (σ ⊕ σ)), constantCoeff (X k : MvPowerSeries (σ ⊕ (σ ⊕ σ)) L) = 0 :=
    fun k => constantCoeff_X k
  have hass := MonObj.lift_lift_assoc (D.point (blockU L σ) fun j => hX _)
    (D.point (blockV L σ) fun j => hX _) (D.point (blockW L σ) fun j => hX _)
  rw [D.point_mul, D.point_mul, D.point_mul, D.point_mul] at hass
  exact congrFun (D.point_inj _ _ _ _ hass) i

/-- **Commutativity** for a commutative group variety: `F(U, V) = F(V, U)`. -/
theorem comm [IsCommMonObj G] (i : σ) :
    D.F i = MvPowerSeries.subst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) L))
      (fun j => X (Sum.inl j))) (D.F i) := by
  have hX : ∀ (k : σ ⊕ σ), constantCoeff (X k : MvPowerSeries (σ ⊕ σ) L) = 0 :=
    fun k => constantCoeff_X k
  have hc := mul_comm (D.point (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) L))
    fun j => hX _) (D.point (fun j => X (Sum.inr j)) fun j => hX _)
  rw [Hom.mul_def, Hom.mul_def, D.point_mul, D.point_mul] at hc
  have h := congrFun (D.point_inj _ _ _ _ hc) i
  have hid : (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) L))
      (fun j => X (Sum.inr j))) = X := by
    funext k; rcases k with k | k <;> rfl
  simp only [hid, MvPowerSeries.subst_self, id] at h
  exact h

end FGLData

end GroupAxioms

section IntegralAxioms
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable (L : IntermediateField ℚ Closure)

theorem rescale_C_const {K σ : Type*} [CommRing K] (a c : K) :
    rescale (fun _ : σ => a) (C c : MvPowerSeries σ K) = C c := by
  classical
  ext x
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero]

set_option maxHeartbeats 800000 in
/-- **The integral formal group law is a commutative formal group law**: `F ∈ 𝒪_L⟦U, V⟧ⁿ`,
`F(U, 0) = U`, `F(0, V) = V`, `F(F(U, V), W) = F(U, F(V, W))`, `F(U, V) = F(V, U)`, realised by a
presentation `D` with coordinates `τ_M = τ(M ·)`. -/
theorem exists_integral_formalGroupLaw_axioms (G : FieldVariety L) [GrpObj G] [IsCommMonObj G]
    (U : G.left.Opens) (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) {n : ℕ}
    (T : StalkTaylor L G n) :
    ∃ (M : ℕ) (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) L), M ≠ 0 ∧
      (∀ i, F i ∈ intSeries (integralClosure ℤ L).toSubring) ∧
      (∀ i, constantCoeff (F i) = 0) ∧
      (∀ i, killCompl (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ i, killCompl (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ i, MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst
          (Sum.elim (FGLData.blockU L (Fin n)) (FGLData.blockV L (Fin n))) (F j))
          (FGLData.blockW L (Fin n))) (F i) =
        MvPowerSeries.subst (Sum.elim (FGLData.blockU L (Fin n)) (fun j => MvPowerSeries.subst
          (Sum.elim (FGLData.blockV L (Fin n)) (FGLData.blockW L (Fin n))) (F j))) (F i)) ∧
      (∀ i, F i = MvPowerSeries.subst (Sum.elim
        (fun j => (X (Sum.inr j) : MvPowerSeries (Fin n ⊕ Fin n) L)) (fun j => X (Sum.inl j)))
        (F i)) ∧
      ∃ D : FGLData L G U hU he (Fin n), D.F = F ∧
        D.τ = (rescale (fun _ => (M : L))).comp T.τ := by
  obtain ⟨M, F, Φ, hM, hint, hcc, hl, hr, hrel, h₀, h₁, h₂, hspec⟩ :=
    exists_integral_formalGroupLaw L G U hU he T
  let germU : Γ(G.left, U) →+* identityStalk L G := (G.left.presheaf.germ U _ he).hom
  let r := rescale (R := L) (fun _ : Fin n ⊕ Fin n => (M : L))
  have hr' : r.comp (algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L)) =
      algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L) := RingHom.ext fun c => by
    change rescale _ (algebraMap L _ c) = algebraMap L _ c
    rw [← MvPowerSeries.c_eq_algebraMap, rescale_C_const]
  let τ' := (rescale (R := L) (fun _ : Fin n => (M : L))).comp T.τ
  let Φ' := r.comp Φ
  have h₀' : (Φ'.comp germU).comp (chartBaseMap L U) =
      algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L) := by
    change r.comp ((Φ.comp germU).comp (chartBaseMap L U)) = _
    rw [h₀, hr']
  have hren : ∀ (e : Fin n ↪ Fin n ⊕ Fin n),
      r.comp (((rename e).toRingHom.comp T.τ).comp germU) =
        ((rename e).toRingHom.comp τ').comp germU := fun e => RingHom.ext fun s => by
    change rescale _ (rename e (T.τ (germU s))) = rename e (rescale _ (T.τ (germU s)))
    exact rescale_rename e _ _
  have h₁' : (((rename (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp τ').comp
      germU).comp (chartBaseMap L U) = algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L) := by
    rw [← hren, RingHom.comp_assoc, h₁, hr']
  have h₂' : (((rename (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp τ').comp
      germU).comp (chartBaseMap L U) = algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L) := by
    rw [← hren, RingHom.comp_assoc, h₂, hr']
  have hspec' : specPoint L hU (Φ'.comp germU) h₀' =
      lift (specPoint L hU (((rename (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp
          τ').comp germU) h₁')
        (specPoint L hU (((rename (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp
          τ').comp germU) h₂') ≫ μ[G] := by
    have e0 : specPoint L hU (Φ'.comp germU) h₀' = specMapOver L r hr' ≫ specPoint L hU
        (Φ.comp germU) h₀ := by
      rw [specMapOver_specPoint]; rfl
    rw [e0, hspec, ← Category.assoc, comp_lift, specMapOver_specPoint, specMapOver_specPoint,
      specPoint_congr L hU _ h₁' (hren _), specPoint_congr L hU _ h₂' (hren _)]
  let D : FGLData L G U hU he (Fin n) :=
    { τ := τ'
      base := fun c => by
        change rescale _ (T.τ (stalkBaseMap L G c)) = C c
        rw [T.base, rescale_C_const]
      Φ := Φ'
      F := F
      F0 := hcc
      hΦ := hrel
      x := T.x
      m := M
      hm := Nat.cast_ne_zero.mpr hM
      hx := fun i => by
        change rescale _ (T.τ (T.x i)) = _
        rw [T.x_eq, map_add, rescale_C_const, rescale_X_const]
      h₀ := h₀'
      h₁ := h₁'
      h₂ := h₂'
      spec := hspec' }
  exact ⟨M, F, hM, hint, hcc, hl, hr, fun i => D.assoc i, fun i => D.comm i, D, rfl, rfl⟩

end IntegralAxioms

section IntegralAxiomsD0
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **The integral commutative formal group law of `D_0`** in the exported Stage B coordinates. -/
theorem arith_integral_formalGroupLaw_axioms :
    let n := stalkTaylorDim L (arithObject A d L 0) (arithmetic_smooth A d L 0)
      (originOpen A d L 0) (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
    ∃ (M : ℕ) (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) L), M ≠ 0 ∧
      (∀ i, F i ∈ intSeries (integralClosure ℤ L).toSubring) ∧
      (∀ i, constantCoeff (F i) = 0) ∧
      (∀ i, killCompl (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ i, killCompl (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ i, MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst
          (Sum.elim (FGLData.blockU L (Fin n)) (FGLData.blockV L (Fin n))) (F j))
          (FGLData.blockW L (Fin n))) (F i) =
        MvPowerSeries.subst (Sum.elim (FGLData.blockU L (Fin n)) (fun j => MvPowerSeries.subst
          (Sum.elim (FGLData.blockV L (Fin n)) (FGLData.blockW L (Fin n))) (F j))) (F i)) ∧
      (∀ i, F i = MvPowerSeries.subst (Sum.elim
        (fun j => (X (Sum.inr j) : MvPowerSeries (Fin n ⊕ Fin n) L)) (fun j => X (Sum.inl j)))
        (F i)) ∧
      ∃ D : FGLData L (arithObject A d L 0) (originOpen A d L 0) (originOpen_affine A d L 0)
          (identity_mem_originOpen A d L 0) (Fin n), D.F = F ∧
        D.τ = (rescale (fun _ => (M : L))).comp (arithStalkTaylor A d L).τ :=
  exists_integral_formalGroupLaw_axioms L (arithObject A d L 0) (originOpen A d L 0)
    (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0) (arithStalkTaylor A d L)

end IntegralAxiomsD0

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
