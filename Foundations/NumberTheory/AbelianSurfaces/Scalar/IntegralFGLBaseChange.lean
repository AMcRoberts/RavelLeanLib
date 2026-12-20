/- Ravel Project, various models
**Base change and descent of integral formal group laws; `D_0` over `𝒪_L`.**

* `map_assocL`, `map_assocR`, `map_swap`: coefficient maps commute with the associativity and
  commutativity substitutions.
* `IntFGL.map φ`: base change of an `IntFGL A σ` along `φ : A →+* B` (e.g. `𝒪_L → 𝒪_v`).
* `IntFGL.ofSubring`: an `IntFGL K σ` with coefficients in a subring `O` descends to `IntFGL O σ`.
* `exists_arith_intFGL`: the (rescaled) formal group law of `D_0` is an `IntFGL` over
  `𝒪_L = integralClosure ℤ L`, with `F(U, V) = M⁻¹ F_τ(M U, M V)` in the Stage B chart `τ`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientStep
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section BaseChange
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {σ : Type*} [Fintype σ]

theorem constantCoeff_map_eq_zero {τ : Type*} {f : MvPowerSeries τ A} (hf : constantCoeff f = 0) :
    constantCoeff (MvPowerSeries.map φ f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
    map_zero]

theorem map_assocL (F : σ → MvPowerSeries (σ ⊕ σ) A) (hF0 : ∀ j, constantCoeff (F j) = 0)
    (i : σ) :
    MvPowerSeries.map φ (MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (F j)) (FGLData.blockW A σ)) (F i)) =
    MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU B σ) (FGLData.blockV B σ)) (MvPowerSeries.map φ (F j)))
      (FGLData.blockW B σ)) (MvPowerSeries.map φ (F i)) := by
  have hX : ∀ k, constantCoeff (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ) k) = 0 :=
    fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hUV := hasSubst_of_constantCoeff_zero hX
  have hL : HasSubst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (F j)) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_subst_eq_zero hUV hX (hF0 k)
      · exact constantCoeff_X _
  rw [map_subst hL]
  congr 1
  funext k
  rcases k with k | k
  · change MvPowerSeries.map φ (MvPowerSeries.subst _ (F k)) = _
    rw [map_subst hUV]
    congr 1
    funext m
    rcases m with m | m <;> exact map_X φ _
  · exact map_X φ _

theorem map_assocR (F : σ → MvPowerSeries (σ ⊕ σ) A) (hF0 : ∀ j, constantCoeff (F j) = 0)
    (i : σ) :
    MvPowerSeries.map φ (MvPowerSeries.subst (Sum.elim (FGLData.blockU A σ) (fun j =>
      MvPowerSeries.subst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (F j))) (F i)) =
    MvPowerSeries.subst (Sum.elim (FGLData.blockU B σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV B σ) (FGLData.blockW B σ)) (MvPowerSeries.map φ (F j))))
      (MvPowerSeries.map φ (F i)) := by
  have hX : ∀ k, constantCoeff (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ) k) = 0 :=
    fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hVW := hasSubst_of_constantCoeff_zero hX
  have hR : HasSubst (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (F j))) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X _
      · exact constantCoeff_subst_eq_zero hVW hX (hF0 k)
  rw [map_subst hR]
  congr 1
  funext k
  rcases k with k | k
  · exact map_X φ _
  · change MvPowerSeries.map φ (MvPowerSeries.subst _ (F k)) = _
    rw [map_subst hVW]
    congr 1
    funext m
    rcases m with m | m <;> exact map_X φ _

theorem map_swap (f : MvPowerSeries (σ ⊕ σ) A) :
    MvPowerSeries.map φ (MvPowerSeries.subst (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j))) f) =
    MvPowerSeries.subst (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) B)) (fun j => X (Sum.inl j)))
      (MvPowerSeries.map φ f) := by
  have hS : HasSubst (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j))) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  rw [map_subst hS]
  congr 1
  funext k
  rcases k with k | k <;> exact map_X φ _

/-- **Base change** of an integral formal group law. -/
def IntFGL.map (G : IntFGL A σ) : IntFGL B σ where
  F i := MvPowerSeries.map φ (G.F i)
  F0 i := constantCoeff_map_eq_zero φ (G.F0 i)
  unitL i := by rw [killCompl_map, G.unitL, map_X]
  unitR i := by rw [killCompl_map, G.unitR, map_X]
  assoc i := by rw [← map_assocL φ G.F G.F0, ← map_assocR φ G.F G.F0, G.assoc]
  comm i := by rw [← map_swap, ← G.comm]

theorem IntFGL.map_F (G : IntFGL A σ) (i : σ) :
    (G.map φ).F i = MvPowerSeries.map φ (G.F i) := rfl

end BaseChange

section Descent
variable {K : Type*} [CommRing K] (O : Subring K) {σ : Type*} [Fintype σ]

/-- A series with coefficients in `O`, as a series over `O`. -/
def liftSeries {τ : Type*} (f : MvPowerSeries τ K) (hf : ∀ d, coeff d f ∈ O) :
    MvPowerSeries τ O := fun d => ⟨coeff d f, hf d⟩

theorem map_liftSeries {τ : Type*} (f : MvPowerSeries τ K) (hf : ∀ d, coeff d f ∈ O) :
    MvPowerSeries.map O.subtype (liftSeries O f hf) = f := by
  ext d
  rw [coeff_map]
  rfl

theorem map_subtype_injective {τ : Type*} :
    Function.Injective (MvPowerSeries.map O.subtype : MvPowerSeries τ O → MvPowerSeries τ K) :=
  fun f g h => by
    ext d
    have := congrArg (coeff d) h
    rw [coeff_map, coeff_map] at this
    exact this

/-- **Descent** of an integral formal group law to a coefficient subring. -/
def IntFGL.ofSubring (G : IntFGL K σ) (hG : ∀ i d, coeff d (G.F i) ∈ O) : IntFGL O σ where
  F i := liftSeries O (G.F i) (hG i)
  F0 i := Subtype.ext (by
    change coeff 0 (G.F i) = 0
    rw [coeff_zero_eq_constantCoeff_apply, G.F0])
  unitL i := map_subtype_injective O (by
    rw [← killCompl_map, map_liftSeries, G.unitL, map_X])
  unitR i := map_subtype_injective O (by
    rw [← killCompl_map, map_liftSeries, G.unitR, map_X])
  assoc i := map_subtype_injective O (by
    have h0 : ∀ j, constantCoeff (liftSeries O (G.F j) (hG j)) = 0 := fun j => Subtype.ext (by
      change coeff 0 (G.F j) = 0
      rw [coeff_zero_eq_constantCoeff_apply, G.F0])
    rw [map_assocL O.subtype _ h0, map_assocR O.subtype _ h0]
    simp only [map_liftSeries]
    exact G.assoc i)
  comm i := map_subtype_injective O (by
    rw [map_swap, map_liftSeries]
    exact G.comm i)

theorem IntFGL.map_ofSubring_F (G : IntFGL K σ) (hG : ∀ i d, coeff d (G.F i) ∈ O) (i : σ) :
    MvPowerSeries.map O.subtype ((G.ofSubring O hG).F i) = G.F i :=
  map_liftSeries O _ _

end Descent

section ArithD0
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **The formal group law of `D_0` over `𝒪_L`**: an `IntFGL (integralClosure ℤ L) (Fin n)`
whose image in `L⟦U, V⟧` is the law of the Stage B chart rescaled by `M`. -/
theorem exists_arith_intFGL :
    let n := stalkTaylorDim L (arithObject A d L 0) (arithmetic_smooth A d L 0)
      (originOpen A d L 0) (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
    ∃ (M : ℕ) (G : IntFGL (integralClosure ℤ L).toSubring (Fin n)), M ≠ 0 ∧
      ∃ D : FGLData L (arithObject A d L 0) (originOpen A d L 0) (originOpen_affine A d L 0)
          (identity_mem_originOpen A d L 0) (Fin n),
        (∀ i, MvPowerSeries.map (integralClosure ℤ L).toSubring.subtype (G.F i) = D.F i) ∧
        D.τ = (rescale (fun _ => (M : L))).comp (arithStalkTaylor A d L).τ := by
  intro n
  obtain ⟨M, F, hM, hint, h0, hl, hr, hassoc, hcomm, D, hDF, hDτ⟩ :=
    arith_integral_formalGroupLaw_axioms A d L
  let GK : IntFGL L (Fin n) := ⟨F, h0, hl, hr, hassoc, hcomm⟩
  refine ⟨M, GK.ofSubring _ (fun i dd => hint i dd), hM, D, fun i => ?_, hDτ⟩
  rw [IntFGL.map_ofSubring_F, hDF]

end ArithD0

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
