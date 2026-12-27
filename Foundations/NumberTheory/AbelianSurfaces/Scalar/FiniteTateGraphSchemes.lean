/- Ravel Project, various models
Reduced geometric models for the finite Tate graphs and their division maps. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteTateGraphs
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitClosureScheme

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Betti
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "E" => Integral A p →ₗ[ℤ_[p]] Integral A p
local notation "T" => torsionPoints A

private def graphPair (x y : Points A) : ClosedBase ⟶ geomSquare A :=
  pullback.lift (liftPoint A x) (liftPoint A y) ((lift_snd A x).trans (lift_snd A y).symm)

private def graphPoint (x y : Points A) : geomSquare A :=
  graphPair A x y (IsLocalRing.closedPoint Closure)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem graphPoint_fst (x y : Points A) :
    firstG A (graphPoint A x y) = evaluate A x :=
  congrArg (fun f : ClosedBase ⟶ baseExt A => f (IsLocalRing.closedPoint Closure))
    (pullback.lift_fst _ _ _)

omit [GrpObj A] [GeometricallyIntegral A.hom] in
private theorem graphPoint_closed (x y : Points A) : IsClosed {graphPoint A x y} := by
  have : IsProper (projection A) := projection_proper A
  have : IsProper (squareBase A) := by unfold squareBase firstG; infer_instance
  have base : graphPair A x y ≫ squareBase A = 𝟙 _ := by
    unfold squareBase
    rw [← Category.assoc,graphPair,pullback.lift_fst,lift_snd]
  exact ((pointEquivClosedPoint (squareBase A)) ⟨graphPair A x y,base⟩).property

def tateGraphPoint (e : E) (n : ℕ) (x : (T) (p^n)) : geomSquare A :=
  graphPoint A x.val (tateGraphOperator A d e n x).val

theorem tateGraphPoint_inj (e : E) (n : ℕ) : Function.Injective (tateGraphPoint A d e n) := by
  intro x y h
  have e₁ := congrArg (firstG A) h
  change firstG A (graphPoint A x.val _) = firstG A (graphPoint A y.val _) at e₁
  rw [graphPoint_fst,graphPoint_fst] at e₁
  exact Subtype.ext (eval_inj A e₁)

def tateGraphSupport (e : E) (n : ℕ) : Closeds (geomSquare A) :=
  ⟨Set.range (tateGraphPoint A d e n), by
    have : Finite ((T) (p^n)) := Set.finite_coe_iff.mpr (torsion_levels A d n)
    rw [← Set.biUnion_of_singleton (Set.range (tateGraphPoint A d e n))]
    exact (Set.finite_range _).isClosed_biUnion (fun z ⟨x,hx⟩ => hx ▸ graphPoint_closed A _ _)⟩

abbrev tateGraphIdeal (e : E) (n : ℕ) :=
  Scheme.IdealSheafData.vanishingIdeal (tateGraphSupport A d e n)

abbrev tateGraphScheme (e : E) (n : ℕ) : Scheme := (tateGraphIdeal A d e n).subscheme

abbrev tateGraphInclusion (e : E) (n : ℕ) : tateGraphScheme A d e n ⟶ geomSquare A :=
  (tateGraphIdeal A d e n).subschemeι

theorem tateGraphScheme_range (e : E) (n : ℕ) :
    Set.range (tateGraphInclusion A d e n) = Set.range (tateGraphPoint A d e n) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal (tateGraphSupport A d e n)

theorem tateGraphScheme_reduced (e : E) (n : ℕ) : IsReduced (tateGraphScheme A d e n) := by
  let I := tateGraphIdeal A d e n
  have chart (i : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X i) := by
    change IsReduced (Spec (.of (Γ(geomSquare A,i.1) ⧸ I.ideal i)))
    have red : _root_.IsReduced (Γ(geomSquare A,i.1) ⧸ I.ideal i) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
    infer_instance
  let := chart
  exact IsReduced.of_openCover (tateGraphScheme A d e n) I.subschemeCover.openCover

private def tateGraphSchemeParamData (e : E) (n : ℕ) :
    {f : ((T) (p^n)) ≃ tateGraphScheme A d e n //
      ∀ x, tateGraphInclusion A d e n (f x) = tateGraphPoint A d e n x} := by
  have lift (x : (T) (p^n)) : ∃ y, tateGraphInclusion A d e n y = tateGraphPoint A d e n x := by
    have mem : tateGraphPoint A d e n x ∈ Set.range (tateGraphInclusion A d e n) := by
      rw [tateGraphScheme_range]
      exact ⟨x,rfl⟩
    exact mem
  choose g hg using lift
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩,hg⟩
  · intro x y h
    exact tateGraphPoint_inj A d e n (by rw [← hg, ← hg, h])
  · intro y
    have h : tateGraphInclusion A d e n y ∈ Set.range (tateGraphPoint A d e n) := by
      rw [← tateGraphScheme_range]
      exact ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := h
    exact ⟨x,(tateGraphInclusion A d e n).isClosedEmbedding.injective ((hg x).trans hx)⟩

/-- The finite geometric graph has exactly one point over each input. -/
def tateGraphSchemeParam (e : E) (n : ℕ) : ((T) (p^n)) ≃ tateGraphScheme A d e n :=
  (tateGraphSchemeParamData A d e n).val

theorem tateGraphSchemeParam_read (e : E) (n : ℕ) (x : (T) (p^n)) :
    tateGraphInclusion A d e n (tateGraphSchemeParam A d e n x) = tateGraphPoint A d e n x :=
  (tateGraphSchemeParamData A d e n).property x

theorem tateGraphScheme_card (e : E) (n : ℕ) :
    Nat.card (tateGraphScheme A d e n) = (p^n)^4 :=
  (Nat.card_congr (tateGraphSchemeParam A d e n)).symm.trans (traceSurfaceTorsion_card A d n)

private def graphAmbientDivision (s : ℕ) : geomSquare A ⟶ geomSquare A :=
  both A (affineMap A (p^s) 0) (affine_over A (p^s) 0)

omit [Fact p.Prime] in
private theorem graphAmbientDivision_point (s : ℕ) (x y : Points A) :
    graphAmbientDivision (p := p) A s (graphPoint A x y) = graphPoint A (p^s • x) (p^s • y) := by
  have eq : graphPair A x y ≫ graphAmbientDivision (p := p) A s =
      graphPair A (p^s • x) (p^s • y) := by
    apply pullback.hom_ext
    · rw [graphAmbientDivision,both,Category.assoc,pullback.lift_fst,← Category.assoc,
        graphPair,pullback.lift_fst,affine_eval,add_zero]
      simp [graphPair]
    · rw [graphAmbientDivision,both,Category.assoc,pullback.lift_snd,← Category.assoc,
        graphPair,pullback.lift_snd,affine_eval,add_zero]
      simp [graphPair]
  exact congrArg (fun f : ClosedBase ⟶ geomSquare A => f (IsLocalRing.closedPoint Closure)) eq

theorem graphAmbientDivision_graphPoint (e : E) (n s : ℕ) (x : (T) (p^(n+s))) :
    graphAmbientDivision (p := p) A s (tateGraphPoint A d e (n+s) x) =
      tateGraphPoint A d e n (tateGraphDivision A n s x) := by
  unfold tateGraphPoint
  rw [graphAmbientDivision_point]
  apply congrArg (graphPoint A _)
  exact congrArg Subtype.val (tateGraphDivision_commutes A d e n s x)

/-- The restriction of actual multiplication on the square to the
reduced graphs. This is a scheme morphism, with a fixed target at any
chosen precision n. -/
theorem exists_tateGraphSchemeDivision (e : E) (n s : ℕ) :
    ∃ f : tateGraphScheme A d e (n+s) ⟶ tateGraphScheme A d e n,
      f ≫ tateGraphInclusion A d e n =
        tateGraphInclusion A d e (n+s) ≫ graphAmbientDivision (p := p) A s := by
  have : IsReduced (tateGraphScheme A d e (n+s)) := tateGraphScheme_reduced A d e _
  have : IsProper (projection A) := projection_proper A
  have gp : IsProper (squareBase A) := by unfold squareBase firstG; infer_instance
  let X := tateGraphScheme A d e (n+s)
  let f := tateGraphInclusion A d e (n+s) ≫ graphAmbientDivision (p := p) A s
  have : IsProper (tateGraphInclusion A d e (n+s) ≫ squareBase A) := inferInstance
  have : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (tateGraphInclusion A d e (n+s) ≫ squareBase A)
  have : CompactSpace X :=
    QuasiCompact.compactSpace_of_compactSpace (tateGraphInclusion A d e (n+s) ≫ squareBase A)
  have : IsNoetherian X := ⟨⟩
  have : QuasiCompact f := inferInstance
  apply factor_reduced_closed_range f (tateGraphSupport A d e n)
  rintro _ ⟨z,rfl⟩
  have mem : tateGraphInclusion A d e (n+s) z ∈ Set.range (tateGraphPoint A d e (n+s)) := by
    rw [← tateGraphScheme_range]
    exact ⟨z,rfl⟩
  obtain ⟨x,hx⟩ := mem
  change f z ∈ Set.range (tateGraphPoint A d e n)
  rw [show f z = graphAmbientDivision (p := p) A s (tateGraphInclusion A d e (n+s) z) from rfl,
    ← hx,graphAmbientDivision_graphPoint]
  exact ⟨_,rfl⟩

def tateGraphSchemeDivision (e : E) (n s : ℕ) :
    tateGraphScheme A d e (n+s) ⟶ tateGraphScheme A d e n :=
  (exists_tateGraphSchemeDivision A d e n s).choose

theorem tateGraphSchemeDivision_read (e : E) (n s : ℕ) (x : (T) (p^(n+s))) :
    tateGraphSchemeDivision A d e n s (tateGraphSchemeParam A d e (n+s) x) =
      tateGraphSchemeParam A d e n (tateGraphDivision A n s x) := by
  apply (tateGraphInclusion A d e n).isClosedEmbedding.injective
  have h := (exists_tateGraphSchemeDivision A d e n s).choose_spec
  change tateGraphSchemeDivision A d e n s ≫ tateGraphInclusion A d e n = _ at h
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, tateGraphSchemeParam_read,
    graphAmbientDivision_graphPoint, tateGraphSchemeParam_read]

/-- This is an exact relative upper bound, on fibres of the actual scheme
map and for every fixed target level. -/
theorem tateGraphSchemeDivision_fibre_card (e : E) (n s : ℕ) (z : tateGraphScheme A d e n) :
    Nat.card {y // tateGraphSchemeDivision A d e n s y = z} = (p^s)^4 := by
  let a := tateGraphSchemeParam A d e (n+s)
  let b := tateGraphSchemeParam A d e n
  obtain ⟨x,rfl⟩ := b.surjective z
  let f (y : {y // tateGraphDivision A n s y = x}) :
      {y // tateGraphSchemeDivision A d e n s y = b x} :=
    ⟨a y.val,(tateGraphSchemeDivision_read A d e n s y.val).trans (congrArg b y.property)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (a.injective (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩
      obtain ⟨y,rfl⟩ := a.surjective z
      have e' := b.injective ((tateGraphSchemeDivision_read A d e n s y).symm.trans hz)
      exact ⟨⟨y,e'⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (tateGraphDivision_fibre_card A d n s x)

theorem tateGraphBase_finite (e : E) (n : ℕ) :
    IsFinite (tateGraphInclusion A d e n ≫ squareBase A) := by
  let f := tateGraphInclusion A d e n ≫ squareBase A
  have : IsProper (projection A) := projection_proper A
  have : IsProper (squareBase A) := by unfold squareBase firstG; infer_instance
  have : IsProper f := inferInstanceAs (IsProper (tateGraphInclusion A d e n ≫ squareBase A))
  have : Finite ((T) (p^n)) := Set.finite_coe_iff.mpr (torsion_levels A d n)
  have : Finite (tateGraphScheme A d e n) := Finite.of_equiv _ (tateGraphSchemeParam A d e n)
  exact (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr ⟨inferInstance,
    LocallyQuasiFinite.of_finite_preimage_singleton f (fun _ => Set.toFinite _)⟩

/-- The division map is finite as a scheme morphism, with the relative
geometric fibre bound computed above. -/
theorem tateGraphSchemeDivision_finite (e : E) (n s : ℕ) :
    IsFinite (tateGraphSchemeDivision A d e n s) := by
  let f := tateGraphSchemeDivision A d e n s
  let b := tateGraphInclusion A d e n ≫ squareBase A
  have : IsFinite b := tateGraphBase_finite A d e n
  have hf := (exists_tateGraphSchemeDivision A d e n s).choose_spec
  change f ≫ tateGraphInclusion A d e n = _ at hf
  have base : graphAmbientDivision (p := p) A s ≫ squareBase A = squareBase A := by
    unfold graphAmbientDivision both squareBase firstG
    rw [← Category.assoc,pullback.lift_fst,Category.assoc,affine_over]
  have eq : f ≫ b = tateGraphInclusion A d e (n+s) ≫ squareBase A := by
    change f ≫ tateGraphInclusion A d e n ≫ squareBase A = _
    rw [← Category.assoc,hf,Category.assoc,base]
  have : IsFinite (f ≫ b) := eq.symm ▸ tateGraphBase_finite A d e (n+s)
  exact IsFinite.of_comp f b

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
