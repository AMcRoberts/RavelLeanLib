/- Ravel Project, various models
Stage 2 assembly: the arithmetic alternative of the principal tower together with the
cuspidal spectrum of the surface, in one statement.

1. `automorphic_abelian_surface`: for scalar geometric endomorphisms, the principal field is a
   number field, the principal tower is a proper integral isogeny family, and either the
   `p`-adic representation is absolutely irreducible on every finite-index subgroup with all
   frame comparisons, or no two principal models are monoid-isomorphic and an axial point
   survives at every depth; simultaneously the cuspidal spectrum output of
   `cuspidal_spectrum` holds.
2. `automorphic_abelian_surface_of_uniformFrames`: with the Stage 1 conclusion
   `uniformFrames`, the failure branch is absent.
3. `automorphic_abelian_surface_of_finite_retract_targets`: the same conclusion from the
   direct-factor finiteness input of `uniformFrames_of_finite_retract_targets`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspidalSpectrum
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralDirectFactorFiniteness
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceEnergy
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti MeasureTheory Discrete Cusp AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (normalizer : Global F →* ℂ) (w : Ambient F → Q → ℂ)

variable [MeasurableSpace (Ambient F)] [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ p, MeasurableSpace (Orbit F p)]
    [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    (measureU : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (measureU p)]

variable {R K T V W : Type} [CommRing R] [Field K]
    [Fintype T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [DecidableEq Q] [Fintype Z]

set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface, end to end.** The arithmetic alternative of the principal
tower and the cuspidal spectrum of the surface hold together. -/
theorem automorphic_abelian_surface [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (sc : Surface.scalarEndomorphisms A)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (NumberField (Surface.principalField A torsion.basis) ∧
      (∀ n, IsProper (Surface.principalModel A torsion n).hom ∧
        IsIntegral (Surface.principalModel A torsion n).left ∧
        IsFinite (Surface.arithIsogeny A torsion (Surface.principalField A torsion.basis) n).left ∧
        Flat (Surface.arithIsogeny A torsion (Surface.principalField A torsion.basis) n).left ∧
        Surjective (Surface.arithIsogeny A torsion (Surface.principalField A torsion.basis) n).left) ∧
      (((∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
          Representation.IsIrreducible (Spin.underlying ((Spin.extend
            (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
          Surface.allComparisons A torsion.basis) ∨
        ((∀ m n : ℕ, m < n → ∀ f : Surface.principalModel A torsion n ≅ Surface.principalModel A torsion m,
          ¬ CategoryTheory.IsMonHom f.hom) ∧
         ∃ (i j : Index), ∀ n, Surface.pointProjection A torsion
          (Surface.principalFrame A torsion.basis) n (Surface.axial A torsion i j) ≠ 0))) ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  ⟨Surface.arithmetic_tate_alternative A torsion sc,
    cuspidal_spectrum e level u normalizer w m measureU realPlace A torsion bad polarized
      π onto a s h o points arrows covers analytic separate N height lower stab t localEq
      op cont triv lift integral⟩


set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface, every endomorphism type.** No hypothesis on the endomorphisms:
the arithmetic trichotomy of the principal tower (uniform frames, a collision-free tower with a
surviving axial point, or a non-scalar geometric map on points) and the cuspidal spectrum of the
surface hold together. `automorphic_abelian_surface` is the scalar case. -/
theorem automorphic_abelian_surface_general [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (NumberField (Surface.principalField A torsion.basis) ∧
      (∀ n, IsProper (Surface.principalModel A torsion n).hom ∧
        IsIntegral (Surface.principalModel A torsion n).left ∧
        IsFinite (Surface.arithIsogeny A torsion (Surface.principalField A torsion.basis) n).left ∧
        Flat (Surface.arithIsogeny A torsion (Surface.principalField A torsion.basis) n).left ∧
        Surjective (Surface.arithIsogeny A torsion (Surface.principalField A torsion.basis) n).left) ∧
      (((∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
          Representation.IsIrreducible (Spin.underlying ((Spin.extend
            (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
          Surface.allComparisons A torsion.basis) ∨
        ((∀ m n : ℕ, m < n → ∀ f : Surface.principalModel A torsion n ≅ Surface.principalModel A torsion m,
          ¬ CategoryTheory.IsMonHom f.hom) ∧
         ∃ (i j : Index), ∀ n, Surface.pointProjection A torsion
          (Surface.principalFrame A torsion.basis) n (Surface.axial A torsion i j) ≠ 0) ∨
        ¬ Surface.scalarGeometry A)) ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  ⟨Surface.arithmetic_tate_trichotomy A torsion,
    cuspidal_spectrum e level u normalizer w m measureU realPlace A torsion bad polarized
      π onto a s h o points arrows covers analytic separate N height lower stab t localEq
      op cont triv lift integral⟩


set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface from uniform frames.** With the Stage 1 conclusion
`uniformFrames`, the representation is absolutely irreducible on every finite-index subgroup,
all frame comparisons hold, and the cuspidal spectrum output holds. -/
theorem automorphic_abelian_surface_of_uniformFrames [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (frames : Surface.uniformFrames A torsion.basis)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  ⟨fun J _ _ _ emb => Surface.absolute_from_frame A torsion.basis frames J emb,
    Surface.compare_frames A torsion.basis frames,
    cuspidal_spectrum e level u normalizer w m measureU realPlace A torsion bad polarized
      π onto a s h o points arrows covers analytic separate N height lower stab t localEq
      op cont triv lift integral⟩

open CategoryTheory in
set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface from finitely many retract targets.** If every principal
model is a monoid retract of some `Zt n`, the `Zt n` lie in finitely many monoid-isomorphism
classes, and each monoid of monoid endomorphisms of `Zt n` is a full-rank `ℤ`-order in a
rational matrix algebra, then the conclusion of
`automorphic_abelian_surface_of_uniformFrames` holds. -/
theorem automorphic_abelian_surface_of_finite_retract_targets [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (sc : Surface.scalarEndomorphisms A)
    (Zt : ℕ → Surface.FieldVariety (Surface.principalField A torsion.basis))
    [∀ n, CategoryTheory.MonObj (Zt n)] {I : Type*} [Finite I] (zc : ℕ → I)
    (hzc : ∀ m n, zc m = zc n → ∃ f : Zt m ≅ Zt n, CategoryTheory.IsMonHom f.hom)
    (inc : ∀ n, Surface.principalModel A torsion n ⟶ Zt n)
    (proj : ∀ n, Zt n ⟶ Surface.principalModel A torsion n)
    [∀ n, CategoryTheory.IsMonHom (inc n)] [∀ n, CategoryTheory.IsMonHom (proj n)]
    (hret : ∀ n, inc n ≫ proj n = CategoryTheory.CategoryStruct.id _)
    (k : ℕ → ℕ) (Rk : ∀ n, Subring (Matrix (Fin (k n)) (Fin (k n)) ℚ))
    (hR : ∀ n, Surface.IsMatrixOrder (Rk n)) (Φ : ∀ n, Surface.monHomEnd (Zt n) ≃* Rk n)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  automorphic_abelian_surface_of_uniformFrames e level u normalizer w m measureU realPlace A torsion (Surface.uniformFrames_of_finite_retract_targets A torsion sc Zt zc hzc inc proj hret k Rk hR Φ).1 bad polarized
      π onto a s h o points arrows covers analytic separate N height lower stab t localEq
      op cont triv lift integral

section SupportGeometryNonP

open Matrix

set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface from full `deepAlgebra`** (eliminates both the failure branch
and the `scalarEndomorphisms A` requirement from Stage 1 irreducibility/comparisons). -/
theorem automorphic_abelian_surface_of_deep_eq_top [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (htop : Surface.deepAlgebra (Surface.integralDual torsion.basis (Surface.action A))
      (Surface.principalFrame A torsion.basis) = ⊤)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  automorphic_abelian_surface_of_uniformFrames e level u normalizer w m measureU realPlace A torsion
    (Surface.carrier_rank_zero_of_deep_eq_top A torsion torsion.basis htop).2.1 bad polarized
    π onto a s h o points arrows covers analytic separate N height lower stab t localEq
    op cont triv lift integral

set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface from two non-`p` good places**:
any two good places `v₁, v₂ : Surface.Away F p bad` (`vᵢ ∤ p`) generating disjoint irreducible
`ℚ_p`-subalgebras at `(principalFrame A torsion.basis).index.factorial` unconditionally supply
`uniformFrames` and close `automorphic_abelian_surface` with zero Faltings/Northcott/endomorphism
hypothesis in Stage 1. -/
theorem automorphic_abelian_surface_of_nonP_places [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (v₁ v₂ : Surface.Away F p bad)
    (irr₁ : Irreducible ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₁) ^
      (Surface.principalFrame A torsion.basis).index.factorial).charpoly)
    (irr₂ : Irreducible ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₂) ^
      (Surface.principalFrame A torsion.basis).index.factorial).charpoly)
    (hdisj :
      let F₁ := (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₁) ^
        (Surface.principalFrame A torsion.basis).index.factorial
      let F₂ := (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₂) ^
        (Surface.principalFrame A torsion.basis).index.factorial
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1)
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  automorphic_abelian_surface_of_uniformFrames e level u normalizer w m measureU realPlace A torsion
    (Surface.carrier_rank_zero_of_nonP_places A torsion torsion.basis bad v₁ v₂ irr₁ irr₂ hdisj).2.1
    bad polarized π onto a s h o points arrows covers analytic separate N height lower stab t
    localEq op cont triv lift integral

set_option maxHeartbeats 2000000 in
/-- **Automorphic abelian surface from one good non-`p` place and one rank-one inertia witness**:
closes `automorphic_abelian_surface` directly via
`Surface.carrier_rank_zero_of_nonP_place_and_rank_one`. -/
theorem automorphic_abelian_surface_of_nonP_place_and_rank_one [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F)) (v : Surface.Away F p bad) (r : ℕ)
    (hr : Surface.placesFrob F p bad v ^ r ∈ Surface.principalFrame A torsion.basis)
    (irr : Irreducible ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v) ^ r).charpoly)
    {w₁ φ₁ : Index → ℚ_[p]}
    (hN : Matrix.vecMulVec w₁ φ₁ ∈ Surface.deepAlgebra (Surface.integralDual torsion.basis (Surface.action A))
      (Surface.principalFrame A torsion.basis))
    (hw₁ : w₁ ≠ 0) (hφ₁ : φ₁ ≠ 0)
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 :=
  automorphic_abelian_surface_of_uniformFrames e level u normalizer w m measureU realPlace A torsion
    (Surface.carrier_rank_zero_of_nonP_place_and_rank_one A torsion torsion.basis bad v r hr irr
      hN hw₁ hφ₁).2.1
    bad polarized π onto a s h o points arrows covers analytic separate N height lower stab t
    localEq op cont triv lift integral

end SupportGeometryNonP

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
