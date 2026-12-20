/- Ravel Project, various models
A common statement tying the Tate action to the diagram and Hilbert
constructions. The finite places, Frobenius actions, norms and coefficient
embedding are constructed from the ground field and the prime. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceInput
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramOccurrence
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PlaceSystem
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrobeniusIndependence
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

variable {R K T V W I : Type} [CommRing R] [Field K]
    [Fintype T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [DecidableEq Q] [Fintype Z] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1400000 in
theorem surface_occurrence [IsDomain R] [IsNoetherianRing R]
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
    (d : (Surface.Away F p bad × Fin 3) → ℕ) (rep : ∀ i, Fin (d i) → level)
    (full : ∀ i, Function.Bijective (fun j =>
      (QuotientGroup.mk (rep i j) : Sheets level (t i))))
    (localEq : ∀ i z b, (∑ j, u z (b*(rep i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    (b : Parabolic → Global F → I → Global F) (cover : ∀ p g, ∃ i, b p g i = g)
    (M : Parabolic → Global F → Test level (Surface.Away F p bad × Fin 3) → Matrix I I ℂ)
    (inter : ∀ y p g i, periods measureU p (b p g)
      (translates _ (Cusp.shift level t d rep i) (vector w y)) =
        M p g i *ᵥ periods measureU p (b p g) (vector w y))
    (gap : ∀ r g, ∃ i, (M r g i -
      (reading level (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i / twist level t normalizer i) • (1 : Matrix I I ℂ)).det ≠ 0)
    [FiniteDimensional ℂ (system level t d rep (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    (∀ v : Surface.Away F p bad, Surface.cohomologicalMultiplier F p v.val =
      (Surface.cardinal F v.val : ℚ_[p])) ∧
    (∀ (r : Parabolic) (f : Ambient F → ℂ) (g : Global F) (u₀ : radical F r),
      constantTerm measureU f r (g*u₀.val) = constantTerm measureU f r g) ∧
    (∀ v (x : ℂ), let values := Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p);
            fullSpin (Surface.placesNorm F p bad v : ℂ) (values (v,0)) (values (v,1)) (values (v,2)) x =
              ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v).charpoly.map (Surface.coefficientEmbedding p)).eval x) ∧
    (∃ f : analyticSections level, adelic level f.val ≠ 0 ∧
      (∀ i, sectionHecke level (t i) f.val = (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • f.val) ∧ ∃ J, realizes level f.val J) ∧
    ∃ v ∈ system level t d rep (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m, v ≠ 0 ∧
      cyclic (regular m (Global F)) v ≤ periodKernel m measureU (embed F) (Global F) ∧
      irreducible (regular m (Global F)) (cyclic (regular m (Global F)) v) := by
  refine ⟨fun v => Surface.multiplier_value F p v.val v.property.1,
    fun r f g u₀ => Cusp.constantTerm_invariant measureU r f g u₀,
    fun v x => Surface.spin_at A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p) v (Surface.positive F p bad v) (polarized v) x,?_⟩
  exact from_arithmetic e level u normalizer w m measureU π onto a s h o points arrows covers analytic separate
    N height lower stab t d rep full (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p))
    localEq op cont triv lift integral b cover M inter gap
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
