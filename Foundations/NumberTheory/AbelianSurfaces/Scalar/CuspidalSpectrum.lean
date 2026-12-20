/- Ravel Project, various models
Use the original arithmetic comparison exactly once. The three
eigenvalues of the actual returned section are evaluations on the
normalized radial solution at the origin. The four shift equations
are polynomial equations, not a global automorphy assertion. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspidalSurface
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GlobalDetermination
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpectralReadback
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
theorem cuspidal_spectrum [BorelSpace (Ambient F)]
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
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 := by
  obtain ⟨_,_,_,desc,f,y,nz,read,eig,alg,sub,zero⟩ :=
    cuspidal_surface e level u normalizer w m measureU realPlace A torsion bad polarized
      π onto a s h o points arrows covers analytic separate N height lower stab t localEq
      op cont triv lift integral
  dsimp only
  rw [Surface.readings_recovered]
  exact ⟨Radial.system_unit _,Surface.spectrum_spin A torsion.basis bad,
    Surface.spectrum_complex A torsion.basis bad,desc,f,y,nz,read,eig,alg,sub,zero⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
