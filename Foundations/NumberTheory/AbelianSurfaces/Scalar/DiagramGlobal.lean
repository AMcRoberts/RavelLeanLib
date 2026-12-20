/- Ravel Project, various models
From the arithmetic matrices to an analytic global function.
Rational descent, frame homogeneity, compact invariance and the
Hecke equations are all tested modulo the same face rows. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricRows
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti
noncomputable section

variable {R K F T V W L Q Z S : Type} [CommRing R] [Field K] [Field F] [NumberField F]
    [Fintype T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [Fintype Q] [DecidableEq Q] [Fintype Z]

omit [DecidableEq Q] [Fintype L] [Fintype Z] in
theorem preserves (N : S → Matrix Q Q ℂ) (e : L → Matrix Z Q ℂ)
    (stab : ∀ s l z, e l z ᵥ* N s ∈ Submodule.span ℂ (faceRows e))
    (s : S) (x : Q → ℂ) (hx : faces e x = 0) : faces e (N s *ᵥ x) = 0 := by
  funext l z
  change e l z ⬝ᵥ N s *ᵥ x = 0
  rw [dotProduct_mulVec]
  exact annihilate e hx (stab s l z)

omit [DecidableEq Q] [Fintype L] [Fintype Z] in
theorem lift_eigen (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ) (e : L → Matrix Z Q ℂ)
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (x : Q → ℂ) (hx : faces e x = 0) (N : Matrix Q Q ℂ) (zero : N *ᵥ x = 0)
    (t : FinitePart F) [Fintype (Sheets level t)] {I : Type} [Fintype I]
    (rep : I → level) (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets level t)))
    (c : ℂ) (localEq : ∀ z b, (∑ i, u z (b*(rep i).val*t)) - c • u z b - u z b ᵥ* N ∈
      Submodule.span ℂ (faceRows e)) :
    sectionHecke level t (glue level u e covers analytic x hx).val =
      c • (glue level u e covers analytic x hx).val := by
  let f := (glue level u e covers analytic x hx).val
  apply Subtype.ext
  funext z b
  change sumAt level t (f.val z) (f.property.2.1 z) b = c * (u z b ⬝ᵥ x)
  rw [sumAt_representatives level t rep full]
  have h := annihilate e hx (localEq z b)
  rw [sub_dotProduct,← dotProduct_mulVec,zero,dotProduct_zero,sub_zero,sub_dotProduct,
    sum_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at h
  exact h

theorem global_from_matrices [IsDomain R] [IsNoetherianRing R]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R) (e : L → Matrix Z Q ℂ)
    (points : ∀ d : R, d ≠ 0 → ∃ φ : R →+* K, φ d ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : S → Matrix Q Q ℂ) (d : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → d i < d j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (place : S → FinitePart F) [∀ t, Fintype (Sheets level (place t))]
    (I : S → Type) [∀ t, Fintype (I t)] (rep : ∀ t, I t → level)
    (full : ∀ t, Function.Bijective (fun i =>
      (QuotientGroup.mk (rep t i) : Sheets level (place t))))
    (c : S → ℂ)
    (localEq : ∀ t z b, (∑ i, u z (b*(rep t i).val*place t)) - c t • u z b - u z b ᵥ* N t ∈
      Submodule.span ℂ (faceRows e)) :
    ∃ f : analyticSections level, (∃ y : Q → ℂ, faces e y = 0 ∧ f.val.val = assembled u y) ∧
      adelic level f.val ≠ 0 ∧
      (∀ t, sectionHecke level (place t) f.val = c t • f.val) ∧
      ∃ J, realizes level f.val J := by
  obtain ⟨x,nx,hx⟩ := finite_return π onto a s h o e points arrows
  obtain ⟨y,ny,hy,ker⟩ := terminal N e d lower (preserves N e stab) x nx hx
  have live := glue_live level u e covers analytic y hy ny separate
  refine ⟨glue level u e covers analytic y hy,⟨y,hy,rfl⟩,live,fun t => ?_,
    section_constituent level _ (fun z => live (by rw [z,map_zero]))⟩
  exact lift_eigen level u e covers analytic y hy (N t) (ker t)
    (place t) (rep t) (full t) (c t) (localEq t)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
