/- Ravel Project, various models
The first nonzero class on a finite free jet target survives in
the kernel on the fibre. The class itself need not survive reduction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ExactLift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix
variable {F K Q L Z : Type} [CommRing F] [Field K] [Fintype Q] [DecidableEq Q]
    [Fintype L] [Fintype Z]

theorem specialize_kernel (φ : F →+* K) (onto : Function.Surjective φ)
    (units : ∀ a, φ a ≠ 0 → IsUnit a) (e : L → Matrix Z Q F)
    (v : Q → F) (nv : v ≠ 0) (zero : faces e v = 0) :
    ∃ x : Q → K, x ≠ 0 ∧ faces (fun l => (e l).map φ) x = 0 := by
  classical
  let D : Matrix (L × Z) Q F := Matrix.of fun i => e i.1 i.2
  have h : D *ᵥ v = 0 := funext fun i => congrFun (congrFun zero i.1) i.2
  by_contra! fail
  have inj : Function.Injective (D.map φ).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra nx
    exact fail x nx (funext fun l => funext fun z => congrFun hx (l,z))
  obtain ⟨U,hu⟩ := (D.map φ).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let P := U.toMatrix'
  have inv : P * D.map φ = 1 := by
    change U.toMatrix' * (D.map φ) = 1
    change U.comp (D.map φ).toLin' = LinearMap.id at hu
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,LinearMap.toMatrix'_toLin'] using congrArg LinearMap.toMatrix' hu
  choose s hs using onto
  let B := P.map s
  have red : B.map φ = P := by ext i j; exact hs _
  have u : IsUnit (B*D) := by
    apply (isUnit_iff_isUnit_det _).mpr
    apply units
    rw [RingHom.map_det]
    change ((B*D).map φ).det ≠ 0
    rw [Matrix.map_mul,red,inv,det_one]
    exact one_ne_zero
  exact nv (Matrix.mulVec_injective_of_isUnit u (by rw [← mulVec_mulVec,h,mulVec_zero,mulVec_zero]))

end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
