import Foundations.Substitutions.WilsonTick.RavelWilsonSheets
import research.ModularWilson

/-! Wilson readings on indexed spin sheets. The two-by-two chart is the
restriction of the actual shear to one symplectic coordinate pair. Its
Weierstrass model retains the marking, including the choice of coordinates. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG PointCounts
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open Filter Topology _root_.YangMills NumberField
open scoped Classical NumberField.AdeleRing
noncomputable section
variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)

variable (g : GaugeGroup) (s : ℝ)

theorem wilson_equivalence (hs : 0 < s) :
    (∀ k : ℕ, Function.Injective (fun i : Fin (k+1) =>
      (QuotientGroup.mk (incoming v k i) : FiniteG ⧸ principalFour)) ∧
      (Matrix.diagonal (amplitude M v k)).rank = k+1 ∧
      Function.Bijective (encode M v g s k) ∧
      ∀ x : Fine.Level g s (k+1), down M v g s k (compile M v g s (k+1) x) =
        compile M v g s k (Fine.forgetGrid g s k x)) ∧
    CompleteSurvival.{0,0} (down M v g s) ∧
    ∃! y : Thread (down M v g s),
      Fine.FullReadings g s ((historyEquiv M v g s).symm y) ∧
      ∀ k (i : Fin (k+1)), let z := gridIndex.symm i.val
        ∀ a u, (y.val k).val i i.val a u / amplitude M v k i =
          (family g s).finiteMoment z.2.1 z.2.2 a u := by
  let e := historyEquiv M v g s
  obtain ⟨survival,_⟩ := native_survival M v g s hs
  obtain ⟨x,full,unique⟩ := Fine.fullReadings g s hs
  refine ⟨fun k => ⟨indexed v k,matrix_rank M v k,(rowEquiv M v g s k).bijective,
      compile_down M v g s k⟩,survival,e x,⟨?_,?_⟩,?_⟩
  · exact (e.symm_apply_apply x).symm ▸ full
  · intro k i z a u
    rw [sheet_entry, e.symm_apply_apply]
    exact (mul_div_cancel_left₀ ((x.val k).val i a u) (amplitude_ne M v k i)).trans
      (Fine.level_exact g s hs (x.val k) i a u)
  intro y good
  exact (e.symm_apply_eq.mp (unique (e.symm y) good.1))

#print axioms chart_equivalence
#print axioms wilson_equivalence
end
end Foundations.Logic.Survival.ExactWilson.Modular
