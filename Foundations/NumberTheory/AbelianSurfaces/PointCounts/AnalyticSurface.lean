import Foundations.NumberTheory.AbelianSurfaces.PointCounts.AnalyticMark
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.MarkedSection
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceModel

/-! Point-count comparisons on the same analytic family. The operator side
uses only coincident indexed exits. Both sides have one common chart. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
open Scalar Scalar.Betti Scalar.Discrete Scalar.ArithmeticDiagram Scalar.MultiPrime
open NumberField Filter Topology Foundations.Logic.Survival
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical Matrix.Norms.Elementwise CategoryTheory.MonObj
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "K" => principalFour
attribute [local instance] MultiPrime.finiteCosets

def steps (bad : Finset Place) := heckeElement ℚ 1 bad

def projected (bad : Finset Place) (i : Test bad) (g : Space)
    (z : FrameOrbit ℚ) (b : GroupAt) : ℂ :=
  let a := ATG.start K (steps bad) i
  let hd := Nat.zero_lt_of_lt a.isLt
  ∑ e ∈ HeckeCoincidence.exits hd (a,a),
    g.val.val z (b * ATG.move K (steps bad) i e.1)

theorem projected_eq (bad : Finset Place) (i : Test bad) (g : Space)
    (z : FrameOrbit ℚ) (b : GroupAt) :
    projected bad i g z b = (analyticHecke K (steps bad i) g).val.val z b := by
  let a := ATG.start K (steps bad) i
  have eq := HeckeCoincidence.strict_sum (Nat.zero_lt_of_lt a.isLt) (a,a)
    (fun e => g.val.val z (b * ATG.move K (steps bad) i e.1))
  exact eq.trans (ATG.single_action K (steps bad) i g.val z b).symm

/-- At every frame the finite-survival readings and indexed Hecke readings
are both analytic, simultaneously for the entire finite test set. -/
theorem surface_charts (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] :
    ∃ (M : Model A) (bad : Finset Place), M.Pointed ∧
      (∀ v : Site bad, ∀ (k : Type) [Field k] [Algebra (𝓞 ℚ ⧸ v.val.val) k],
        Smooth (pullback.snd M.π (Spec.map (CommRingCat.ofHom (algebraMap ℤ k))))) ∧
      CompleteSurvival.{0,0} (allDown M bad) ∧
      ∃ (h : Thread (allDown M bad)) (x y : ℝ) (base : Space),
      readings M bad h = target M bad ∧ ATG.IndependentPair x y ∧
      ∀ u : LinearMap.ker (atMark x y),
        let f := base + u.val
        atMark x y f = 1 ∧ Continuous (adelic K f.val) ∧ adelic K f.val ≠ 0 ∧
        (∀ b k, (HeckeCoincidence.screen K (k+1) b).map
          (fun j => f.val.val (point (ATG.origin x y)) (position K j)) =
            some (f.val.val (point (ATG.origin x y)) b)) ∧
        (∀ t n, BasisAt M bad h x y f t n) ∧
        ∀ (I : Finset (Test bad)) (b : GroupAt) (z : FrameOrbit ℚ),
          ∃ (F : (InfinitePlace ℚ → Frame) → ℂ)
            (G : Test bad → (InfinitePlace ℚ → Frame) → ℂ),
          AnalyticAt ℂ F z.val.1 ∧
          (∀ i, AnalyticAt ℂ (G i) z.val.1 ∧
            AnalyticAt ℂ (fun P => G i P - readings M bad h i * F P) z.val.1) ∧
          ∀ᶠ P in 𝓝 z.val.1, ∀ r : FrameOrbit ℚ, r.val.1 = P →
            f.val.val r b = r.val.2^3 * F P ∧
            ∀ i ∈ I, projected bad i f r b = r.val.2^3 * G i P ∧
              projected bad i f r b - target M bad i * f.val.val r b =
                r.val.2^3 * (G i P - readings M bad h i * F P) := by
  obtain ⟨M,pt⟩ := pointed_model A
  obtain ⟨bad,good⟩ := smooth_places M
  obtain ⟨surv,uniq,_⟩ := all_survival M bad
  obtain ⟨h,_⟩ := uniq.exists
  obtain ⟨x,y,base,indep,all⟩ := analytic_basis M bad h
  refine ⟨M,bad,pt,good,surv,h,x,y,base,readings_eq M bad h,indep,fun u => ?_⟩
  intro f
  obtain ⟨one,cont,live,bases⟩ := all u
  refine ⟨one,cont,live,screened_read f x y,bases,fun I b z => ?_⟩
  obtain ⟨F,hF,eqF⟩ := f.property b z
  choose G hG eqG using fun i => (analyticHecke K (steps bad i) f).property b z
  refine ⟨F,G,hF,fun i => ⟨hG i,(hG i).sub (analyticAt_const.mul hF)⟩,?_⟩
  have together := Filter.eventually_all.mpr (fun i : ↥I => eqG i.val)
  filter_upwards [eqF,together] with P hf hg r hr
  refine ⟨hf r hr,fun i hi => ?_⟩
  rw [projected_eq,hg ⟨i,hi⟩ r hr,hf r hr,readings_eq]
  exact ⟨rfl,by rw [mul_sub,mul_left_comm (target M bad i)]⟩

#print axioms surface_charts
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
