/- Ravel Project, various models
The fibres on all scheme points are exactly the simultaneous orbits.
No separation hypothesis on the target and no closed-point restriction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GlobalProjection
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)

theorem chart_fibre {U : Index → (baseExt A).Opens} (u : fixedPatches (p := p) A n U)
    [IsAffine (chartSpace A U)] (x y : chartSpace A U)
    (eq : chartProjection A b H n u x = chartProjection A b H n u y) :
    ∃ g : orbitKernel A b H n, (onFour A b H n u g).left x = y := by
  let := deckAction A b H n u
  let i := (chartSpace A U).toSpecΓ
  let P : PrimeSpectrum (chartRing A U) := i x
  let Q : PrimeSpectrum (chartRing A U) := i y
  obtain ⟨g,hg⟩ := (local_spectrum A b H n u).2.2 P Q eq
  let m := (onFour A b H n u (g⁻¹).toAdd).left
  have e : PrimeSpectrum.comap m.appTop.hom P = Q := by
    apply PrimeSpectrum.ext
    rw [hg]
    ext a
    change g⁻¹ • a ∈ P.asIdeal ↔ a ∈ g • P.asIdeal
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := g) (x := g⁻¹ • a),smul_inv_smul]
  refine ⟨(g⁻¹).toAdd,i.isOpenEmbedding.injective ?_⟩
  change i (m x) = i y
  rw [← Scheme.Hom.comp_apply,show m ≫ i = i ≫ Spec.map m.appTop from Scheme.toSpecΓ_naturality m]
  exact e

omit [Fact p.Prime] in
theorem stable_top : fixedPatches (p := p) A n ⊤ := by
  intro i z _
  rfl

def totalMove (g : orbitKernel A b H n) :=
  (onFour A b H n (stable_top (p := p) A n) g).left

variable (d : FirstLevel A p)

theorem translate_enter (U : Box A) (g : orbitKernel A b H n) :
    (onFour A b H n (pre_stable (p := p) A n U.val) g).left ≫ enter A (p^n) U =
      enter A (p^n) U ≫ totalMove A b H n g :=
  deck_natural A b H n _ _ _ _

theorem global_fixed (g : orbitKernel A d.basis H n) :
    totalMove A d.basis H n g ≫ globalForward A d H n = globalForward A d H n := by
  apply total_ext A (p^n)
  intro U
  rw [← Category.assoc,← translate_enter,Category.assoc,forward_restrict,← Category.assoc]
  exact congrArg (fun z => z ≫ boxMap A d H n U) (projection_fixed A d.basis H n
    (pre_stable (p := p) A n U.val) g)

theorem common_rep {U V : Box A} (f : U ⟶ V) (x : upstairs (p := p) A n V)
    (z : upstairs (p := p) A n U)
    (e : (quotientDiagram A d H n).map f (localForward A d H n U z) = localForward A d H n V x) :
    ∃ g : orbitKernel A d.basis H n,
      totalMove A d.basis H n g (enter A (p^n) U z) = enter A (p^n) V x := by
  have a := upstairs_affine A d n V
  have eq : localForward A d H n V (sourceArrow A (p^n) f z) = localForward A d H n V x :=
    (congrArg (fun h => h z) (forward_natural A d H n f)).trans e
  obtain ⟨g,hg⟩ := chart_fibre A d.basis H n (pre_stable (p := p) A n V.val) _ _ eq
  refine ⟨g,?_⟩
  have w := congrArg (fun h => h (sourceArrow A (p^n) f z)) (translate_enter A d.basis H n V g)
  rw [← enter_comp A (p^n) f]
  exact w.symm.trans (congrArg (fun t => enter A (p^n) V t) hg)

theorem global_fibre (x y : totalSpace A) :
    globalForward A d H n x = globalForward A d H n y ↔
      ∃ g : orbitKernel A d.basis H n, totalMove A d.basis H n g x = y := by
  constructor
  · obtain ⟨U,a,rfl⟩ := source_covers A (p^n) x
    obtain ⟨V,b,rfl⟩ := source_covers A (p^n) y
    intro eq
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,forward_restrict,forward_restrict,
      Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at eq
    obtain ⟨W,i,j,t,hi,hj⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
      (quotientDiagram A d H n)).mp eq
    have := upstairs_affine A d n W
    obtain ⟨z,rfl⟩ := projection_onto A d.basis H n (pre_stable (p := p) A n W.val) t
    obtain ⟨g,hg⟩ := common_rep A H n d i a z hi
    obtain ⟨k,hk⟩ := common_rep A H n d j b z hj
    refine ⟨-g+k,?_⟩
    have e : totalMove A d.basis H n g ≫ totalMove A d.basis H n (-g+k) =
        totalMove A d.basis H n k := by
      unfold totalMove
      rw [← Over.comp_left,onFour_add,add_neg_cancel_left]
    rw [← hg,← Scheme.Hom.comp_apply,e,hk]
  · rintro ⟨g,rfl⟩
    exact (congrArg (fun h => h x) (global_fixed A H n d g)).symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
