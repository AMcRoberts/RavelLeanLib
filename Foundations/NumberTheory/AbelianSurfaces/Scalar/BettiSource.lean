/- Ravel Project, various models
Adelization on the parallel two frame bundle and simultaneous
spherical eigenrelations. This module does not assert holomorphy. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSections
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
noncomputable section
variable {F : Type} [Field F] [NumberField F] (K : Subgroup (FinitePart F))
    (t : FinitePart F) [Fintype (Sheets K t)]

def sectionHecke : Module.End ℂ (sections K) where
  toFun f := ⟨fun x => sumAt K t (f.val x) (f.property.2.1 x),by
    refine ⟨?_,?_,?_⟩
    · intro γ a b
      apply Finset.sum_congr rfl
      intro i _
      induction i using QuotientGroup.induction_on with
      | _ g =>
        change f.val (point (archMap F γ*a)) (finiteMap F γ*b*g.val*t) = f.val (point a) (b*g.val*t)
        rw [mul_assoc (finiteMap F γ),mul_assoc (finiteMap F γ),f.property.1]
    · intro x b k h; exact sumAt_fixed K t _ (f.property.2.1 x) b k h
    · intro x y D m h e b
      dsimp only [sumAt]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      induction i using QuotientGroup.induction_on with
      | _ g => exact f.property.2.2 x y D m h e _⟩
  map_add' f g := by
    apply Subtype.ext
    funext x b
    simp only [Pi.add_apply,Submodule.coe_add,sumAt,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    induction i using QuotientGroup.induction_on with
    | _ g => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x b
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,RingHom.id_apply,sumAt,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    induction i using QuotientGroup.induction_on with
    | _ g => rfl

def rightRegular (G : Type) [Group G] : G →* Module.End ℂ (G → ℂ) where
  toFun g := {
    toFun := fun f a => f (a*g)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext; intro f; funext a
    exact congrArg f (mul_one a)
  map_mul' g h := by
    apply LinearMap.ext; intro f; funext a
    exact congrArg f (mul_assoc a g h).symm

theorem section_translation {I : Type} [Fintype I] (rep : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)))
    (f : sections K) :
    adelic K (sectionHecke K t f) =
      ∑ i, rightRegular (Global F) (1,(rep i).val*t) (adelic K f) := by
  funext g
  rw [Finset.sum_apply]
  exact adelic_hecke K f t rep full g

/-- A common simple algebraic quotient of the right translates.
The fixed vector, compact type and every spherical relation all
refer to the same class of the identity. -/
def realizes (f : sections K) (J : Ideal (Operators ℂ (Global F))) : Prop :=
  relations (rightRegular (Global F)) (adelic K f) ≤ J ∧
  IsSimpleModule (Operators ℂ (Global F)) (Constituent J) ∧ J.mkQ 1 ≠ 0 ∧
  (∀ k ∈ K, atom ℂ ((1 : Arch F),k) • J.mkQ 1 = J.mkQ 1) ∧
  (∀ k : Stabilizer F, atom ℂ (k.val,(1 : FinitePart F)) • J.mkQ 1 =
    (algebraMap ℂ (Operators ℂ (Global F)) (weight F k)) • J.mkQ 1) ∧
  ∀ (u : FinitePart F) [Fintype (Sheets K u)] {I : Type} [Fintype I] (rep : I → K),
    Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K u)) →
    ∀ c : ℂ, sectionHecke K u f = c • f →
      (∑ i, atom ℂ ((1 : Arch F),(rep i).val*u)) • J.mkQ 1 =
      (algebraMap ℂ (Operators ℂ (Global F)) c) • J.mkQ 1

theorem section_constituent (f : sections K) (nz : f ≠ 0) :
    ∃ J, realizes K f J := by
  let π := rightRegular (Global F)
  let v := adelic K f
  have live : v ≠ 0 := fun h => nz (adelic_injective K (h.trans (map_zero _).symm))
  obtain ⟨J,le,simple,one⟩ := simple_quotient π v live
  obtain ⟨_,lev,typ⟩ := adelic_laws K f
  refine ⟨J,le,simple,one,?_,?_,?_⟩
  · intro k h
    have eq := operator_relation π v le (atom ℂ ((1 : Arch F),k)) 1 (by
      rw [atom,MonoidAlgebra.lift_of,map_one,Module.End.one_apply]
      exact funext fun g => lev g k h)
    simpa only [one_smul] using eq
  · intro k
    apply operator_relation π v le
    rw [atom,MonoidAlgebra.lift_of,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply,Module.End.one_apply]
    exact funext fun g => typ g k
  · intro u _ I _ rep full c h
    apply eigen_quotient π v le (fun i => ((1 : Arch F),(rep i).val*u)) c
    exact (section_translation K u rep full f).symm.trans (by rw [h,map_smul])

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
