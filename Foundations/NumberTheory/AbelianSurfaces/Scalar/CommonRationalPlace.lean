/- Ravel Project, various models
One rational element simultaneously below every place in a fibre.
No assertion of good reduction or unramifiedness enters this identity. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RationalFrobenius

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open NumberField Matrix Betti
open scoped Pointwise
noncomputable section
variable (F : Type) [Field F] [NumberField F] [Algebra F Closure]
local instance : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance : IsScalarTower (𝓞 F) F Closure := IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] absoluteGalois aboveFraction overIntegers
local instance integersRat : MulSemiringAction Galois (IntegersAbove F) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ Closure (IntegersAbove F)
local instance integerRatComm : SMulCommClass Galois ℤ (IntegersAbove F) :=
  ⟨fun g a b => map_zsmul (galRestrict ℤ ℚ Closure (IntegersAbove F) g) a b⟩

theorem move_prime (P : Ideal ℤ) (Q Q' : Ideal (IntegersAbove F))
    [Q.IsMaximal] [Q'.IsMaximal] [Q.LiesOver P] [Q'.LiesOver P]
    (σ : Galois) (hs : residueAction F Q σ (Nat.card (ℤ ⧸ P))) :
    ∃ u : Galois, residueAction F Q' (u*σ*u⁻¹) (Nat.card (ℤ ⧸ P)) := by
  let : TopologicalSpace (IntegersAbove F) := ⊥
  have : DiscreteTopology (IntegersAbove F) := ⟨rfl⟩
  have : ContinuousSMul Galois (IntegersAbove F) := by
    apply (continuousSMul_iff_stabilizer_isOpen (M := Galois) (X := IntegersAbove F)).mpr
    intro x
    have e : MulAction.stabilizer Galois x = MulAction.stabilizer Galois x.val := by
      ext t
      change moveInt F t x = x ↔ t x.val = x.val
      rw [Subtype.ext_iff,move_val]
    rw [e]
    exact stabilizer_isOpen_of_isIntegral _
  have : Algebra.IsInvariant ℤ (IntegersAbove F) Galois :=
    Frobenius.fixed_integral ℤ ℚ Closure (IntegersAbove F)
  obtain ⟨u,hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := ℤ) (G := Galois) Q Q' ((Ideal.over_def Q P).symm.trans (Ideal.over_def Q' P))
  have law : IsArithFrobAt ℤ σ Q := by
    intro x
    rw [← Ideal.over_def Q P]
    exact Ideal.Quotient.eq.mp ((hs x).trans (map_pow _ _ _).symm)
  have e := IsArithFrobAt.conj law u
  rw [← hu] at e
  refine ⟨u,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq,Ideal.over_def Q' P]
  exact e x

theorem below_all (v : Place F) :
    ∃ (P : Ideal (IntegersAbove F)) (σ : Galois),
      P.IsMaximal ∧ P.LiesOver v.val ∧ residueAction F P σ⁻¹ (rationalNorm F v) ∧
      ∀ (w : Place F), below F w = below F v → ∀ g : Galois, IsArithmetic F w g⁻¹ →
        ∃ (Q : Ideal (IntegersAbove F)) (u i : Galois) (f : ℕ),
          Q.IsMaximal ∧ Q.LiesOver w.val ∧ 0 < f ∧ cardinal F w = rationalNorm F v ^ f ∧
          inertiaAt F Q i ∧ g = (u*σ^f*u⁻¹)*i := by
  obtain ⟨P,mp,lp⟩ := above_prime F v
  obtain ⟨σ,hs⟩ := rational_at F v P
  refine ⟨P,σ⁻¹,mp,lp,by rwa [inv_inv],?_⟩
  intro w hw g hg
  obtain ⟨_,Q,mq,lq,act⟩ := hg
  have : P.LiesOver (below F v) := Ideal.LiesOver.trans P v.val _
  have : Q.LiesOver (below F v) := by rw [← hw]; exact Ideal.LiesOver.trans Q w.val _
  obtain ⟨u,h⟩ := move_prime F (below F v) P Q σ hs
  obtain ⟨f,hf,e⟩ := residue_degree F w
  have en : rationalNorm F w = rationalNorm F v :=
    congrArg (fun I : Ideal ℤ => Nat.card (ℤ ⧸ I)) hw
  rw [en] at e
  have pow := power_action F Q _ _ h f
  refine ⟨Q,u,(u*σ*u⁻¹)^f*g,f,mq,lq,hf,e,?_,?_⟩
  · intro x
    obtain ⟨y,hy,hm⟩ := act (moveInt F g x)
    have eq : y = x := by
      apply Subtype.ext
      rw [hy,move_val]
      exact g.symm_apply_apply _
    rw [eq,e,← Ideal.Quotient.eq,map_pow] at hm
    rw [← Ideal.Quotient.eq,move_mul,pow]
    exact hm.symm
  · rw [inv_pow,conj_pow]
    group

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
