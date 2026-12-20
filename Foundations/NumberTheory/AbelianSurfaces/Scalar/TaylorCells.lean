/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
Termwise trivial diamond quotient for a finite family of attaching
maps, allowing distinct cell types in successive degrees. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeckSpecialization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open OldCharacters
variable {H R I J L : Type} [Group H] [Fintype H] [CommRing R]

/-- The summand indexed by d reads the endpoint at sheet g*d.
Each labelled incidence can be rectangular and can include coefficients. -/
def lifted (A : H → (I → R) →ₗ[R] (J → R)) :
    (H → I → R) →ₗ[R] (H → J → R) where
  toFun v g := ∑ d, A d (v (g*d))
  map_add' v w := by funext g; simp [Finset.sum_add_distrib]
  map_smul' r v := by funext g; simp [Finset.smul_sum]

def below (A : H → (I → R) →ₗ[R] (J → R)) := ∑ d, A d

theorem lift_equivariant (A : H → (I → R) →ₗ[R] (J → R)) (g : H) (v : H → I → R) :
    lifted A (regular H R I g v) = regular H R J g (lifted A v) := by
  funext t
  change (∑ d, A d (v (g⁻¹*(t*d)))) = ∑ d, A d (v (g⁻¹*t*d))
  simp only [mul_assoc]

theorem augment (A : H → (I → R) →ₗ[R] (J → R)) (v : H → I → R) :
    evaluateDeck 1 (lifted A v) = below A (evaluateDeck 1 v) := by
  simp only [evaluateDeck,LinearMap.coe_mk,AddHom.coe_mk,MonoidHom.one_apply,one_smul,
    lifted,below,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Equiv.sum_comp (Equiv.mulRight d) (fun g => A d (v g))

/-- Obtained by evaluating the augmented map on the base sheet.
This proves the formula on the quotient represented by deckEquiv. -/
theorem quotient_formula [DecidableEq H] (A : H → (I → R) →ₗ[R] (J → R))
    (x : (H → I → R) ⧸ relations (regular H R I) 1) :
    deckEquiv 1 ((relations (regular H R J) 1).mkQ
      (lifted A (baseCell H (deckEquiv 1 x)))) = below A (deckEquiv 1 x) := by
  change evaluateDeck 1 (lifted A (baseCell H (deckEquiv 1 x))) = _
  rw [augment,eval_base]

theorem descend_relation [DecidableEq H]
    (A : H → (I → R) →ₗ[R] (J → R)) (B : H → (J → R) →ₗ[R] (L → R))
    (C : H → (I → R) →ₗ[R] (L → R))
    (eq : ∀ v, lifted B (lifted A v) = lifted C v) :
    (below B).comp (below A) = below C := by
  apply LinearMap.ext
  intro x
  have e := congrArg (evaluateDeck 1) (eq (baseCell H x))
  rw [augment,augment,augment,eval_base] at e
  exact e

theorem descend_chain [DecidableEq H]
    (A : H → (I → R) →ₗ[R] (J → R)) (B : H → (J → R) →ₗ[R] (L → R))
    (chain : ∀ v, lifted B (lifted A v) = 0) :
    (below B).comp (below A) = 0 := by
  apply LinearMap.ext
  intro x
  have e := congrArg (evaluateDeck 1) (chain (baseCell H x))
  rw [augment,augment,eval_base,map_zero] at e
  exact e

theorem descend_square [DecidableEq H]
    (A : H → (I → R) →ₗ[R] (J → R)) (B : H → (J → R) →ₗ[R] (L → R))
    {U : Type} (C : H → (I → R) →ₗ[R] (U → R)) (D : H → (U → R) →ₗ[R] (L → R))
    (sq : ∀ v, lifted B (lifted A v) = lifted D (lifted C v)) :
    (below B).comp (below A) = (below D).comp (below C) := by
  apply LinearMap.ext
  intro x
  have e := congrArg (evaluateDeck 1) (sq (baseCell H x))
  rw [augment,augment,augment,augment,eval_base] at e
  exact e

/-- Augmentation on an ordinary summand is still onto the corresponding
summand downstairs, even when the group order is not a unit. -/
theorem projected_image [DecidableEq H] (P : H → Module.End R (I → R)) :
    (LinearMap.range (lifted P)).map (evaluateDeck 1) = LinearMap.range (below P) := by
  ext x
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,(augment P v).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,⟨baseCell H v,rfl⟩,by rw [augment,eval_base]⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
