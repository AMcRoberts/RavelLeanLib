/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
The quotient of a translation correspondence under diamond removal.
No normality of the translation intersection is required. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open QuotientGroup
variable {I D : Type} [Group I] [Group D]

/-- L is the subgroup of elements remaining in I under translation.
The section gives the compact torus representatives of the deck labels. -/
def adjust (π : I →* D) (s : D → I) (hs : ∀ d, π (s d) = d) (x : I) : π.ker :=
  ⟨x * (s (π x))⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]⟩

def includeCoset (π : I →* D) (L : Subgroup I) :
    (π.ker ⧸ L.subgroupOf π.ker) ↪ (I ⧸ L) where
  toFun := Quotient.map' (fun x : π.ker => x.val) (by
    intro x y
    rw [leftRel_eq,leftRel_eq]
    exact id)
  inj' := Quotient.ind₂' (by
    intro x y h
    apply QuotientGroup.eq.mpr
    change (QuotientGroup.mk x.val : I ⧸ L) = QuotientGroup.mk y.val at h
    exact (QuotientGroup.eq (s := L) (a := x.val) (b := y.val)).mp h)

theorem adjust_eq (π : I →* D) (L : Subgroup I)
    (s : D → I) (hs : ∀ d, π (s d) = d) (inside : ∀ d, s d ∈ L) (x : I) :
    (QuotientGroup.mk (adjust π s hs x).val : I ⧸ L) = QuotientGroup.mk x := by
  rw [QuotientGroup.eq]
  change (x * (s (π x))⁻¹)⁻¹ * x ∈ L
  simpa [mul_assoc] using inside (π x)

/-- The inverse changes the representative, never the coset downstairs. -/
def cosetEquiv (π : I →* D) (L : Subgroup I)
    (s : D → I) (hs : ∀ d, π (s d) = d) (inside : ∀ d, s d ∈ L) :
    (π.ker ⧸ L.subgroupOf π.ker) ≃ (I ⧸ L) where
  toFun := includeCoset π L
  invFun := Quotient.map' (adjust π s hs) (by
    intro x y h
    have e : (QuotientGroup.mk x : I ⧸ L) = QuotientGroup.mk y := Quotient.sound' h
    apply Quotient.exact'
    apply (includeCoset π L).injective
    exact (adjust_eq π L s hs inside x).trans (e.trans (adjust_eq π L s hs inside y).symm))
  left_inv := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      apply (includeCoset π L).injective
      exact adjust_eq π L s hs inside g.val
  right_inv := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ g => exact adjust_eq π L s hs inside g

/-- If conjugation leaves the diagonal label unchanged on the
intersection, it introduces no further condition on the kernel. -/
theorem kernel_intersection (π : I →* D) (L : Subgroup I) (conjugate : L →* I)
    (diag : ∀ x, π (conjugate x) = π x.val) (x : π.ker) :
    (∃ y : L, y.val = x.val ∧ conjugate y ∈ π.ker) ↔ x ∈ L.subgroupOf π.ker := by
  constructor
  · rintro ⟨y,e,_⟩
    exact show x.val ∈ L from e ▸ y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩,rfl,by rw [MonoidHom.mem_ker,diag]; exact x.property⟩

theorem sum_descends (π : I →* D) (L : Subgroup I)
    (s : D → I) (hs : ∀ d, π (s d) = d) (inside : ∀ d, s d ∈ L)
    [Fintype (π.ker ⧸ L.subgroupOf π.ker)] [Fintype (I ⧸ L)]
    {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (aug : A →+ B)
    (up : (π.ker ⧸ L.subgroupOf π.ker) → A) (down : (I ⧸ L) → B)
    (terms : ∀ g : π.ker, aug (up (QuotientGroup.mk g)) = down (QuotientGroup.mk g.val)) :
    aug (∑ i, up i) = ∑ j, down j := by
  rw [map_sum,← Equiv.sum_comp (cosetEquiv π L s hs inside) down]
  apply Finset.sum_congr rfl
  intro i _
  induction i using QuotientGroup.induction_on with
  | _ g => exact terms g
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
