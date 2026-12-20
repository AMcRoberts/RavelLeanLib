/- Ravel Project, various models
Adelic realization of the singular cochain model. One global function
is obtained for each test simplex. Boundary representatives have to
be quotiented out before interpreting cohomological eigenrelations. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiConstituent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory Simplicial
noncomputable section
variable {Γ A B R V : Type} [Group Γ] [Group A] [Group B]
    [Field R] [AddCommGroup V] [Module R V]
    (α : Γ →* A) (β : Γ →* B) (τ : Γ →* Module.End R V)
    (K : Subgroup B) (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]

/-- Rational equivariance, level, and covariance under changing the
archimedean reference frame. No smoothness or growth is imposed. -/
def families (n : SimplexCategory) : Submodule R (Cell X n → A × B → V) where
  carrier := {F | (∀ γ : Γ, ∀ s a b, F s (α γ*a,β γ*b) = τ γ (F s (a,b))) ∧
    (∀ s a b, ∀ k ∈ K, F s (a,b*k) = F s (a,b)) ∧
    ∀ s a u b, F s (a*u,b) = F (u • s) (a,b)}
  zero_mem' := by refine ⟨?_,?_,?_⟩ <;> intros <;> simp
  add_mem' := by
    rintro f g ⟨hf,lf,cf⟩ ⟨hg,lg,cg⟩
    refine ⟨?_,?_,?_⟩
    · intros; simp only [Pi.add_apply,hf,hg,map_add]
    · intro s a b k hk; simp only [Pi.add_apply,lf s a b k hk,lg s a b k hk]
    · intros; simp only [Pi.add_apply,cf,cg]
  smul_mem' := by
    rintro c f ⟨hf,lf,cf⟩
    refine ⟨?_,?_,?_⟩
    · intros; simp only [Pi.smul_apply,hf,map_smul]
    · intro s a b k hk; simp only [Pi.smul_apply,lf s a b k hk]
    · intros; simp only [Pi.smul_apply,cf]

def adelize (n : SimplexCategory) : cochains α β τ K X n ≃ₗ[R] families α β τ K X n where
  toFun f := ⟨fun s g => f.val (g.1 • s) g.2,by
    refine ⟨?_,?_,?_⟩
    · intro γ s a b
      change f.val ((α γ * a) • s) (β γ * b) = τ γ (f.val (a • s) b)
      rw [mul_smul,f.property.1]
    · intro s a b k hk; exact f.property.2 _ _ _ hk
    · intro s a u b
      change f.val ((a*u) • s) b = f.val (a • u • s) b
      rw [mul_smul]⟩
  invFun F := ⟨fun s b => F.val s (1,b),by
    constructor
    · intro γ s b
      change F.val (α γ • s) (1,β γ * b) = τ γ (F.val s (1,b))
      rw [← F.property.2.2,one_mul,← F.property.1,mul_one]
    · intro s b k hk; exact F.property.2.1 s 1 b k hk⟩
  left_inv f := by
    apply Subtype.ext
    funext s b
    change f.val ((1 : A) • s) b = f.val s b
    rw [one_smul]
  right_inv F := by
    apply Subtype.ext
    funext s g
    rcases g with ⟨a,b⟩
    change F.val (a • s) (1,b) = F.val s (a,b)
    rw [← F.property.2.2,one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem face_adelize {m n : SimplexCategory} (i : m ⟶ n)
    (f : cochains α β τ K X m) (s : Cell X n) (g : A × B) :
    (adelize α β τ K X n (pullFace α β τ K X i f)).val s g =
    (adelize α β τ K X m f).val (restrictCell X i s) g := rfl

theorem hecke_adelize (n : SimplexCategory) (x : cochains α β τ K X n)
    (t : B) [Fintype (Sheets K t)] {I : Type} [Fintype I] (rep : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)))
    (s : Cell X n) (a : A) (b : B) :
    (adelize α β τ K X n (onCochains K t α β τ X n x)).val s (a,b) =
      ∑ i, (adelize α β τ K X n x).val s (a,b*(rep i).val*t) :=
  sumAt_representatives K t rep full _ (x.property.2 (a • s)) b

/-- The genuine rational left quotient for trivial coefficients. -/
def diagonal : Γ →* A × B := α.prod β

def scalarFunction {n : SimplexCategory} (R : Type) [Field R]
    (x : cochains α β (1 : Γ →* Module.End R R) K X n) (s : Cell X n) :
    (A × B) ⧸ (diagonal α β).range → R :=
  fun q => Quotient.liftOn' q
    (fun g => (adelize α β _ K X n x).val s g⁻¹) (by
      intro g h rel
      rw [QuotientGroup.leftRel_eq] at rel
      obtain ⟨γ,hγ⟩ := rel
      have e : h⁻¹ = diagonal α β γ⁻¹ * g⁻¹ := by
        rw [map_inv,hγ,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
      rw [e]
      exact ((adelize α β _ K X n x).property.1 γ⁻¹ s (g⁻¹).1 (g⁻¹).2).symm)

theorem scalarFunction_read {n : SimplexCategory} (R : Type) [Field R]
    (x : cochains α β (1 : Γ →* Module.End R R) K X n)
    (s : Cell X n) (g : A × B) :
    scalarFunction α β K X R x s (QuotientGroup.mk g⁻¹) =
      (adelize α β _ K X n x).val s g := by
  change (adelize α β _ K X n x).val s (g⁻¹)⁻¹ = _
  rw [inv_inv]

theorem scalarFunction_detects {n : SimplexCategory} (R : Type) [Field R]
    (x : cochains α β (1 : Γ →* Module.End R R) K X n) (nz : x ≠ 0) :
    ∃ s q, scalarFunction α β K X R x s q ≠ 0 := by
  by_contra! h
  apply nz
  apply (adelize α β _ K X n).injective
  rw [map_zero]
  apply Subtype.ext
  funext s g
  exact (scalarFunction_read α β K X R x s g).symm.trans (h s _)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
