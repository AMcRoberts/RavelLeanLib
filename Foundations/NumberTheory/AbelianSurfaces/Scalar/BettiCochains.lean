/- Ravel Project, various models
Equivariant singular cochains on the symmetric domain with finite adelic
labels. The level is imposed on the labels and the rational group also
acts on the coefficient system. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiDomain

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory AlgebraicTopology Simplicial
noncomputable section

variable {Γ A B X R V : Type} [Group Γ] [Group A] [Group B] [TopologicalSpace X]
    [MulAction A X] [ContinuousConstSMul A X]
    [CommRing R] [AddCommGroup V] [Module R V]

abbrev Cell (X : Type) [TopologicalSpace X] (n : SimplexCategory) :=
  C(SimplexCategory.toTop₀.obj n, X)

variable (α : Γ →* A) (β : Γ →* B) (τ : Γ →* Module.End R V) (K : Subgroup B)

def cochains (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]
    (n : SimplexCategory) : Submodule R (Cell X n → B → V) where
  carrier := {f | (∀ γ : Γ, ∀ s b, f (α γ • s) (β γ * b) = τ γ (f s b)) ∧
    ∀ s b, ∀ k ∈ K, f s (b*k) = f s b}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    rintro f g ⟨hf,lf⟩ ⟨hg,lg⟩
    constructor
    · intro γ s b; simp only [Pi.add_apply,hf,hg,map_add]
    · intro s b k hk; simp only [Pi.add_apply,lf s b k hk,lg s b k hk]
  smul_mem' := by
    rintro c f ⟨hf,lf⟩
    constructor
    · intro γ s b; simp only [Pi.smul_apply,hf,map_smul]
    · intro s b k hk; simp only [Pi.smul_apply,lf s b k hk]

variable (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]

def restrictCell {m n : SimplexCategory} (i : m ⟶ n) (s : Cell X n) : Cell X m :=
  s.comp (SimplexCategory.toTop₀.map i).hom

def pullFace {m n : SimplexCategory} (i : m ⟶ n) :
    cochains α β τ K X m →ₗ[R] cochains α β τ K X n where
  toFun f := ⟨fun s => f.val (restrictCell X i s),by
    constructor
    · intro γ s b; exact f.property.1 γ (restrictCell X i s) b
    · intro s b k h; exact f.property.2 _ b k h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def geometric : CosimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (cochains α β τ K X n)
  map i := ModuleCat.ofHom (pullFace α β τ K X i)
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext s b
    change f.val (restrictCell X (𝟙 n) s) b = f.val s b
    rw [restrictCell,SimplexCategory.toTop₀.map_id]
    rfl
  map_comp i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext s b
    change f.val (restrictCell X (i ≫ j) s) b =
      f.val (restrictCell X i (restrictCell X j s)) b
    rw [restrictCell,SimplexCategory.toTop₀.map_comp]
    rfl

def complex : CochainComplex (ModuleCat.{0} R) ℕ :=
  AlternatingCofaceMapComplex.obj (geometric α β τ K X)

def cohomology (n : ℕ) : ModuleCat.{0} R := (complex α β τ K X).homology n

theorem boundary_squared (i : ℕ) :
    (complex α β τ K X).d i (i+1) ≫ (complex α β τ K X).d (i+1) (i+2) = 0 :=
  (complex α β τ K X).d_comp_d _ _ _

/-- Actual infinite and finite adelic factors. For a totally real F the
archimedean space is the product of the signed Siegel domains. -/
def arithmeticComplex (F : Type) [Field F] [NumberField F]
    (coeff : Rational F →* Module.End R V) (level : Subgroup (FinitePart F)) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  complex (archMap F) (finiteMap F) coeff level (Domain F)

def middleBetti (F : Type) [Field F] [NumberField F]
    (coeff : Rational F →* Module.End R V) (level : Subgroup (FinitePart F)) :
    ModuleCat.{0} R :=
  (arithmeticComplex F coeff level).homology (3 * Module.finrank ℚ F)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
