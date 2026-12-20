/- Ravel Project, various models
Finite adelic Hecke correspondences on equivariant singular cochains.
The normalization is the unaveraged sum of right translates. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiCochains
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorCosets

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory AlgebraicTopology Simplicial
variable {B V : Type} [Group B] (K : Subgroup B) (t : B)

def overlap : Subgroup K := K.comap ((MulAut.conj t⁻¹).toMonoidHom.comp K.subtype)

abbrev Sheets := K ⧸ overlap K t

theorem mem_overlap (k : K) : k ∈ overlap K t ↔ t⁻¹ * k.val * t ∈ K := by
  change t⁻¹ * k.val * (t⁻¹)⁻¹ ∈ K ↔ _
  rw [inv_inv]

theorem sheets_finite [TopologicalSpace B] [IsTopologicalGroup B]
    (compact : IsCompact (K : Set B)) (op : IsOpen (K : Set B)) : Finite (Sheets K t) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  apply Subgroup.quotient_finite_of_isOpen
  have e : (overlap K t : Set K) = (fun k : K => t⁻¹ * k.val * t) ⁻¹' (K : Set B) :=
    Set.ext fun k => mem_overlap K t k
  rw [e]
  exact op.preimage (by fun_prop)

/-- Each summand has a value independent of the representative,
even if the overlap subgroup is not normal. -/
def summand (f : B → V) (fixed : ∀ b, ∀ k ∈ K, f (b*k) = f b)
    (b : B) : Sheets K t → V :=
  fun q => Quotient.liftOn' q (fun k : K => f (b*k.val*t)) (by
    intro x y e
    rw [QuotientGroup.leftRel_eq,mem_overlap] at e
    have h := fixed (b*x.val*t) _ e
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left] using h.symm)

variable [Fintype (Sheets K t)] [AddCommMonoid V]

def sumAt (f : B → V) (fixed : ∀ b, ∀ k ∈ K, f (b*k) = f b) (b : B) :=
  ∑ i, summand K t f fixed b i

theorem sumAt_fixed (f : B → V) (fixed : ∀ b, ∀ k ∈ K, f (b*k) = f b)
    (b k : B) (hk : k ∈ K) : sumAt K t f fixed (b*k) = sumAt K t f fixed b := by
  let e : Equiv.Perm (Sheets K t) := MulAction.toPerm (⟨k,hk⟩ : K)
  unfold sumAt
  conv_rhs => rw [← Equiv.sum_comp e (summand K t f fixed b)]
  apply Finset.sum_congr rfl
  intro i _
  induction i using QuotientGroup.induction_on with
  | _ g =>
    change f (b*k*g.val*t) = f (b*(k*g.val)*t)
    rw [mul_assoc b k g.val]

/-- Evaluate by a supplied transversal, without quotient computations. -/
theorem sumAt_representatives {I : Type} [Fintype I] (reps : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (reps i) : Sheets K t)))
    (f : B → V) (fixed : ∀ b, ∀ k ∈ K, f (b*k) = f b) (b : B) :
    sumAt K t f fixed b = ∑ i, f (b*(reps i).val*t) :=
  (Equiv.sum_comp (Equiv.ofBijective _ full) (summand K t f fixed b)).symm

section Betti
variable {Γ A R W : Type} [Group Γ] [Group A]
    [CommRing R] [AddCommGroup W] [Module R W]
    (α : Γ →* A) (β : Γ →* B) (τ : Γ →* Module.End R W)
    (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]

def onCochains (n : SimplexCategory) :
    Module.End R (cochains α β τ K X n) where
  toFun f := ⟨fun s => sumAt K t (f.val s) (f.property.2 s),by
    constructor
    · intro γ s b
      simp only [sumAt,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      induction i using QuotientGroup.induction_on with
      | _ g =>
        change f.val (α γ • s) (β γ * b * g.val * t) = τ γ (f.val s (b*g.val*t))
        rw [mul_assoc (β γ),mul_assoc (β γ),f.property.1]
    · intro s b k hk; exact sumAt_fixed K t _ (f.property.2 s) b k hk⟩
  map_add' f g := by
    apply Subtype.ext
    funext s b
    simp only [Pi.add_apply,Submodule.coe_add,sumAt,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    induction i using QuotientGroup.induction_on with
    | _ k => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext s b
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,RingHom.id_apply,sumAt,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    induction i using QuotientGroup.induction_on with
    | _ k => rfl

noncomputable def onFaces : geometric α β τ K X ⟶ geometric α β τ K X where
  app n := ModuleCat.ofHom (onCochains K t α β τ X n)
  naturality i j f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

noncomputable def onComplex : complex α β τ K X ⟶ complex α β τ K X :=
  AlternatingCofaceMapComplex.map (onFaces K t α β τ X)

noncomputable def onBetti (d : ℕ) : cohomology α β τ K X d ⟶ cohomology α β τ K X d :=
  HomologicalComplex.homologyMap (onComplex K t α β τ X) d

end Betti
noncomputable section
variable {F R W : Type} [Field F] [NumberField F] [CommRing R] [AddCommGroup W] [Module R W]

def hecke (coeff : Rational F →* Module.End R W) (level : Subgroup (FinitePart F))
    (compact : IsCompact (level : Set (FinitePart F))) (op : IsOpen (level : Set (FinitePart F)))
    (u : FinitePart F) : middleBetti F coeff level ⟶ middleBetti F coeff level := by
  letI : Finite (Sheets level u) := sheets_finite level u compact op
  letI := Fintype.ofFinite (Sheets level u)
  exact onBetti level u (archMap F) (finiteMap F) coeff (Domain F) (3 * Module.finrank ℚ F)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
