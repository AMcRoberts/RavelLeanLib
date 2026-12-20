/- Ravel Project, various models
Explicit degree-zero Betti classes, with raw Hecke normalization.
Degree zero is used here to test nonvanishing without a supplied class. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiCharacter
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory AlgebraicTopology Simplicial
noncomputable section
variable {Γ A B : Type} [Group Γ] [Group A] [Group B]
    (α : Γ →* A) (β : Γ →* B)
    (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]
    (K : Subgroup B) (χ : B →* ℂ) (rat : ∀ g, χ (β g) = 1) (tr : ∀ k ∈ K, χ k = 1)

abbrev scalarCoeff (Γ : Type) [Group Γ] : Γ →* Module.End ℂ ℂ := 1

def characterCochain (rat : ∀ g, χ (β g) = 1) (tr : ∀ k ∈ K, χ k = 1) (n : SimplexCategory) :
    cochains α β (scalarCoeff Γ) K X n :=
  ⟨fun _ b => χ b,by
    constructor
    · intro g s b; dsimp only; rw [map_mul,rat,one_mul]; rfl
    · intro s b k hk; dsimp only; rw [map_mul,tr k hk,mul_one]⟩

theorem character_closed :
    differential α β (scalarCoeff Γ) X K 0 (characterCochain α β X K χ rat tr ⦋0⦌) = 0 := by
  let C := geometric α β (scalarCoeff Γ) K X
  have e : AlternatingCofaceMapComplex.objD C 0 =
      C.δ (0 : Fin 2) - C.δ (1 : Fin 2) := by
    simp [AlternatingCofaceMapComplex.objD,Fin.sum_univ_two,sub_eq_add_neg]
  change (AlternatingCofaceMapComplex.objD C 0).hom _ = _
  rw [e,ModuleCat.hom_sub]
  exact sub_self ((C.δ (0:Fin 2)).hom (characterCochain α β X K χ rat tr ⦋0⦌))

def Z0 := LinearMap.ker (differential α β (scalarCoeff Γ) X K 0)
abbrev C0 := complex α β (scalarCoeff Γ) K X

def embedZero : ModuleCat.of ℂ (Z0 α β X K) ⟶ (C0 α β X K).X 0 :=
  ModuleCat.ofHom (Z0 α β X K).subtype

theorem embedZero_closed : embedZero α β X K ≫ (C0 α β X K).d 0 1 = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext
  intro x
  exact x.property

def classZero : ModuleCat.of ℂ (Z0 α β X K) ⟶ cohomology α β (scalarCoeff Γ) K X 0 :=
  (C0 α β X K).liftCycles (embedZero α β X K) 1 (by simp) (embedZero_closed α β X K) ≫
    (C0 α β X K).homologyπ 0

theorem classZero_inj : Function.Injective (classZero α β X K).hom := by
  let c := C0 α β X K
  let r := c.isoHomologyπ₀.inv ≫ c.iCycles 0
  have e : classZero α β X K ≫ r = embedZero α β X K := by
    let k := c.liftCycles (embedZero α β X K) 1 (by simp) (embedZero_closed α β X K)
    change (k ≫ c.isoHomologyπ₀.hom) ≫ c.isoHomologyπ₀.inv ≫ c.iCycles 0 = _
    rw [Category.assoc,Iso.hom_inv_id_assoc]
    exact c.liftCycles_i _ _ _ _
  intro x y h
  have a := congrArg r.hom h
  change (classZero α β X K ≫ r).hom x = (classZero α β X K ≫ r).hom y at a
  rw [e] at a
  exact Subtype.ext a

def componentClass (rat : ∀ g, χ (β g) = 1) (tr : ∀ k ∈ K, χ k = 1) :
    cohomology α β (scalarCoeff Γ) K X 0 :=
  (classZero α β X K).hom ⟨characterCochain α β X K χ rat tr _,character_closed α β X K χ rat tr⟩

theorem component_live [Nonempty X] : componentClass α β X K χ rat tr ≠ 0 := by
  classical
  intro h
  unfold componentClass at h
  rw [← map_zero (classZero α β X K).hom] at h
  have zero := classZero_inj α β X K h
  let cell : Cell X ⦋0⦌ := ContinuousMap.const _ (Classical.arbitrary X)
  have a := congrArg (fun z : Z0 α β X K => z.val.val cell 1) zero
  exact one_ne_zero ((map_one χ).symm.trans a)

theorem component_hecke (t : B) [Fintype (Sheets K t)] :
    onCochains K t α β (scalarCoeff Γ) X ⦋0⦌ (characterCochain α β X K χ rat tr _) =
      ((Fintype.card (Sheets K t) : ℂ) * χ t) • characterCochain α β X K χ rat tr _ := by
  apply Subtype.ext; funext s b
  change sumAt K t (fun x => χ x) _ b = _ * χ b
  unfold sumAt
  have e (i : Sheets K t) :
      summand K t (fun x => χ x) ((characterCochain α β X K χ rat tr ⦋0⦌).property.2 s) b i =
        χ b * χ t := by
    induction i using QuotientGroup.induction_on with
    | _ k =>
      change χ (b*k.val*t) = _
      rw [map_mul,map_mul,tr _ k.property,mul_one]
  simp_rw [e]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
