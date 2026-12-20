/- Ravel Project, various models
Evaluate the actual homology maps on the component classes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ComponentClasses
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SymplecticRestriction
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory AlgebraicTopology Simplicial
noncomputable section

def readZero (C : CochainComplex (ModuleCat ℂ) ℕ) :
    C.homology 0 ⟶ C.X 0 := C.isoHomologyπ₀.inv ≫ C.iCycles 0

theorem read_zero_injective (C : CochainComplex (ModuleCat ℂ) ℕ) :
    Function.Injective (readZero C).hom := by
  apply (ModuleCat.mono_iff_injective _).mp
  unfold readZero
  infer_instance

theorem read_natural {C D : CochainComplex (ModuleCat ℂ) ℕ} (f : C ⟶ D)
    (z : C.homology 0) :
    (readZero D).hom ((HomologicalComplex.homologyMap f 0).hom z) =
      (f.f 0).hom ((readZero C).hom z) := by
  have h : HomologicalComplex.homologyMap f 0 ≫ readZero D = readZero C ≫ f.f 0 := by
    unfold readZero
    rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc,
      HomologicalComplex.cyclesMap_i,Category.assoc]
  exact congrArg (fun m => ModuleCat.Hom.hom m z) h

variable {Γ A B : Type} [Group Γ] [Group A] [Group B]
    (α : Γ →* A) (β : Γ →* B)
    (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]
    (K : Subgroup B) (χ : B →* ℂ) (rat : ∀ g, χ (β g) = 1) (tr : ∀ k ∈ K, χ k = 1)

theorem read_component :
    (readZero (C0 α β X K)).hom (componentClass α β X K χ rat tr) =
      characterCochain α β X K χ rat tr ⦋0⦌ := by
  let C := C0 α β X K
  let k := C.liftCycles (embedZero α β X K) 1 (by simp) (embedZero_closed α β X K)
  have e : classZero α β X K ≫ readZero C = embedZero α β X K := by
    change (k ≫ C.isoHomologyπ₀.hom) ≫ C.isoHomologyπ₀.inv ≫ C.iCycles 0 = _
    rw [Category.assoc,Iso.hom_inv_id_assoc]
    exact C.liftCycles_i _ _ _ _
  let z : Z0 α β X K := ⟨_,character_closed α β X K χ rat tr⟩
  exact congrArg (fun m => ModuleCat.Hom.hom m z) e

theorem hecke_component (t : B) [Fintype (Sheets K t)] :
    (onBetti K t α β (scalarCoeff Γ) X 0).hom (componentClass α β X K χ rat tr) =
      ((Fintype.card (Sheets K t) : ℂ) * χ t) • componentClass α β X K χ rat tr := by
  apply read_zero_injective (C0 α β X K)
  refine Eq.trans ?_ ((readZero (C0 α β X K)).hom.map_smul ((Fintype.card (Sheets K t) : ℂ) * χ t) (componentClass α β X K χ rat tr)).symm
  have h := read_natural (onComplex K t α β (scalarCoeff Γ) X)
    (componentClass α β X K χ rat tr)
  exact h.trans ((congrArg (onComplex K t α β (scalarCoeff Γ) X |>.f 0).hom
    (read_component α β X K χ rat tr)).trans ((component_hecke α β X K χ rat tr t).trans
      (congrArg (fun z => ((Fintype.card (Sheets K t) : ℂ) * χ t) • z)
        (read_component α β X K χ rat tr).symm)))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory Betti
noncomputable section
variable (K : Subgroup FiniteGL) (χ : FiniteGL →* ℂ)
    (rat : ∀ g, χ (finiteGL g) = 1) (tr : ∀ k ∈ K, χ k = 1)

abbrev line := componentClass archGL finiteGL Space K χ rat tr

def restrictionZero :=
  HomologicalComplex.homologyMap (restrictComplex (scalarCoeff RatGL) K) 0

theorem line_restrict :
    (restrictionZero K).hom (line K χ rat tr) =
      componentClass (archMap ℚ) (finiteMap ℚ) (Domain ℚ) (K.comap forgetFinite)
        (χ.comp forgetFinite) (fun g => rat (forgetRat g)) (fun _ hk => tr _ hk) := by
  apply read_zero_injective (C0 (archMap ℚ) (finiteMap ℚ) (Domain ℚ) (K.comap forgetFinite))
  have e := read_natural (restrictComplex (scalarCoeff RatGL) K) (line K χ rat tr)
  refine e.trans ?_
  exact (congrArg ((restrictComplex (scalarCoeff RatGL) K).f 0).hom
    (read_component archGL finiteGL Space K χ rat tr)).trans
      (read_component (archMap ℚ) (finiteMap ℚ) (Domain ℚ) (K.comap forgetFinite)
        (χ.comp forgetFinite) (fun g => rat (forgetRat g)) (fun _ hk => tr _ hk)).symm

theorem line_restrict_live :
    (restrictionZero K).hom (line K χ rat tr) ≠ 0 := by
  rw [line_restrict]
  exact component_live _ _ _ _ _ _ _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
