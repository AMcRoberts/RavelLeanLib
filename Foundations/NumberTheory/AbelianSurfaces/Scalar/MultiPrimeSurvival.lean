import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeCarriers

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
open Betti SheetSelection CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival (Thread finite_compatibilist_survival)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (t : ℕ → GroupAt) (n : ℕ)
    {I : Type} [Fintype I] (B : I → Lift t n) (D : ℕ → Datum A bad)

theorem kernel_cut :
    ∃ N, ∀ f ∈ Span t n B, (∀ i : Fin N, eigen t n (D i.val) f (D i.val).value) ↔
      joint D t n f := by
  let L := level t n
  let R (z : Probe) : Lift t n →ₗ[ℂ] ℂ :=
    let eval : Lift t n →ₗ[ℂ] ℂ :=
      (LinearMap.proj z.2).comp ((adelic L).comp (analyticSections L).subtype)
    eval.comp (analyticHecke L (D z.1).op) - (D z.1).target • eval
  have readRow (z : Probe) (f : Lift t n) : R z f =
      adelic L (sectionHecke L (D z.1).op f.val) z.2 -
      (D z.1).target * adelic L f.val z.2 := rfl
  obtain ⟨plan,_,_,_,tests,_⟩ := SheetSelection.complete R B
  let N := plan.toFinset.sup (fun z => z.1.1) + 1
  refine ⟨N,?_⟩
  intro f hf
  constructor
  · intro h k
    have all : ∀ z, R z f = 0 := by
      apply (tests f hf).mp
      intro z hz
      have small : z.1.1 < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Probe × Lift t n => a.1.1)
          (List.mem_toFinset.mpr hz))
      have eq : sectionHecke L (D z.1.1).op f.val = (D z.1.1).target • f.val :=
        congrArg Subtype.val (h ⟨z.1.1,small⟩)
      rw [readRow,eq,map_smul,Pi.smul_apply,smul_eq_mul,sub_self]
    apply adelic_injective
    rw [map_smul]
    funext g
    have e := all (k,g)
    rw [readRow] at e
    exact sub_eq_zero.mp e
  intro h i
  exact Subtype.ext (h i.val)

theorem unique_precision (a : Datum A bad) :
    ∃ r : ℕ, ∀ m ≥ r, ∀ z : Label t n B a,
      PadicInt.toZModPow m z.val = PadicInt.toZModPow m a.value → z.val = a.value := by
  let _ := Fintype.ofFinite (Label t n B a)
  have point (z : Label t n B a) : ∃ k : ℕ,
      PadicInt.toZModPow k z.val = PadicInt.toZModPow k a.value → z.val = a.value := by
    by_cases h : z.val = a.value
    · exact ⟨0,fun _ => h⟩
    obtain ⟨k,hk⟩ := not_forall.mp (mt PadicInt.ext_of_toZModPow.mp h)
    exact ⟨k,fun eq => (hk eq).elim⟩
  choose r hr using point
  refine ⟨Finset.univ.sup r,?_⟩
  intro m hm z eq
  have le := (Finset.le_sup (f := r) (Finset.mem_univ z)).trans hm
  apply hr z
  rw [← PadicInt.cast_toZModPow (r z) m le z.val,eq,PadicInt.cast_toZModPow (r z) m le]

theorem decisive_cut :
    ∃ M : ℕ, ∀ m ≥ M, ∀ z : Level t n B D m, ∀ f ∈ Span t n B,
      (∀ i : Fin m, eigen t n (D i.val) f (z.val i).val) → joint D t n f := by
  obtain ⟨N,control⟩ := kernel_cut t n B D
  choose r hr using fun i : Fin N => unique_precision t n B (D i.val)
  refine ⟨max N (Finset.univ.sup r),?_⟩
  intro m hm z f hf hit
  apply (control f hf).mp
  intro i
  have size := (max_le_iff.mp hm).1
  have prec := (Finset.le_sup (f := r) (Finset.mem_univ i)).trans (max_le_iff.mp hm).2
  have e := hr i m prec (z.val (i.castLE size)) (z.property.2 (i.castLE size))
  rw [← e]
  exact hit (i.castLE size)

#print axioms kernel_cut
#print axioms unique_precision
#print axioms decisive_cut
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
