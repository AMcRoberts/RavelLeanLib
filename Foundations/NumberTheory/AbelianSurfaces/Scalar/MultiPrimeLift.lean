import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSelection

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti ArithmeticDiagram CategoryTheory AlgebraicGeometry FiniteSurvivalModularity
open SheetSelection
open Foundations.Logic.Survival (Thread)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (C : ℕ → Chart A) (bad : Finset (Surface.Place ℚ))

/-- On a fixed finite population a single finite prefix decides all the
equations at all places in all charts, simultaneously on the entire span.
Every path admits this test, including any prescribed finite prefix. -/
theorem joint_lift (t : ℕ → GroupAt) (n : ℕ) (x : Paths t n) :
    let D := schedule C bad
    let B := evaluate t n
    ∃ b : Thread (cut D t), (b.val n).1 = x ∧
    ∃ (N : ℕ) (plan : List (Probe × Source)),
      plan.length ≤ Fintype.card (Word n) ∧
      (∀ z ∈ plan, z.1.1 < N ∧ z.2 ∈ space B ∧ observed D b z.1 z.2 = 1) ∧
      (∀ f ∈ space B, (∀ k < N, matchesAt (D k) f) ↔ fullMatch C bad f) ∧
      (∀ j, (∃ c : Word n → ℂ, ∑ k, c k • B k = run (observed D b) plan (B j)) ∧
        fullMatch C bad (run (observed D b) plan (B j))) ∧
      ((∃ c : Word n → ℂ, let f := ∑ j, c j • B j
        adelic principalFour f.val ≠ 0 ∧ (∃ J, realizes principalFour f.val J) ∧
        fullMatch C bad f ∧
        adelic principalFour f.val = ∑ y : Paths t n, c (chosen t n y) •
          adelic (level t n) (thetaTranslate (move t n) y).val) ∨
       (∀ f ∈ space B, f ≠ 0 → ∃ z ∈ plan, observed D b z.1 f ≠ 0)) := by
  intro D B
  obtain ⟨b,hb⟩ := (joint_survival D t).2.2.1 n (record D t x)
  refine ⟨b,congrArg Prod.fst hb,?_⟩
  rw [observed_eq]
  obtain ⟨plan,size,pivots,candidates,tests,split⟩ := SheetSelection.complete (row D) B
  let N := plan.toFinset.sup (fun z => z.1.1) + 1
  have small (z) (hz : z ∈ plan) : z.1.1 < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Probe × Source => a.1.1)
      (List.mem_toFinset.mpr hz))
  have good (j) := (schedule_match C bad _).mp (candidates j).2
  refine ⟨N,plan,size,fun z hz => ⟨small z hz,pivots z hz⟩,?_,
    fun j => ⟨(candidates j).1,good j⟩,?_⟩
  · intro f hf
    rw [← schedule_match]
    constructor
    · intro h
      apply (tests f hf).mp
      intro z hz
      have eq := h z.1.1 (small z hz)
      rw [row_value,show sectionHecke principalFour (D z.1.1).op f.val = _ from eq,
        map_smul,Pi.smul_apply,smul_eq_mul,sub_self]
    intro h k _
    exact (all_rows D f).mp h k
  rcases split with ⟨j,nz⟩|absent
  · obtain ⟨c,hc⟩ := (candidates j).1
    left
    refine ⟨c,?_⟩
    intro f
    have same : f = run (row D) plan (B j) := hc
    have live : f.val ≠ 0 := fun zero => nz (same.symm.trans (Subtype.ext zero))
    exact ⟨fun zero => live (adelic_injective _ (zero.trans (map_zero _).symm)),
      section_constituent _ _ live,same.symm ▸ good j,weighted t n c⟩
  exact Or.inr absent

#print axioms joint_lift
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
