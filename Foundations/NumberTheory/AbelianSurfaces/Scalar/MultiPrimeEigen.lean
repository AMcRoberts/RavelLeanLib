import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeAction

/-! Act at the level of the translated sections themselves. The finite
tests yield a simultaneous projection and a reconstruction of everything
it removes, on the same indexed translates. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti ArithmeticDiagram CategoryTheory AlgebraicGeometry SheetSelection
open Foundations.Logic.Survival (Thread)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (r : Probe → V →ₗ[ℂ] ℂ)

def corrections : List (Probe × V) → List (Probe × V)
  | [] => []
  | (a,v)::l => (a,run r l v)::corrections l

theorem correction_sum (x : V) (l : List (Probe × V)) :
    run r l x + ((corrections r l).map (fun z => r z.1 x • z.2)).sum = x := by
  induction l with
  | nil => exact add_zero x
  | cons z l ih =>
    obtain ⟨a,v⟩ := z
    rw [run_cons,map_sub,map_smul,corrections,List.map_cons,List.sum_cons,
      ← add_assoc,sub_add_cancel]
    exact ih
end

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad) (t : ℕ → GroupAt) (n : ℕ)

abbrev Lift := ↥(analyticSections (level t n))
def translated (x : Paths t n) : Lift t n := thetaTranslate (move t n) x

def actionRow (b : Thread (cut D t)) (z : Probe) : Lift t n →ₗ[ℂ] ℂ :=
  let L := level t n
  let eval : Lift t n →ₗ[ℂ] ℂ :=
    (LinearMap.proj z.2).comp ((adelic L).comp (analyticSections L).subtype)
  eval.comp (analyticHecke L (D z.1).op) -
    Surface.complexRead (D z.1).p.val (read D b z.1) • eval

def joint (f : Lift t n) : Prop :=
  ∀ k, sectionHecke (level t n) (D k).op f.val = (D k).target • f.val

theorem action_eq (b : Thread (cut D t)) (z : Probe) (f : Lift t n) :
    actionRow D t n b z f =
      adelic (level t n) (sectionHecke (level t n) (D z.1).op f.val) z.2 -
        (D z.1).target * adelic (level t n) f.val z.2 := by
  unfold actionRow
  rw [read_eq]
  rfl

theorem joint_eq (b : Thread (cut D t)) (f : Lift t n) :
    (∀ z, actionRow D t n b z f = 0) ↔ joint D t n f := by
  constructor
  · intro ok k
    apply adelic_injective
    rw [map_smul]
    funext g
    have e := ok (k,g)
    rw [action_eq] at e
    exact sub_eq_zero.mp e
  intro ok z
  rw [action_eq,ok,map_smul,Pi.smul_apply,smul_eq_mul,sub_self]

theorem translated_projection (b : Thread (cut D t)) :
    let B := translated t n
    let R := actionRow D t n b
    ∃ plan : List (Probe × Lift t n), plan.length ≤ Fintype.card (Paths t n) ∧
      (∀ f ∈ space B, (∀ z ∈ plan, R z.1 f = 0) ↔ joint D t n f) ∧
      (∀ f ∈ space B, run R plan f ∈ space B ∧ joint D t n (run R plan f) ∧
        run R plan f + ((corrections R plan).map (fun z => R z.1 f • z.2)).sum = f) ∧
      ((∃ x : Paths t n, let f := run R plan (B x)
        adelic (level t n) f.val ≠ 0 ∧ (∃ J, realizes (level t n) f.val J) ∧
        joint D t n f ∧ ∃ c : Paths t n → ℂ, f = ∑ y, c y • B y) ∨
       (∀ f ∈ space B, ((corrections R plan).map (fun z => R z.1 f • z.2)).sum = f)) := by
  intro B R
  obtain ⟨plan,size,_,candidates,tests,split⟩ := SheetSelection.complete R B
  have inside (x) : run R plan (B x) ∈ space B :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mpr (candidates x).1
  have image (f) (hf : f ∈ space B) : run R plan f ∈ space B ∧ joint D t n (run R plan f) := by
    have stays : space B ≤ (space B).comap (run R plan) :=
      Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact inside x)
    refine ⟨stays hf,(joint_eq D t n b _).mp ?_⟩
    intro z
    have sub : space B ≤ LinearMap.ker ((R z).comp (run R plan)) :=
      Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact (candidates x).2 z)
    exact sub hf
  refine ⟨plan,size,fun f hf => (tests f hf).trans (joint_eq D t n b f),fun f hf =>
    ⟨(image f hf).1,(image f hf).2,correction_sum R f plan⟩,?_⟩
  rcases split with ⟨x,nz⟩|miss
  · left
    refine ⟨x,?_⟩
    intro f
    have live : f.val ≠ 0 := fun zero => nz (Subtype.ext zero)
    obtain ⟨c,eq⟩ := (candidates x).1
    exact ⟨fun zero => live (adelic_injective _ (zero.trans (map_zero _).symm)),
      section_constituent _ _ live,(image _ (Submodule.subset_span (Set.mem_range_self x))).2,
      c,eq.symm⟩
  right
  intro f hf
  have zero : run R plan f = 0 := by
    by_contra nz
    obtain ⟨z,hz,ne⟩ := miss _ (image f hf).1 nz
    exact ne ((tests _ (image f hf).1).mpr ((joint_eq D t n b _).mpr (image f hf).2) z hz)
  have e := correction_sum R f plan
  rwa [zero,zero_add] at e

#print axioms correction_sum
#print axioms joint_eq
#print axioms translated_projection
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
