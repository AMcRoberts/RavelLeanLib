import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeReadings

/-! Simultaneous Hecke equations on the section of a common sheet history.
The test at position i uses its own coefficient prime, place and generator.
The equations act on the section at the source level, before splitting
its evaluation into the translated summands. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti ArithmeticDiagram CategoryTheory AlgebraicGeometry FiniteSurvivalModularity
open SheetSelection
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets

theorem weighted (t : ℕ → GroupAt) (n : ℕ) (c : Word n → ℂ) :
    adelic principalFour (∑ w, c w • evaluate t n w : Source).val =
      ∑ x : Paths t n, c (chosen t n x) •
        adelic (level t n) (thetaTranslate (move t n) x).val := by
  have val : (∑ w, c w • evaluate t n w : Source).val =
      ∑ w, c w • (evaluate t n w).val := by simp
  rw [val,map_sum]
  simp_rw [map_smul,(simultaneous t n).2.2.2.2,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [smul_ite]

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {bad : Finset (Surface.Place ℚ)}

structure Chart (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] where
  p : Nat.Primes
  basis : Module.Basis Index ℤ_[p.val] (Surface.Integral A p.val)

def Chart.atPlace (C : Chart A) (v : Surface.Away ℚ C.p.val bad) (j : Fin 3) :
    Datum A bad := ⟨C.p,C.basis,v,j⟩

def Chart.datum (c : Chart A) (bad : Finset (Surface.Place ℚ)) (m : ℕ) : Datum A bad :=
  let a := (awayEnum ℚ c.p.val bad m).getD
    ((ThetaTest.good_place c.p.val bad 0).choose,0)
  c.atPlace a.1 a.2

def schedule (C : ℕ → Chart A) (bad : Finset (Surface.Place ℚ)) (k : ℕ) : Datum A bad :=
  (C k.unpair.1).datum bad k.unpair.2

theorem covers (C : ℕ → Chart A) (i : ℕ) (v : Surface.Away ℚ (C i).p.val bad)
    (j : Fin 3) : ∃ k, schedule C bad k = (C i).atPlace v j := by
  obtain ⟨m,hm⟩ := awayEnum_surjective ℚ (C i).p.val bad (some (v,j))
  refine ⟨Nat.pair i m,?_⟩
  rw [schedule,Nat.unpair_pair]
  change (C i).datum bad m = _
  rw [Chart.datum,hm]
  rfl

variable (D : ℕ → Datum A bad)
abbrev Probe := ℕ × Global ℚ

def row (a : Probe) : Source →ₗ[ℂ] ℂ :=
  let read : Source →ₗ[ℂ] ℂ :=
    (LinearMap.proj a.2).comp ((adelic principalFour).comp (analyticSections principalFour).subtype)
  read.comp (analyticHecke principalFour (D a.1).op) - (D a.1).target • read

def matchesAt (a : Datum A bad) (f : Source) : Prop :=
  sectionHecke principalFour a.op f.val = a.target • f.val

theorem row_value (a : Probe) (f : Source) :
    row D a f =
      adelic principalFour (sectionHecke principalFour (D a.1).op f.val) a.2 -
        (D a.1).target * adelic principalFour f.val a.2 := rfl

theorem all_rows (f : Source) :
    (∀ a, row D a f = 0) ↔ ∀ i, matchesAt (D i) f := by
  constructor
  · intro ok i
    unfold matchesAt
    apply adelic_injective
    rw [map_smul]
    funext g
    have e := ok (i,g)
    rw [row_value] at e
    exact sub_eq_zero.mp e
  intro ok a
  rw [row_value,show sectionHecke principalFour (D a.1).op f.val = _ from ok a.1,
    map_smul,Pi.smul_apply,smul_eq_mul,sub_self]

theorem row_sheets (n : ℕ) (c : Word n → ℂ) (a : Probe) :
    let t := ops D
    let F := fun x : Paths t n => adelic (level t n) (thetaTranslate (move t n) x).val
    row D a (∑ w, c w • evaluate t n w) =
      ∑ x : Paths t n, c (chosen t n x) *
        ((∑ j : Cosets (D a.1).op, F x (a.2 * (1,ThetaTest.moves (D a.1).op j))) -
          (D a.1).target * F x a.2) := by
  intro t F
  let f : Source := ∑ w, c w • evaluate t n w
  change adelic principalFour (analyticHecke principalFour (D a.1).op f).val a.2 -
    (D a.1).target * adelic principalFour f.val a.2 = _
  rw [step_sum]
  unfold f
  rw [weighted]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_sub,Finset.mul_sum,mul_left_comm (D a.1).target]

open Foundations.Logic.Survival (Thread)

variable {t : ℕ → GroupAt}

def read (b : Thread (cut D t)) (i : ℕ) : ℤ_[(D i).p.val] := (recover D t b i).choose

theorem read_eq (b : Thread (cut D t)) (i : ℕ) : read D b i = (D i).value := by
  apply (recover D t b i).unique (recover D t b i).choose_spec.1
  exact ⟨fun n hi => ((joint_survival D t).2.2.2 b n ⟨i,hi⟩).symm,(D i).readback⟩

def observed (b : Thread (cut D t)) (a : Probe) : Source →ₗ[ℂ] ℂ :=
  let eval : Source →ₗ[ℂ] ℂ :=
    (LinearMap.proj a.2).comp ((adelic principalFour).comp (analyticSections principalFour).subtype)
  eval.comp (analyticHecke principalFour (D a.1).op) -
    Surface.complexRead (D a.1).p.val (read D b a.1) • eval

theorem observed_eq (b : Thread (cut D t)) : observed D b = row D := by
  funext a
  unfold observed
  rw [read_eq]
  rfl

def fullMatch (C : ℕ → Chart A) (bad : Finset (Surface.Place ℚ)) (f : Source) : Prop :=
  ∀ (i : ℕ) (v : Surface.Away ℚ (C i).p.val bad) (j : Fin 3),
    sectionHecke principalFour (heckeElement ℚ (C i).p.val bad (v,j)) f.val =
      Surface.readback bad (Radial.system (Surface.spinFactor A (C i).basis bad)) (v,j) • f.val

theorem schedule_match (C : ℕ → Chart A) (bad : Finset (Surface.Place ℚ)) (f : Source) :
    (∀ a, row (schedule C bad) a f = 0) ↔ fullMatch C bad f := by
  rw [all_rows]
  have eq (i : ℕ) (v : Surface.Away ℚ (C i).p.val bad) (j : Fin 3) :
      matchesAt ((C i).atPlace v j) f ↔
        sectionHecke principalFour (heckeElement ℚ (C i).p.val bad (v,j)) f.val =
          Surface.readback bad (Radial.system (Surface.spinFactor A (C i).basis bad)) (v,j) • f.val := by
    unfold matchesAt
    rw [Datum.readback]
    rfl
  constructor
  · intro h i v j
    obtain ⟨k,hk⟩ := covers C i v j
    apply (eq i v j).mp
    rw [← hk]
    exact h k
  intro h k
  exact (eq k.unpair.1 _ _).mpr (h _ _ _)

#print axioms weighted
#print axioms covers
#print axioms all_rows
#print axioms row_sheets
#print axioms read_eq
#print axioms observed_eq
#print axioms schedule_match
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
