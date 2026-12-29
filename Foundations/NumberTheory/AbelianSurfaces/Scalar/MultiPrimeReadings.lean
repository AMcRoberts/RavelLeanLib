import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSheets

/-! A single history of double cosets and finite Tate readings. Each
occurrence carries its own coefficient prime and its own Hecke place. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti ArithmeticDiagram CategoryTheory AlgebraicGeometry FiniteSurvivalModularity
open Foundations.Logic.Survival
open scoped Classical CategoryTheory.MonObj
noncomputable section

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

structure Datum (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (bad : Finset (Surface.Place ℚ)) where
  p : Nat.Primes
  basis : Module.Basis Index ℤ_[p.val] (Surface.Integral A p.val)
  place : Surface.Away ℚ p.val bad
  slot : Fin 3

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {bad : Finset (Surface.Place ℚ)}

namespace Datum
variable (a : Datum A bad)
def op := heckeElement ℚ a.p.val bad (a.place,a.slot)
def value := integralReading A a.basis bad (a.place,a.slot)
def target := Surface.complexRead a.p.val a.value

abbrev Residue (n : ℕ) := ZMod (a.p.val ^ n)
def Reading (n : ℕ) := {y : a.Residue n //
  let W := Radial.system (Surface.finiteFactor A a.basis bad n)
  SurfaceMatch.finiteAction bad n a.place a.slot W = y • W}

instance finite (n : ℕ) : Finite (a.Reading n) := by
  let : NeZero (a.p.val ^ n) := ⟨pow_ne_zero n a.p.property.ne_zero⟩
  unfold Reading Residue
  infer_instance

def canonical (n : ℕ) : a.Reading n :=
  ⟨PadicInt.toZModPow n a.value,SurfaceMatch.finite_match A a.basis bad n a.place a.slot⟩

theorem exact_reading (n : ℕ) (r : a.Reading n) :
    r.val = PadicInt.toZModPow n a.value := by
  have e := congrFun (r.property.symm.trans (a.canonical n).property) 0
  rw [Pi.smul_apply,Pi.smul_apply,Radial.system_unit,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  exact e

instance one (n : ℕ) : Subsingleton (a.Reading n) :=
  ⟨fun r s => Subtype.ext ((a.exact_reading n r).trans (a.exact_reading n s).symm)⟩

def reduce (n : ℕ) (r : a.Reading (n+1)) : a.Reading n :=
  ⟨ZMod.castHom (pow_dvd_pow a.p.val (Nat.le_succ n)) _ r.val, by
    rw [a.exact_reading, ZMod.castHom_apply,PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n)]
    exact (a.canonical n).property⟩

theorem readback :
    a.target = Surface.readback bad (Radial.system (Surface.spinFactor A a.basis bad))
      (a.place,a.slot) := by
  rw [Surface.readings_recovered]
  exact integralReading_eq_readings A a.basis bad _
end Datum

variable (D : ℕ → Datum A bad)
def ops (n : ℕ) := (D n).op

variable (t : ℕ → GroupAt)

abbrev Table (n : ℕ) := ∀ i : Fin n, (D i.val).Reading n
abbrev Stage (n : ℕ) := Paths t n × Table D n

instance stagePopulated (n : ℕ) : Nonempty (Stage D t n) :=
  ⟨skip t n,fun i => (D i.val).canonical n⟩

def cut (n : ℕ) (z : Stage D t (n+1)) : Stage D t n :=
  (MultiPrime.forget t n z.1,fun i => (D i.val).reduce n (z.2 i.castSucc))

def record {n : ℕ} (x : Paths t n) : Stage D t n :=
  (x,fun i => (D i.val).canonical n)

theorem joint_survival :
    Nonempty (Thread (cut D t)) ∧ (∀ n, stableImage (cut D t) n = Set.univ) ∧
    (∀ n (z : Stage D t n), ∃ b : Thread (cut D t), b.val n = z) ∧
    ∀ b : Thread (cut D t), ∀ n, ∀ i : Fin n,
      ((b.val n).2 i).val = PadicInt.toZModPow n (D i.val).value := by
  obtain ⟨⟨b,hb⟩,extend,_,_,_⟩ := finite_compatibilist_survival.{0,0} (cut D t)
  have live (n : ℕ) (z : Stage D t n) : z ∈ stableImage (cut D t) n := by
    obtain ⟨a,ha⟩ := (path_survival t).2.2 n z.1
    have thread : IsThread (cut D t) (fun k => record D t (a.val k)) :=
      fun k => Prod.ext (a.property k) (Subsingleton.elim _ _)
    exact (extend n z).mp ⟨⟨_,thread⟩,Prod.ext ha (Subsingleton.elim _ _)⟩
  exact ⟨⟨b,hb⟩,fun n => Set.eq_univ_of_forall (live n),
    fun n z => (extend n z).mpr (live n z),fun _ n i => (D i.val).exact_reading n _⟩

/-- Each slot of every common thread recovers a unique integral reading
at its own prime. No change of thread between operator labels is needed. -/
theorem recover (b : Thread (cut D t)) (i : ℕ) :
    ∃! z : ℤ_[(D i).p.val],
      (∀ n (hi : i < n), PadicInt.toZModPow n z = ((b.val n).2 ⟨i,hi⟩).val) ∧
      Surface.complexRead (D i).p.val z = Surface.readback bad
        (Radial.system (Surface.spinFactor A (D i).basis bad)) ((D i).place,(D i).slot) := by
  refine ⟨(D i).value,⟨fun n hi => ((D i).exact_reading n ((b.val n).2 ⟨i,hi⟩)).symm,
    (D i).readback⟩,?_⟩
  intro z hz
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let n := i+1+k
  have hi : i < n := Nat.lt_of_succ_le (Nat.le_add_right _ _)
  have hk : k ≤ n := Nat.le_add_left _ _
  have eq := (hz.1 n hi).trans ((D i).exact_reading n _)
  rw [← PadicInt.cast_toZModPow k n hk z,eq,PadicInt.cast_toZModPow k n hk]

#print axioms joint_survival
#print axioms recover
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
