import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceATG
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdeleTopology

/-! Increase the set of places and the residue precision together.
Every finite table is a restriction of the same surviving history. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar ATG Foundations.Logic.Survival
open scoped Classical
noncomputable section
variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)

private theorem count_sites : Countable (Site bad) := by
  let : Countable ATG.Prime := Places.count_places ℚ
  exact Function.Injective.countable (place_inj (p := 1) (bad := bad))

def indexSite : Site bad ↪ ℕ := by
  letI := count_sites bad
  let ex := Countable.exists_injective_nat (Site bad)
  exact ⟨ex.choose,ex.choose_spec⟩

def activeSites (n : ℕ) := {v : Site bad // indexSite bad v ≤ n}

instance activeSites_finite (n : ℕ) : Finite (activeSites bad n) := by
  let code : activeSites bad n → Fin (n+1) := fun v =>
    ⟨indexSite bad v.val,Nat.lt_succ_of_le v.property⟩
  exact Finite.of_injective code fun _ _ h =>
    Subtype.ext ((indexSite bad).injective (congrArg Fin.val h))

abbrev Population (n : ℕ) := ∀ v : activeSites bad n, (fibre M v.val.val).Level n

def allDown (n : ℕ) (x : Population M bad (n+1)) : Population M bad n :=
  fun v => (fibre M v.val.val).restrict n (x ⟨v.val,Nat.le.step v.property⟩)

def populationValue (n : ℕ) : Population M bad n := fun v => (fibre M v.val.val).witness n

theorem population_eq (a : Thread (allDown M bad)) (n : ℕ) :
    a.val n = populationValue M bad n := by
  rw [← a.property n]
  exact funext fun v => (fibre M v.val.val).one_step n _

theorem all_survival :
    CompleteSurvival.{0,0} (allDown M bad) ∧
    (∃! _a : Thread (allDown M bad), True) ∧
    ∀ n, stableImage (allDown M bad) n = {populationValue M bad n} := by
  obtain ⟨full,_⟩ := complete_survival.{0,0} (allDown M bad)
  obtain ⟨a⟩ := full.existence.mpr (fun n => ⟨populationValue M bad n⟩)
  refine ⟨full,⟨a,trivial,?_⟩,?_⟩
  · exact fun b _ => Subtype.ext (funext fun n =>
      (population_eq M bad b n).trans (population_eq M bad a n).symm)
  intro n
  ext y
  rw [← full.extension,Set.mem_singleton_iff]
  exact ⟨fun ⟨b,eq⟩ => eq.symm.trans (population_eq M bad b n),
    fun e => ⟨a,(population_eq M bad a n).trans e.symm⟩⟩

/-- The entry at a new prime is visible one refinement later.
The old entries descend at the same time. -/
theorem all_tables (a : Thread (allDown M bad)) (s : Finset (Site bad)) :
    ∃! h : Thread (down M bad s), ∀ n, ∀ v : ↥s, ∀ hv : indexSite bad v.val ≤ n,
      h.val n v = a.val n ⟨v.val,hv⟩ := by
  obtain ⟨_,⟨h,_,uniq⟩,_⟩ := table_survival M bad s
  refine ⟨h,?_,fun g _ => uniq g trivial⟩
  intro n v hv
  rw [← h.property n,population_eq]
  exact (fibre M v.val.val).one_step n _

theorem Counts.refines (C : Counts) (b n : ℕ) (h : b ≤ n) : C.modulus b ∣ C.modulus n := by
  induction h with
  | refl => exact dvd_refl _
  | @step n _ ih => exact ih.trans (C.divides n)

/-- Read the numerator from the actual global thread at a precision at
which both the site and modulus are present. -/
def Represents (a : Thread (allDown M bad)) (i : Test bad) (z : ℤ) : Prop :=
  ∀ b : ℕ, ∀ hb : 0 < b,
    let n := max (indexSite bad i.1) b
    ZMod.castHom (((fibre M i.1.val).covers_modulus b hb).trans
      ((fibre M i.1.val).refines b n (le_max_right _ _))) (ZMod b)
      ((a.val n ⟨i.1,le_max_left _ _⟩).val i.2) = (z : ZMod b)

theorem represented (a : Thread (allDown M bad)) (i : Test bad) :
    ∃! z : ℤ, Represents M bad a i z := by
  let z := (fibre M i.1.val).numerators i.2
  have ok : Represents M bad a i z := by
    intro b hb n
    rw [population_eq]
    unfold populationValue Counts.witness
    rw [map_intCast]
  refine ⟨z,ok,fun y hy => ?_⟩
  have div (b : ℕ) (hb : 0 < b) : (b : ℤ) ∣ y-z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,← hy b hb,← ok b hb,sub_self]
  apply sub_eq_zero.mp
  by_contra ne
  have le := Int.natAbs_le_of_dvd_ne_zero (div ((y-z).natAbs + 1) (Nat.succ_pos _)) ne
  rw [Int.natAbs_natCast] at le
  exact Nat.not_succ_le_self _ le

def readings (a : Thread (allDown M bad)) (i : Test bad) : ℂ :=
  ((represented M bad a i).exists.choose : ℂ) / (fibre M i.1.val).scale

theorem readings_eq (a : Thread (allDown M bad)) : readings M bad a = target M bad := by
  funext i
  have ok : Represents M bad a i ((fibre M i.1.val).numerators i.2) := by
    intro b hb n
    rw [population_eq]
    unfold populationValue Counts.witness
    rw [map_intCast]
  rw [readings,(represented M bad a i).unique (represented M bad a i).exists.choose_spec ok]
  rfl

#print axioms all_survival
#print axioms all_tables
#print axioms readings_eq
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
