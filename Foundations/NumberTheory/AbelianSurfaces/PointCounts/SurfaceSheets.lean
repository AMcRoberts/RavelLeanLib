import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceThread
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceCoordinates

/-! The prime labels, residue readings and incoming sheets are indexed
by the same increasing sequence of finite sets. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG Foundations.Logic.Survival
open scoped Classical
noncomputable section

variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)
    (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)] (j : Site bad → Fin 3)

abbrev Entry (v : Site bad) := Option (Sheets K (heckeElement ℚ 1 bad (v,j v)))
abbrev Arrivals (n : ℕ) := ∀ v : activeSites bad n, Entry bad K j v.val
abbrev Shared (n : ℕ) := Population M bad n × Arrivals bad K j n

def restrictShared (n : ℕ) (x : Shared M bad K j (n+1)) : Shared M bad K j n :=
  (allDown M bad n x.1,fun v => x.2 ⟨v.val,Nat.le.step v.property⟩)

def arithmetic (h : Thread (restrictShared M bad K j)) : Thread (allDown M bad) :=
  ⟨fun n => (h.val n).1,fun n => congrArg Prod.fst (h.property n)⟩

/-- A full thread through any chosen finite sheet assignment. -/
def through (a : Thread (allDown M bad)) (n : ℕ) (y : Arrivals bad K j n) :
    Thread (restrictShared M bad K j) :=
  let atV (v : Site bad) : Entry bad K j v :=
    if h : indexSite bad v ≤ n then y ⟨v,h⟩ else none
  ⟨fun m => (a.val m,fun v => atV v.val),fun m => Prod.ext (a.property m) rfl⟩

theorem shared_survival (a : Thread (allDown M bad)) :
    CompleteSurvival.{0,0} (restrictShared M bad K j) ∧
    (∀ h : Thread (restrictShared M bad K j), arithmetic M bad K j h = a) ∧
    ∀ n, stableImage (restrictShared M bad K j) n = {x | x.1 = a.val n} := by
  obtain ⟨full,_⟩ := complete_survival.{0,0} (restrictShared M bad K j)
  obtain ⟨_,⟨b,_,uniq⟩,_⟩ := all_survival M bad
  have same (h : Thread (restrictShared M bad K j)) : arithmetic M bad K j h = a :=
    (uniq _ trivial).trans (uniq a trivial).symm
  refine ⟨full,same,fun n => ?_⟩
  ext x
  rw [← full.extension,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h,rfl⟩
    exact congrArg (fun d : Thread (allDown M bad) => d.val n) (same h)
  intro eq
  refine ⟨through M bad K j a n x.2,Prod.ext eq.symm ?_⟩
  funext v
  exact dif_pos v.property

def arrival (v : Site bad) (s : Entry bad K j v) : FiniteG :=
  match s with
  | none => 1
  | some r => stepAt K (heckeElement ℚ 1 bad (v,j v)) r

def finiteEntry {n : ℕ} (x : Arrivals bad K j n) (v : Site bad) : Entry bad K j v :=
  if h : indexSite bad v ≤ n then x ⟨v,h⟩ else none

omit [∀ g, Fintype (Sheets K g)] in
private theorem simultaneous_coordinates (s : Finset (Site bad)) (g : Site bad → FiniteG) :
    ∃ b : FiniteG, ∀ v : Site bad, coordinates (placeOf v) b =
      if v ∈ s then coordinates (placeOf v) (g v) else 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun v => by simp [coordinates_one]⟩
  | @insert u s hu ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨atSite u (g u) * b,fun v => ?_⟩
    rw [coordinates_mul,hb]
    by_cases e : v = u
    · subst v
      simp [atSite_same,hu]
    simp [atSite_else u v e,e]

omit [∀ g, Fintype (Sheets K g)] in
theorem realize_arrival {n : ℕ} (x : Arrivals bad K j n) :
    ∃ b : FiniteG, ∀ v : Site bad, coordinates (placeOf v) b =
      coordinates (placeOf v) (arrival bad K j v (finiteEntry bad K j x v)) := by
  have fin : Set.Finite {v | indexSite bad v ≤ n} :=
    (Set.finite_Iic n).preimage (indexSite bad).injective.injOn
  obtain ⟨b,eq⟩ := simultaneous_coordinates bad fin.toFinset
    (fun v => arrival bad K j v (finiteEntry bad K j x v))
  refine ⟨b,fun v => ?_⟩
  rw [eq]
  simp only [fin.mem_toFinset,Set.mem_ofPred_eq]
  split
  · rfl
  · rename_i miss
    rw [finiteEntry,dif_neg miss,arrival,coordinates_one]

omit [∀ g, Fintype (Sheets K g)] in
theorem arrival_cell {n : ℕ} (x : Arrivals bad K j n) (b : FiniteG) (v : Site bad)
    (eq : coordinates (placeOf v) b =
      coordinates (placeOf v) (arrival bad K j v (finiteEntry bad K j x v))) :
    incomingAt K v (j v) b := by
  cases h : finiteEntry bad K j x v with
  | none =>
    rw [h,arrival] at eq
    exact Or.inl ⟨1,eq⟩
  | some r =>
    rw [h,arrival,stepAt] at eq
    exact Or.inr ⟨r.out,1,by rw [Subgroup.coe_one,mul_one,eq]⟩

#print axioms shared_survival
#print axioms realize_arrival
#print axioms arrival_cell
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
