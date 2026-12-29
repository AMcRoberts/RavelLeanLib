import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceSheets

/-! All finite adelic right cosets, exhausted by whole double cosets.
A refinement retains every earlier sheet, even if its reading is zero. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open NumberField Scalar Scalar.Betti Scalar.Places ATG Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section

variable (K : Subgroup FiniteG) (op : IsOpen (K : Set FiniteG))

abbrev Slot := Σ d : Cell K, Sheets K d.out

def position (i : Slot K) : FiniteG := stepAt K i.1.out i.2

theorem cell_position (i : Slot K) : DoubleCoset.mk K K (position K i) = i.1 :=
  (step_cell K i.1.out i.2).trans (Quotient.out_eq' i.1)

theorem slot_bijection : Function.Bijective
    (fun i : Slot K => (QuotientGroup.mk (position K i) : FiniteG ⧸ K)) := by
  constructor
  · rintro ⟨d,i⟩ ⟨e,j⟩ eq
    have hd : d = e := by
      have h := (column_iff K d.out (position K ⟨e,j⟩)).mp ⟨i,eq⟩
      exact (Quotient.out_eq' d).symm.trans (h.trans (cell_position K ⟨e,j⟩))
    subst e
    exact congrArg (Sigma.mk d) (column_injective K d.out eq)
  intro q
  induction q using QuotientGroup.induction_on with
  | _ b =>
    let d := DoubleCoset.mk K K b
    obtain ⟨i,eq⟩ := (column_iff K d.out b).mpr (Quotient.out_eq' d)
    exact ⟨⟨d,i⟩,eq⟩

include op in
theorem count_cells : Countable (Cell K) := by
  have := finite_countable ℚ
  have := group_countable 𝔸ᶠ[ℚ]
  have := QuotientGroup.discreteTopology op
  have : Countable (FiniteG ⧸ K) := countable_of_Lindelof_of_discrete
  have : Countable (Slot K) := (slot_bijection K).1.countable
  exact Function.Surjective.countable (f := fun i : Slot K => i.1)
    (fun d => ⟨⟨d,QuotientGroup.mk (1 : K)⟩,rfl⟩)

def cellIndex (ho : IsOpen (K : Set FiniteG)) : Cell K ↪ ℕ := by
  letI := count_cells K ho
  let e := Countable.exists_injective_nat (Cell K)
  exact ⟨e.choose,e.choose_spec⟩

variable [∀ g, Fintype (Sheets K g)]

def window (ho : IsOpen (K : Set FiniteG)) (n : ℕ) : Finset (Slot K) := by
  let ds := (Set.finite_Iic n).preimage (cellIndex K ho).injective.injOn
  exact ds.toFinset.sigma (fun _ => Finset.univ)

theorem in_window (n : ℕ) (i : Slot K) :
    i ∈ window K op n ↔ cellIndex K op i.1 ≤ n := by
  simp [window]

theorem covers (b : FiniteG) :
    ∃! i : Slot K, (∀ n ≥ cellIndex K op (DoubleCoset.mk K K b), i ∈ window K op n) ∧
      ∃ k : K, b = position K i * k.val := by
  obtain ⟨i,eq⟩ := (slot_bijection K).2 (QuotientGroup.mk b)
  have cell : i.1 = DoubleCoset.mk K K b :=
    (Quotient.out_eq' i.1).symm.trans ((column_iff K i.1.out b).mp ⟨i.2,eq⟩)
  refine ⟨i,⟨fun n hn => (in_window K op n i).mpr (cell.symm ▸ hn),
    ⟨⟨_,QuotientGroup.eq.mp eq⟩,(mul_inv_cancel_left _ _).symm⟩⟩,?_⟩
  rintro j ⟨_,k,hk⟩
  apply (slot_bijection K).1
  apply Eq.trans _ eq.symm
  apply QuotientGroup.eq.mpr
  rw [hk,inv_mul_cancel_left]
  exact k.property

abbrev Selection (ho : IsOpen (K : Set FiniteG)) (n : ℕ) :=
  {s : Finset (Slot K) // s ⊆ window K ho n}

instance finite_selection (ho : IsOpen (K : Set FiniteG)) (n : ℕ) :
    Finite (Selection K ho n) := by
  let into := fun s : Selection K ho n =>
    (⟨s.val,Finset.mem_powerset.mpr s.property⟩ : ↥(window K ho n).powerset)
  exact Finite.of_injective into (fun _ _ e => Subtype.ext (congrArg (fun t : ↥(window K ho n).powerset => t.val) e))

variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)

abbrev AllSlots (ho : IsOpen (K : Set FiniteG)) (n : ℕ) := Population M bad n × Selection K ho n

def restrictSlots (ho : IsOpen (K : Set FiniteG)) (n : ℕ)
    (x : AllSlots K M bad ho (n+1)) : AllSlots K M bad ho n :=
  (allDown M bad n x.1,⟨x.2.val ∩ window K ho n,Finset.inter_subset_right⟩)

theorem growing (n : ℕ) : window K op n ⊆ window K op (n+1) :=
  fun _ hi => (in_window K op _ _).mpr (Nat.le.step ((in_window K op _ _).mp hi))

def observeSlots (ho : IsOpen (K : Set FiniteG)) (a : Thread (allDown M bad))
    (S : Set (Slot K)) : Thread (restrictSlots K M bad ho) := by
  refine ⟨fun n => (a.val n,⟨(window K ho n).filter (· ∈ S),Finset.filter_subset _ _⟩),?_⟩
  intro n
  refine Prod.ext (a.property n) (Subtype.ext ?_)
  change ((window K ho (n+1)).filter (· ∈ S) ∩ window K ho n) = _
  ext i
  simp only [Finset.mem_inter,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨growing K ho n h.1,h.2⟩,h.1⟩⟩

theorem full_population (a : Thread (allDown M bad)) :
    CompleteSurvival.{0,0} (restrictSlots K M bad op) ∧
    (∀ n, stableImage (restrictSlots K M bad op) n = {x | x.1 = a.val n}) ∧
    ∃ h : Thread (restrictSlots K M bad op), ∀ n,
      (h.val n).1 = a.val n ∧ (h.val n).2.val = window K op n := by
  obtain ⟨full,_⟩ := complete_survival.{0,0} (restrictSlots K M bad op)
  refine ⟨full,?_,observeSlots K M bad op a Set.univ,fun n => ⟨rfl,?_⟩⟩
  · intro n
    ext x
    rw [← full.extension,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h,rfl⟩
      rw [← h.property n,population_eq M bad a]
      exact funext fun v => (fibre M v.val.val).one_step n _
    intro eq
    refine ⟨observeSlots K M bad op a (x.2.val : Set (Slot K)),Prod.ext eq.symm (Subtype.ext ?_)⟩
    ext i
    simp only [observeSlots,Finset.mem_filter,Finset.mem_coe]
    exact and_iff_right_of_imp (fun hi => x.2.property hi)
  simp [observeSlots]

#print axioms slot_bijection
#print axioms covers
#print axioms full_population
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
