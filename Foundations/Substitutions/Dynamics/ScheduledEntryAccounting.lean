import Mathlib

/-! Exact cylinder locality and first-entry accounting. These statements
audit a proposed recurrence argument; no Pisot conclusion is assumed. -/
namespace Foundations.Substitutions.Dynamics.ScheduledEntryAccounting

open MeasureTheory

def CylinderHit (x : ℕ → Bool) (L t : ℕ) : Prop := ∀ i≤L, x (t+i)=true
def AgreeThrough (x y : ℕ → Bool) (K : ℕ) : Prop := ∀ i≤K, x i=y i

theorem cylinderHit_congr (x y : ℕ → Bool) (L t K : ℕ)
    (agree : AgreeThrough x y K) (visible : t+L≤K) :
    CylinderHit x L t ↔ CylinderHit y L t := by
  constructor
  · intro hit i hi
    rw [← agree (t+i) (by omega)]
    exact hit i hi
  · intro hit i hi
    rw [agree (t+i) (by omega)]
    exact hit i hi

/-- Corrected transfer to a whole prefix cylinder: every hit window
touching the edited tail needs an independent exclusion on the fixed path. -/
theorem no_joint_hit_transfer (x y z : ℕ → Bool) (L K cutoff : ℕ)
    (agree : AgreeThrough y z K)
    (before : ∀ t≤cutoff, ¬(CylinderHit x L t ∧ CylinderHit y L t))
    (buffer : ∀ t≤cutoff, K<t+L → ¬CylinderHit x L t) :
    ∀ t≤cutoff, ¬(CylinderHit x L t ∧ CylinderHit z L t) := by
  intro t ht pair
  by_cases visible : t+L≤K
  · exact before t ht ⟨pair.1,(cylinderHit_congr y z L t K agree visible).mpr pair.2⟩
  · exact buffer t ht (by omega) pair.1

def counterX (tail : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ 6 then decide (1 ≤ i ∧ i ≤ 3) else tail (i - 7)
def counterY (tail : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ 6 then decide (1 ≤ i ∧ i ≤ 2) else tail (i - 7)
def counterZ (tail : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ 6 then decide (1 ≤ i) else tail (i - 7)

/-- The short-buffer inference fails already for finite legal patterns
in a full shift. Tails are arbitrary, so no future recurrence is excluded. -/
theorem short_buffer_counterexample (tx ty tz : ℕ → Bool) :
    AgreeThrough (counterY ty) (counterZ tz) 2 ∧
    (∀ t≤4, ¬(CylinderHit (counterX tx) 2 t ∧ CylinderHit (counterY ty) 2 t)) ∧
    (∀ t, 2≤t → t≤4 → ¬CylinderHit (counterX tx) 2 t) ∧
    counterZ tz 4=true ∧ CylinderHit (counterX tx) 2 1 ∧ CylinderHit (counterZ tz) 2 1 := by
  refine ⟨?_,?_,?_,by simp [counterZ],?_,?_⟩
  · intro i hi
    simp [counterY,counterZ,show i ≤ 6 by omega,hi]
  · intro t ht pair
    have h₀ := pair.2 0 (by omega)
    have h₂ := pair.2 2 (by omega)
    simp [counterY,show t≤6 by omega] at h₀
    simp [counterY,show t+2≤6 by omega] at h₂
    omega
  · intro t low high hit
    have h := hit 2 (by omega)
    simp only [counterX,if_pos (by omega : t+2≤6),decide_eq_true_eq] at h
    omega
  · intro i hi
    simp only [counterX,if_pos (by omega : 1+i ≤ 6),decide_eq_true_eq]
    omega
  · intro i hi
    simp only [counterZ,if_pos (by omega : 1+i ≤ 6),decide_eq_true_eq]
    omega

variable {Ω : Type*}

def previousTail (events : ℕ → Set Ω) (k : ℕ) : Set Ω :=
  ⋃ i∈Finset.range k, events (i+1)

def genuineFirst (events : ℕ → Set Ω) (k : ℕ) : Set Ω :=
  events (k+1) \ previousTail events k

def augmentedFirst (events : ℕ → Set Ω) (k : ℕ) : Set Ω :=
  genuineFirst events k \ events 0

/-- A sample that hit the artificial time zero can STILL have its first
genuine joint hit later. This is the term omitted by subtracting its mass. -/
theorem genuineFirst_decomposition (events : ℕ → Set Ω) (k : ℕ) :
    genuineFirst events k = augmentedFirst events k ∪
      (genuineFirst events k ∩ events 0) := by
  ext ω
  simp only [augmentedFirst,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

theorem genuineFirst_mass [MeasurableSpace Ω] (μ : Measure Ω)
    (events : ℕ → Set Ω) (k : ℕ) (measurable : MeasurableSet (events 0)) :
    μ (genuineFirst events k) = μ (augmentedFirst events k) +
      μ (genuineFirst events k ∩ events 0) := by
  exact (measure_sdiff_add_inter (genuineFirst events k) measurable).symm

theorem augmentedFirst_union (events : ℕ → Set Ω) :
    (⋃ k, augmentedFirst events k)=(⋃ k, genuineFirst events k) \ events 0 := by
  ext ω
  simp only [augmentedFirst,Set.mem_iUnion,Set.mem_sdiff]
  constructor
  · rintro ⟨k,hk,notEarly⟩
    exact ⟨⟨k,hk⟩,notEarly⟩
  · rintro ⟨⟨k,hk⟩,notEarly⟩
    exact ⟨k,hk,notEarly⟩

/-- Cumulative accounting retains the early-hit paths that return later.
This identity needs no independence, mixing, or geometric separation. -/
theorem total_first_hit_balance [MeasurableSpace Ω] (μ : Measure Ω)
    (events : ℕ → Set Ω) (measurable : MeasurableSet (events 0)) :
    μ (⋃ k, genuineFirst events k)=μ (⋃ k, augmentedFirst events k)+
      μ ((⋃ k, genuineFirst events k) ∩ events 0) := by
  rw [augmentedFirst_union]
  exact (measure_sdiff_add_inter _ measurable).symm

/-- If genuine later hits cover the early-hit event almost everywhere,
the correction is its ENTIRE mass, not zero. -/
theorem reentry_correction_full_mass [MeasurableSpace Ω] (μ : Measure Ω)
    (events : ℕ → Set Ω) (measurable : MeasurableSet (⋃ k, genuineFirst events k))
    (returns : μ (events 0 \ (⋃ k, genuineFirst events k))=0) :
    μ ((⋃ k, genuineFirst events k) ∩ events 0)=μ (events 0) := by
  have balance := measure_sdiff_add_inter (μ := μ) (events 0) measurable
  rw [returns,zero_add] at balance
  simpa only [Set.inter_comm] using balance

/-- Counterexample to the event identity itself, independently of any
geometric scale or separation estimate. The genuine hit contains BOTH
outcomes; augmenting by an earlier hit removes one of them. -/
theorem artificial_time_changes_first_hit :
    let events : ℕ → Set Bool := fun k => if k=0 then {false} else Set.univ
    genuineFirst events 0=Set.univ ∧ augmentedFirst events 0={true} ∧
      genuineFirst events 0≠augmentedFirst events 0 := by
  dsimp only
  let E : ℕ → Set Bool := fun k => if k=0 then {false} else Set.univ
  have first : genuineFirst E 0=Set.univ := by
    ext ω
    simp [E,genuineFirst,previousTail]
  have aug : augmentedFirst E 0={true} := by
    ext ω
    cases ω <;> simp [E,augmentedFirst,genuineFirst,previousTail]
  have different : genuineFirst E 0≠augmentedFirst E 0 := by
    intro same
    have absent : false∉augmentedFirst E 0 := by rw [aug]; simp
    apply absent
    rw [← same,first]
    trivial
  exact ⟨first,aug,different⟩

end Foundations.Substitutions.Dynamics.ScheduledEntryAccounting
