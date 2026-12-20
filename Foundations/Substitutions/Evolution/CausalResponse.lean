import Foundations.Substitutions.Evolution.FaceOracleProof
import Foundations.Substitutions.Evolution.CausalSectors

/-! # Which observables can see a joint change?

Compare two source bits while holding the other critical roots advanced.
The passive result holds for every integer readout of a single returned
record. The active readout is the earliest schedule on the product order.
The address chart must be common to the four preparations.
-/

namespace Foundations.Substitutions.Evolution.CausalResponse
open CausalSectors FaceOracle
variable {n : ℕ}

def mixed (f : Bool → Bool → ℤ) :=
  f true true - f true false - f false true + f false false

theorem passive_zero (seq : List (Rule n)) (x : Vec n) (i : Fin n)
    (a b : Vec n) (ab : ¬ prior a b) (ba : ¬ prior b a)
    (family : Bool → Bool → Seed n)
    (valid : ∀ u v, (family u v).closed = true)
    (same : ∀ u v, (family u v).box = (family false false).box)
    (first : ∀ v y, y ≠ a → (family false v).below y = (family true v).below y)
    (second : ∀ u y, y ≠ b → (family u false).below y = (family u true).below y)
    (readout : Option (Hit n) → ℤ) :
    mixed (fun u v => readout (observe (compile n seq) (family u v) x i)) = 0 := by
  rcases local_separability seq x i a b ab ba family valid same first second with h|h
  · dsimp only [mixed] at h ⊢
    rw [h true,h false]
    ring
  · dsimp only [mixed] at h ⊢
    rw [h true,h false]
    ring

def prepare (roots : Set (Addr n)) (a b : Addr n) (u v : Bool) :=
  {r ∈ roots | (r = a → u = true) ∧ (r = b → v = true)}

theorem joint_gate {roots : Set (Addr n)} {x a b : Addr n}
    (ha : a ∈ critical roots x) (hb : b ∈ critical roots x) (u v : Bool) :
    byTime roots (prepare roots a b u v) x (grade x - grade a) ↔
      u = true ∧ v = true := by
  rw [early_iff ha]
  constructor
  · intro h
    exact ⟨(h ha).2.1 rfl,(h hb).2.2 rfl⟩
  · rintro ⟨hu,hv⟩ r hr
    exact ⟨hr.1,fun _ => hu,fun _ => hv⟩

open scoped Classical in
theorem active_one {roots : Set (Addr n)} {x a b : Addr n}
    (ha : a ∈ critical roots x) (hb : b ∈ critical roots x) :
    mixed (fun u v =>
      if byTime roots (prepare roots a b u v) x (grade x - grade a) then 1 else 0) = 1 := by
  simp [mixed,joint_gate ha hb]

/- The earliest and latest exposures outside the one active tick both
give constant outputs. This pins down the exact support in time. -/
open scoped Classical in
theorem active_pulse {roots : Set (Addr n)} {x a b : Addr n}
    (ha : a ∈ critical roots x) (hb : b ∈ critical roots x) (t : ℤ) :
    mixed (fun u v => if byTime roots (prepare roots a b u v) x t then 1 else 0) =
      if t = grade x - grade a then 1 else 0 := by
  rcases lt_trichotomy t (grade x - grade a) with lt|eq|gt
  · have none (u v) : ¬ byTime roots (prepare roots a b u v) x t := by
      intro h
      rcases h a ha.1 ha.2.1 with h|h <;> omega
    simp [mixed,none,lt.ne]
  · rw [eq,if_pos rfl]
    exact active_one ha hb
  · have all (u v) : byTime roots (prepare roots a b u v) x t := by
      intro r hr rx
      have := ha.2.2 r hr rx
      exact Or.inr (by omega)
    simp [mixed,all,gt.ne']


/-- Distinct longest-path roots automatically satisfy the independence
condition used by the passive theorem in this chart. -/
theorem critical_incomparable {roots : Set (Addr n)} {x a b : Addr n}
    (ha : a ∈ critical roots x) (hb : b ∈ critical roots x) (ne : a ≠ b) :
    ¬ prior a b := by
  intro le
  obtain ⟨j,lt⟩ : ∃ j, a j < b j := by
    by_contra! rev
    exact ne (funext fun j => le_antisymm (le j) (rev j))
  have strict : grade a < grade b :=
    Finset.sum_lt_sum (fun j _ => le j) ⟨j,Finset.mem_univ j,lt⟩
  exact strict.not_ge (hb.2.2 a ha.1 ha.2.1)

/- In a common integer chart the passive observation and the clock
exposure can be compared at the same critical pair. -/
open scoped Classical in
theorem passive_active {roots : Set (Addr n)} {x a b : Addr n}
    (ha : a ∈ critical roots x) (hb : b ∈ critical roots x) (ne : a ≠ b)
    (seq : List (Rule n)) (address : Vec n) (i : Fin n)
    (family : Bool → Bool → Seed n)
    (valid : ∀ u v, (family u v).closed = true)
    (same : ∀ u v, (family u v).box = (family false false).box)
    (first : ∀ v y, y ≠ a → (family false v).below y = (family true v).below y)
    (second : ∀ u y, y ≠ b → (family u false).below y = (family u true).below y)
    (readout : Option (Hit n) → ℤ) (t : ℤ) :
    mixed (fun u v => readout (observe (compile n seq) (family u v) address i)) = 0 ∧
    mixed (fun u v => if byTime roots (prepare roots a b u v) x t then 1 else 0) =
      if t = grade x - grade a then 1 else 0 :=
  ⟨passive_zero seq address i a b (critical_incomparable ha hb ne)
    (critical_incomparable hb ha ne.symm) family valid same first second readout,
    active_pulse ha hb t⟩

end Foundations.Substitutions.Evolution.CausalResponse
