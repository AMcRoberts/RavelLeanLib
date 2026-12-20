import Foundations.Substitutions.Evolution.CarrierEntry

/-! A compatibility calculation for a change of resolution.
Ranks label consecutive distinct firing times, starting at zero.
For a receiver at rank d, each reversed block lists old steps with
producer rank and local slack. A missing producer terminates a block
at the exterior. A full block may continue through its live predecessor. -/
namespace Foundations.Substitutions.Evolution.RefinementWindow
open Foundations.FirstEntryCarrier

inductive Block where
  | full
  | exterior
  | edge (rank : ℕ) (slack : ℝ) (tail : Block)

/-- Follow the reverse word up to the first completed producer.
Full continuation here tests the old clock as a candidate solution. -/
def supports (t : ℕ) : Block → Prop
  | .full => True
  | .exterior => False
  | .edge r s w => s = 0 ∧ (r ≤ t ∨ supports t w)

/-- A block can cease to matter because the receiver itself has fired. -/
noncomputable def threshold (d : ℕ) : Block → ℕ
  | .full => 0
  | .exterior => d
  | .edge r s w => if s = 0 then min r (threshold d w) else d

theorem threshold_iff (d t : ℕ) (w : Block) :
    threshold d w ≤ t ↔ d ≤ t ∨ supports t w := by
  induction w with
  | full => simp [threshold,supports]
  | exterior => simp [threshold,supports]
  | edge r s w ih =>
    by_cases h : s = 0
    · simp only [threshold,supports,if_true,min_le_iff,ih,h,true_and]
      tauto
    · simp [threshold,supports,h]

/-- At a vertex one word suffices, or the receiver has already fired. -/
noncomputable def site (d : ℕ) : List Block → ℕ
  | [] => d
  | w::ws => min (threshold d w) (site d ws)

theorem site_iff (d t : ℕ) (ws : List Block) :
    site d ws ≤ t ↔ d ≤ t ∨ ∃ w ∈ ws, supports t w := by
  induction ws with
  | nil => simp [site]
  | cons w ws ih =>
    simp only [site,min_le_iff,threshold_iff,ih,List.mem_cons]
    constructor
    · rintro (h|h)
      · exact h.imp_right (fun a => ⟨w,Or.inl rfl,a⟩)
      · exact h.imp_right (fun ⟨v,m,e⟩ => ⟨v,Or.inr m,e⟩)
    · rintro (h|⟨v,rfl|m,e⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr e)
      · exact .inr (.inr ⟨v,m,e⟩)

abbrev Sheet := List (ℕ × List Block)

noncomputable def firstCompatible : Sheet → ℕ
  | [] => 0
  | (d,ws)::l => max (site d ws) (firstCompatible l)

def compatible (t : ℕ) : Set Sheet :=
  {l | ∀ r ∈ l, r.1 ≤ t ∨ ∃ w ∈ r.2, supports t w}

theorem compatible_iff (t : ℕ) (l : Sheet) :
    l ∈ compatible t ↔ firstCompatible l ≤ t := by
  induction l with
  | nil => simp [compatible,firstCompatible]
  | cons r l ih =>
    obtain ⟨d,ws⟩ := r
    rw [firstCompatible,max_le_iff,site_iff,← ih]
    simp only [compatible,Set.mem_ofPred_eq,List.forall_mem_cons]

theorem first_compatible_entry (l : Sheet) :
    l ∈ firstEntry compatible (firstCompatible l) := by
  refine ⟨(compatible_iff _ _).mpr le_rfl,?_⟩
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  exact i.isLt.not_ge ((compatible_iff _ _).mp hi)

theorem first_time (l : Sheet) (ever : l ∈ ⋃ n, compatible n) :
    firstTime compatible ⟨l,ever⟩ = firstCompatible l :=
  (mem_firstEntry_iff_firstTime_eq compatible ⟨l,ever⟩ _).mp (first_compatible_entry l)

/-- Along an ordered chain the total slack vanishes precisely if all
nonnegative local slacks vanish. -/
theorem exact_arrival (a b c u v : ℝ) (ab : a+u ≤ b) (bc : b+v ≤ c) :
    a+(u+v)=c ↔ a+u=b ∧ b+v=c := by
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨e,f⟩
    linarith


/-- Actual loss of arrival time along a reverse traversal, up to and
including the crossing edge, or through the entire word if still live.
No arrival comes from the exterior. -/
def loss (t : ℕ) : Block → Option ℝ
  | .full => some 0
  | .exterior => none
  | .edge r s tail =>
    if r ≤ t then some s else (loss t tail).map (fun a => s+a)

def legal : Block → Prop
  | .full | .exterior => True
  | .edge _ s tail => 0 ≤ s ∧ legal tail

theorem loss_spec (t : ℕ) (w : Block) (ok : legal w) :
    (∀ a, loss t w = some a → 0 ≤ a) ∧ (loss t w = some 0 ↔ supports t w) := by
  induction w with
  | full => simp [loss,supports]
  | exterior => simp [loss,supports]
  | edge r s w ih =>
    obtain ⟨nn,hw⟩ := ok
    obtain ⟨pos,h⟩ := ih hw
    by_cases e : r ≤ t
    · simp [loss,supports,e,nn]
    · simp only [loss,if_false,supports,e,false_or,← h]
      cases he : loss t w with
      | none => simp
      | some a =>
        have p := pos a he
        simp only [Option.map_some,Option.some.injEq]
        constructor
        · rintro _ rfl
          exact add_nonneg nn p
        · constructor
          · intro hz; constructor <;> linarith
          · rintro ⟨rfl,rfl⟩; ring

def exactAt (t : ℕ) (l : Sheet) :=
  ∀ site ∈ l, t < site.1 → ∃ w ∈ site.2, loss t w = some 0

theorem exact_iff (t : ℕ) (l : Sheet) (ok : ∀ r ∈ l, ∀ w ∈ r.2, legal w) :
    exactAt t l ↔ firstCompatible l ≤ t := by
  rw [← compatible_iff]
  constructor
  · intro h r hr
    by_cases before : t < r.1
    · obtain ⟨w,m,e⟩ := h r hr before
      exact .inr ⟨w,m,(loss_spec t w (ok r hr w m)).2.mp e⟩
    exact .inl (le_of_not_gt before)
  · intro h r hr before
    obtain ⟨w,m,e⟩ := (h r hr).resolve_left before.not_ge
    exact ⟨w,m,(loss_spec t w (ok r hr w m)).2.mpr e⟩

end Foundations.Substitutions.Evolution.RefinementWindow
