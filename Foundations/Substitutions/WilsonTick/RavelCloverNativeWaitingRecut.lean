import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingBound

/-! The complete-support recut from FieldContinuumSharedWindows applied
before the fixed-source argument. All addresses keep their birth indices. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReCut
open UV.Recut UV.Recut.SpectralBalance
open scoped symmDiff
noncomputable section
variable {ν : History.Law} {i s t K j : ℕ}

/-- Take an interval of a completed address set in its original
chart. Complete the address set before taking either interval. -/
def addressWindow (C : Finset (ℕ)) (s t : ℕ) :
    Finset (ℕ) :=
  C.filter fun v => s ≤ v ∧ v < t

private theorem mem_address_window {C : Finset (ℕ)} {s t : ℕ}
    {v : ℕ} :
    v ∈ addressWindow C s t ↔ v ∈ C ∧ s ≤ v ∧ v < t :=
  Finset.mem_filter

/-- The lower and upper strips are taken from one completed support.
Their shared interior has the same ownership, including addresses
outside the chart of the observed routes. -/
theorem address_window_symmDiff (C : Finset (ℕ))
    {s u t v : ℕ} (su : s ≤ u) (ut : u ≤ t) (tv : t ≤ v) :
    addressWindow C s t ∆ addressWindow C u v =
      addressWindow C s u ∆ addressWindow C t v := by
  ext x
  simp only [Finset.mem_symmDiff, mem_address_window]
  by_cases hx : x ∈ C
  · simp only [hx,true_and]
    omega
  · simp [hx]

/-- First occurrence, including a final mark at the horizon. -/
def born (K k : ℕ) := addressWindow (Finset.range (K+1)) 0 (k+1)

open scoped Classical in
def paid (ν : History.Law) (i K k : ℕ) :=
  (Finset.range (K+1)).filter (fun j => caught ν i j k)

theorem born_iff (h : t ≤ K) : j ∈ born K t ↔ j ≤ t := by
  rw [born,mem_address_window,Finset.mem_range]
  omega

theorem paid_iff (h : t ≤ K) : j ∈ paid ν i K t ↔ caught ν i j t := by
  classical
  rw [paid,Finset.mem_filter,Finset.mem_range]
  refine and_iff_right_of_imp ?_
  rintro ⟨k,hk,jk,_⟩
  omega

theorem carry (le : s ≤ t) (h : caught ν i j s) : caught ν i j t := by
  obtain ⟨k,hk,p⟩ := h
  exact ⟨k,hk.trans_le le,p⟩

theorem active (ν : History.Law) (i : ℕ) (h : t ≤ K) :
    free ν i t = born K t \ paid ν i K t := by
  ext x
  rw [free_iff,Finset.mem_sdiff,born_iff h,paid_iff h]

/-- Cancel the shared interior on the original completed horizon.
A birth followed by payment inside the recut belongs to both strips. -/
theorem relative_boundary (ν : History.Law) (i : ℕ) (le : s ≤ t) (top : t ≤ K) :
    free ν i s ∆ free ν i t =
      (born K t \ born K s) ∆ (paid ν i K t \ paid ν i K s) := by
  classical
  ext x
  have a : caught ν i x s → x ≤ s := by rintro ⟨k,hk,hx,_⟩; omega
  have b : caught ν i x t → x ≤ t := by rintro ⟨k,hk,hx,_⟩; omega
  have c := carry (ν := ν) (i := i) (j := x) le
  simp only [Finset.mem_symmDiff,Finset.mem_sdiff,free_iff,born_iff top,
    born_iff (le.trans top),paid_iff top,paid_iff (le.trans top)]
  have d : x ≤ s → x ≤ t := fun h => h.trans le
  tauto

/-- A completed payment has a unique first edge. -/
theorem owner (h : caught ν i j t) :
    ∃! k, k < t ∧ ¬ caught ν i j k ∧ caught ν i j (k+1) := by
  classical
  have existsHit : ∃ n, caught ν i j n := ⟨t,h⟩
  have ft : Nat.find existsHit ≤ t := Nat.find_min' existsHit h
  have spec := Nat.find_spec existsHit
  obtain ⟨k,e⟩ : ∃ k, Nat.find existsHit = k+1 := by
    obtain ⟨u,lt,_⟩ := spec
    exact ⟨Nat.find existsHit - 1,by omega⟩
  rw [e] at spec
  refine ⟨k,⟨by omega,Nat.find_min existsHit (by omega),spec⟩,?_⟩
  rintro l ⟨_,no,yes⟩
  have lo := Nat.find_min' existsHit yes
  have hi : ¬ k+1 ≤ l := fun le => no (carry le spec)
  omega

def exits (ν : History.Law) (i k : ℕ) := free ν i k \ free ν i (k+1)

theorem exits_iff : j ∈ exits ν i t ↔ ¬ caught ν i j t ∧ caught ν i j (t+1) := by
  rw [exits,Finset.mem_sdiff,free_iff,free_iff]
  have le : caught ν i j (t+1) → j ≤ t := by rintro ⟨k,hk,hj,_⟩; omega
  constructor
  · exact fun h => ⟨h.1.2,Classical.byContradiction fun no => h.2 ⟨by omega,no⟩⟩
  · exact fun h => ⟨⟨le h.2,h.1⟩,fun no => no.2 h.2⟩

theorem disjoint_exits (ν : History.Law) (i : ℕ) (ne : s ≠ t) :
    Disjoint (exits ν i s) (exits ν i t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,b⟩ := exits_iff.mp hx
  obtain ⟨c,d⟩ := exits_iff.mp hy
  rcases lt_or_gt_of_ne ne with l|l
  · exact c (carry l b)
  · exact a (carry l d)

theorem cuts (ν : History.Law) (i k : ℕ) :
    count ν i (k+1) + (exits ν i k).card = count ν i k + 1 := by
  have e : free ν i (k+1) = insert (k+1) (free ν i k ∩ free ν i (k+1)) := by
    ext x
    rw [Finset.mem_insert,Finset.mem_inter,free_iff,free_iff]
    constructor
    · rintro ⟨h,no⟩
      by_cases eq : x = k+1
      · exact Or.inl eq
      exact Or.inr ⟨⟨by omega,fun hit => no (carry (Nat.le_succ k) hit)⟩,h,no⟩
    · rintro (rfl|h)
      · refine ⟨le_rfl,?_⟩
        rintro ⟨u,lt,le,_⟩
        omega
      exact h.2
  have away : k+1 ∉ free ν i k ∩ free ν i (k+1) :=
    fun h => Nat.not_succ_le_self _ (free_iff.mp (Finset.mem_inter.mp h).1).1
  have sz := Finset.card_sdiff_add_card_inter (free ν i k) (free ν i (k+1))
  rw [population,population,congrArg Finset.card e,Finset.card_insert_of_notMem away]
  unfold exits
  exact_mod_cast (show (free ν i k ∩ free ν i (k+1)).card+1+
    (free ν i k \ free ν i (k+1)).card = (free ν i k).card+1 by omega)

/-- Charge the interval of actual survival. Birth and exit are
combined at their own radii before any sum or absolute value. -/
def flux (ν : History.Law) (i k : ℕ) :=
  radius (i+k+1) * (1 - ((exits ν i k).card : ℝ))

def inventory (ν : History.Law) (i k : ℕ) :=
  radius (i+k) * count ν i k

theorem recut (ν : History.Law) (i s r : ℕ) :
    costAt ν i (s+r) - costAt ν i s + inventory ν i (s+r) =
      inventory ν i s + ∑ j ∈ Finset.range r, flux ν i (s+j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    have step : costAt ν i (s+r+1) =
        costAt ν i (s+r) + tick (i+(s+r))*count ν i (s+r) := by
      unfold costAt
      rw [Finset.sum_range_succ]
      rfl
    rw [step]
    unfold inventory at ih ⊢
    rw [flux,tick,← Nat.add_assoc i (s+r) 1]
    linarith only [ih,congrArg (fun x : ℝ => radius (i+(s+r)+1)*x) (cuts ν i (s+r))]

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReCut
