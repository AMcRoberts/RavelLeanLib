import Mathlib

/-! Exact counts for ordered residue records across consecutive source blocks.
The only terms that can change under concatenation are the records crossing
the join. This is independent of the agreement or disagreement of any paired
source histories. -/

namespace PisotSpec.OrderedResidueMargins

variable {V : Type*}

def recordCount (width : ℕ) (accept : List V → Bool) (word : List V) : ℕ :=
  ∑ i ∈ Finset.range (word.length+1-width),
    if accept ((word.drop i).take width) then 1 else 0

/-- Each join contributes at most width minus one additional full
records. The original counts on both blocks are preserved exactly. -/
theorem recordCount_append (width : ℕ) (positive : 0 < width)
    (accept : List V → Bool) (u v : List V) :
    ∃ extra ≤ width-1,
      recordCount width accept (u++v) =
        recordCount width accept u + recordCount width accept v + extra := by
  let a := u.length+1-width
  let b := v.length+1-width
  let total := u.length+v.length+1-width
  let cut := min u.length total
  let middle := cut-a
  have cuts : a+middle+b = total := by
    dsimp only [a,middle,cut,b,total]
    omega
  have last : b = 0 ∨ a+middle = u.length := by
    dsimp only [a,middle,cut,b,total]
    omega
  have internal (i : ℕ) (hi : i < a) :
      ((u++v).drop i).take width = (u.drop i).take width := by
    have limit : i+width ≤ u.length := by dsimp [a] at hi; omega
    rw [List.drop_append]
    have length : i ≤ u.length := by omega
    rw [Nat.sub_eq_zero_of_le length,List.drop_zero]
    apply List.take_append_of_le_length
    simp only [List.length_drop]
    omega
  let sample (i : ℕ) := if accept (((u++v).drop i).take width) then (1 : ℕ) else 0
  let extra := ∑ i ∈ Finset.range middle, sample (a+i)
  have inside : (∑ i ∈ Finset.range a, sample i) = recordCount width accept u := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [sample, internal i (Finset.mem_range.mp hi)]
  have after : (∑ i ∈ Finset.range b, sample (a+middle+i)) = recordCount width accept v := by
    rcases last with empty | align
    · change _ = ∑ i ∈ Finset.range b, _
      rw [empty]
      simp
    · change _ = ∑ i ∈ Finset.range b, _
      rw [align]
      apply Finset.sum_congr rfl
      intro i _
      have cutHere : (u++v).drop (u.length+i) = v.drop i := by
        rw [List.drop_append]
        simp
      simp only [sample,cutHere]
  have bounded : extra ≤ width-1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range middle, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [sample]
        split <;> omega
      _ = middle := by simp
      _ ≤ width-1 := by dsimp only [middle,cut,a,total]; omega
  refine ⟨extra,bounded,?_⟩
  conv_lhs => simp only [recordCount,List.length_append]
  change (∑ i ∈ Finset.range total, sample i) = _
  rw [← cuts, Finset.sum_range_add, Finset.sum_range_add, inside, after]
  change _ + extra + _ = _
  omega

/-- Over a stack of blocks all geometric corrections are confined
to the individual joins. This estimate permits arbitrary internal
record counts in each source block. -/
theorem recordCount_flatten (width : ℕ) (positive : 0 < width)
    (accept : List V → Bool) (blocks : List (List V)) :
    ∃ extra ≤ (blocks.length-1)*(width-1),
      recordCount width accept blocks.flatten =
        (blocks.map (recordCount width accept)).sum + extra := by
  induction blocks with
  | nil =>
    refine ⟨0,by simp,?_⟩
    simp [recordCount, Nat.sub_eq_zero_of_le (show 1 ≤ width by omega)]
  | cons b rest ih =>
    cases rest with
    | nil => exact ⟨0,by simp,by simp⟩
    | cons c tail =>
      obtain ⟨extra,bound,eq⟩ := ih
      obtain ⟨join,joinBound,joinEq⟩ :=
        recordCount_append width positive accept b (c::tail).flatten
      refine ⟨join+extra,?_ ,?_⟩
      · simp only [List.length_cons,Nat.add_sub_cancel] at bound ⊢
        rw [Nat.add_mul]
        omega
      · simp only [List.flatten_cons,List.map_cons,List.sum_cons] at eq ⊢
        simp only [List.flatten_cons] at joinEq
        rw [joinEq]
        rw [eq]
        omega

/-- Once boundary records are inherited from the first and last
children, their joint evolution has a common eventual period.
Every contribution that reads only these two arrays inherits it. -/
theorem endpoint_forcing_eventually_periodic {A W K : Type*} [Finite A]
    (first last : A → A) (leftRecord rightRecord : A → W)
    (force : (A → W) → (A → W) → K) :
    ∃ start period : ℕ, 0 < period ∧ ∀ t,
      force (leftRecord ∘ first^[start+t+period]) (rightRecord ∘ last^[start+t+period]) =
        force (leftRecord ∘ first^[start+t]) (rightRecord ∘ last^[start+t]) := by
  let ends (r : ℕ) := (first^[r],last^[r])
  obtain ⟨u,v,different,equal⟩ := Finite.exists_ne_map_eq_of_infinite ends
  have sorted : ∃ r s : ℕ, r < s ∧ ends r = ends s := by
    rcases lt_or_gt_of_ne different with h | h
    · exact ⟨u,v,h,equal⟩
    · exact ⟨v,u,h,equal.symm⟩
  obtain ⟨r,s,lt,same⟩ := sorted
  refine ⟨r,s-r,by omega,?_⟩
  intro t
  have phase : r+t+(s-r) = s+t := by omega
  have firstEq : first^[r] = first^[s] := congrArg Prod.fst same
  have lastEq : last^[r] = last^[s] := congrArg Prod.snd same
  rw [phase,Function.iterate_add first,Function.iterate_add last,← firstEq,← lastEq,
    ← Function.iterate_add first,← Function.iterate_add last]

/-- Periodic join contributions can be summed exactly in the
Perron field once the chosen residue records are long enough that their
prefix and suffix repeat. This identity is independent of any order
on the field and avoids a limiting numerical estimate. -/
theorem periodic_forcing_exact {K : Type*} [Field K]
    (beta : K) (f force : ℕ → K) (period : ℕ)
    (step : ∀ t, f (t+1) = beta * f t + force t)
    (periodic : ∀ t, force (t+period) = force t)
    (nontrivial : beta^period ≠ 1) :
    ∃ correction : K, ∀ t,
      f (t*period) + correction =
        (beta^period)^t * (f 0 + correction) := by
  have run : ∀ r, ∃ forcing : ℕ → K,
      (∀ t, f (t+r) = beta^r * f t + forcing t) ∧
      (∀ t, forcing (t+period) = forcing t) := by
    intro r
    induction r with
    | zero => exact ⟨fun _ => 0, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨g,path,cycle⟩ := ih
      refine ⟨fun t => beta * g t + force (t+r), ?_, ?_⟩
      · intro t
        rw [show t+(r+1) = t+r+1 by omega, step, path, pow_succ]
        ring
      · intro t
        change beta * g (t+period) + force (t+period+r) = beta * g t + force (t+r)
        rw [cycle, show t+period+r = t+r+period by omega, periodic]
  obtain ⟨g,path,cycle⟩ := run period
  have stationary (t : ℕ) : g (t*period) = g 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t+1)*period = t*period+period by rw [Nat.add_mul,one_mul],cycle,ih]
  let rate := beta^period
  let correction := g 0 / (rate-1)
  have balances : g 0 = (rate-1) * correction := by
    have nonzero : rate-1 ≠ 0 := sub_ne_zero.mpr nontrivial
    dsimp only [correction]
    field_simp
  refine ⟨correction,?_⟩
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show (t+1)*period = t*period+period by rw [Nat.add_mul,one_mul],
      path, stationary]
    change rate * f (t*period) + g 0 + correction =
      rate^(t+1) * (f 0 + correction)
    change f (t*period) + correction = rate^t * (f 0 + correction) at ih
    rw [balances,pow_succ',mul_assoc,← ih]
    ring

end PisotSpec.OrderedResidueMargins
