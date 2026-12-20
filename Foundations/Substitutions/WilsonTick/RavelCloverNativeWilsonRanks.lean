import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonPassage

/-! # Reducing the conditioner to a first-payment histogram

A tick's visible history ends at its own band. Payment there is
absorbing. A tick whose observations end before payment may be
assigned to *any* later first payment. This distinction keeps the
cutoff from introducing spurious coincidences.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
open scoped Classical

variable {P : Target} {F : Forest P} {clock : Clock} {G : Grid} {d : ℕ}

namespace Forest
variable (F : Forest P)

def marked : ∀ d : ℕ, ∀ b : Fin F.roots, F.Index d b → ℕ → Prop
  | 0,b,j,_ => coincident (F.node 0 b j)
  | d+1,b,j,s => if s = d+1 then coincident (F.node (d+1) b j)
      else marked d b (F.parent d b j) s

theorem marked_here (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    F.marked d b j d ↔ coincident (F.node d b j) := by
  cases d <;> simp [marked]

theorem paid_child (d : ℕ) (b : Fin F.roots) (j : F.Index (d+1) b)
    (h : coincident (F.node d b (F.parent d b j))) :
    coincident (F.node (d+1) b j) := by
  obtain ⟨l,_,e⟩ := (F.parent_iff d b (F.parent d b j) j).mpr rfl
  apply child_coincident P.lengths h
  apply P.sigma.trapSub_mem P.lengths (zero_lt_one.trans P.pisot.2.1) (F.overlaps _ _ _)
  rw [e]
  exact List.get_mem _ _

theorem marked_later (d : ℕ) (b : Fin F.roots) (j : F.Index d b)
    {r s : ℕ} (rs : r ≤ s) (sd : s ≤ d) (h : F.marked d b j r) :
    F.marked d b j s := by
  induction d generalizing s with
  | zero => exact h
  | succ d ih =>
    rcases rs.eq_or_lt with e|l
    · exact e ▸ h
    have rd := l.trans_le sd
    rw [marked,if_neg rd.ne] at h
    rcases sd.eq_or_lt with e|lt
    · subst s
      apply (F.marked_here _ _ _).mpr
      apply F.paid_child
      exact (F.marked_here _ _ _).mp (ih _ (Nat.le_of_lt_succ rd) le_rfl h)
    rw [marked,if_neg lt.ne]
    exact ih _ rs (Nat.le_of_lt_succ lt) h

theorem history_iff (t : G.Tick) (b : Fin F.roots) (j : F.Index d b) :
    compatible F clock G d t b j ↔
      ∀ s : G.State, s.time = t → clock.depth s.rank ≤ d →
        (F.marked d b j (clock.depth s.rank) ↔ s.paid) := by
  induction d with
  | zero =>
    constructor
    · intro h s ts le
      exact h s ts (Nat.eq_zero_of_le_zero le)
    · intro h s ts e
      exact h s ts e.le
  | succ d ih =>
    rw [compatible,ih]
    constructor
    · rintro ⟨now,old⟩ s ts le
      rw [marked]
      split
      · rename_i e
        exact now s ts e
      · exact old s ts (by omega)
    · intro h
      constructor
      · intro s ts e
        have v := h s ts e.le
        rw [e,F.marked_here] at v
        exact v
      · intro s ts le
        have v := h s ts (le.trans (Nat.le_succ _))
        rwa [marked,if_neg (by omega : clock.depth s.rank ≠ d+1)] at v

def firstRank (clock : Clock) (G : Grid)
    (z : F.Leaf (lastDepth clock G)) : Fin (G.horizon+1) :=
  let hit := fun r => G.horizon ≤ r ∨ F.marked _ z.1 z.2 (clock.depth r)
  have ex : ∃ r, hit r := ⟨G.horizon,Or.inl le_rfl⟩
  ⟨Nat.find ex,Nat.lt_succ_of_le (Nat.find_min' ex (Or.inl le_rfl))⟩

theorem firstRank_iff (z : F.Leaf (lastDepth clock G)) (s : G.State) :
    (F.firstRank clock G z).val ≤ s.rank ↔
      F.marked _ z.1 z.2 (clock.depth s.rank) := by
  let hit := fun r => G.horizon ≤ r ∨ F.marked _ z.1 z.2 (clock.depth r)
  have ex : ∃ r, hit r := ⟨G.horizon,Or.inl le_rfl⟩
  change Nat.find ex ≤ s.rank ↔ _
  constructor
  · intro le
    rcases Nat.find_spec ex with last|h
    · exact False.elim ((s.born.trans_lt s.seen).not_ge (last.trans le))
    exact F.marked_later _ _ _ (clock.ordered le) (observed_depth clock s) h
  · exact fun h => Nat.find_min' ex (Or.inr h)

end Forest

namespace Grid
variable (G : Grid)

def stopsAt (t : G.Tick) : Fin (G.horizon+1) :=
  ⟨G.copies G.horizon t,Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))⟩

def paidWithin (t : G.Tick) : Prop := ∃ s : G.State, s.time = t ∧ s.paid

def eligible (t : G.Tick) : Finset (Fin (G.horizon+1)) :=
  if G.paidWithin t then {G.stopsAt t} else Finset.Ici (G.stopsAt t)

theorem rank_test (fit : radius G.start ≤ traceRadius) (s : G.State) :
    s.paid ↔ (G.stopsAt s.time).val ≤ s.rank := by
  change s.paid ↔ G.copies G.horizon s.time ≤ s.rank
  rw [← not_lt,Grid.rank_live fit s s.seen,not_not]

theorem eligible_iff (fit : radius G.start ≤ traceRadius) (t : G.Tick)
    (r : Fin (G.horizon+1)) :
    r ∈ G.eligible t ↔ ∀ s : G.State, s.time = t → (r.val ≤ s.rank ↔ s.paid) := by
  constructor
  · intro hr s ts
    have eq := G.rank_test fit s
    rw [ts] at eq
    rw [eligible] at hr
    split at hr
    · rw [Finset.mem_singleton.mp hr]
      exact eq.symm
    · rename_i no
      have miss : ¬ s.paid := fun h => no ⟨s,ts,h⟩
      have lt := lt_of_not_ge (mt eq.mpr miss)
      have le : G.stopsAt t ≤ r := Finset.mem_Ici.mp hr
      exact iff_of_false (lt.trans_le le).not_ge miss
  · intro h
    have lo : G.stopsAt t ≤ r := by
      by_contra! small
      have lt : r.val < G.copies G.horizon t := small
      obtain ⟨k,hk,band,rk⟩ := Grid.locate lt
      let s : G.State := ⟨t,k,r.val,band,hk,rk⟩
      exact (Grid.rank_live fit s hk).mp lt ((h s rfl).mp le_rfl)
    unfold eligible
    split
    · rename_i paid
      obtain ⟨s,ts,p⟩ := paid
      have v := (G.rank_test fit s).mp p
      rw [ts] at v
      let u : G.State := ⟨t,s.cut,(G.stopsAt t).val,ts ▸ s.located,s.seen,v.trans s.born⟩
      have up : u.paid := (G.rank_test fit u).mpr le_rfl
      exact Finset.mem_singleton.mpr (le_antisymm ((h u rfl).mpr up) lo)
    · exact Finset.mem_Ici.mpr lo

theorem laminar : Allocation.Laminar G.eligible := by
  intro t u
  unfold eligible
  split_ifs
  · by_cases h : G.stopsAt t = G.stopsAt u
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr (fun x hx hy => h ((Finset.mem_singleton.mp hx).symm.trans (Finset.mem_singleton.mp hy)))))
  · rcases le_total (G.stopsAt u) (G.stopsAt t) with h|h
    · exact Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_Ici.mpr h))
    · by_cases eq : G.stopsAt t = G.stopsAt u
      · exact Or.inl (by rw [eq]; simp)
      · right; right
        exact Finset.disjoint_left.mpr fun x hx hy => eq (le_antisymm h
          ((Finset.mem_singleton.mp hx) ▸ Finset.mem_Ici.mp hy))
  · by_cases h : G.stopsAt u ∈ Finset.Ici (G.stopsAt t)
    · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr h))
    · right; right
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact h ((Finset.mem_singleton.mp hy) ▸ hx)
  · rcases le_total (G.stopsAt t) (G.stopsAt u) with h|h
    · exact Or.inr (Or.inl fun _ hx => Finset.mem_Ici.mpr (h.trans (Finset.mem_Ici.mp hx)))
    · exact Or.inl fun _ hx => Finset.mem_Ici.mpr (h.trans (Finset.mem_Ici.mp hx))

end Grid

namespace Allocation
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]

def bins (p : J → B) (c : J → ℝ) (b : B) :=
  ∑ j ∈ Finset.univ.filter (fun j => p j = b), c j

omit [Fintype B] in
theorem bins_sum (p : J → B) (c : J → ℝ) (U : Finset B) :
    ∑ b ∈ U, bins p c b =
      ∑ j ∈ Finset.univ.filter (fun j => p j ∈ U), c j := by
  unfold bins
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem subset_capacity {R : I → Finset J} {c : J → ℝ}
    (tree : Laminar R) (nn : ∀ j, 0 ≤ c j)
    (mass : ∑ j, c j = ((Finset.univ : Finset I).card:ℝ))
    (cap : Capacity Finset.univ R c) (S : Finset I) (U : Finset J)
    (inside : ∀ i ∈ S, R i ⊆ U) : (S.card:ℝ) ≤ ∑ j ∈ U, c j := by
  obtain ⟨M,nonneg,unit,col,allowed⟩ := allocate R tree _ c nn mass cap
  have pay (i : I) (hi : i ∈ S) : ∑ j ∈ U, M i j = 1 := by
    rw [← unit _ (Finset.mem_univ i)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ out
    exact le_antisymm (le_of_not_gt fun h => out (inside i hi (allowed i j h))) (nonneg i j)
  calc
    _ = ∑ _i ∈ S, (1:ℝ) := by simp
    _ = ∑ i ∈ S, ∑ j ∈ U, M i j := Finset.sum_congr rfl fun i hi => (pay i hi).symm
    _ = ∑ j ∈ U, ∑ i ∈ S, M i j := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun k _ _ => nonneg k j)).trans_eq (col j)

/-- Grouping by first-payment rank is lossless, including ranks with
no terminal occurrence. -/
theorem group_iff (p : J → B) (c : J → ℝ) (R : I → Finset J) (T : I → Finset B)
    (hr : Laminar R) (ht : Laminar T) (nn : ∀ j, 0 ≤ c j)
    (same : ∀ i j, j ∈ R i ↔ p j ∈ T i)
    (mass : ∑ j, c j = ((Finset.univ : Finset I).card:ℝ)) :
    Capacity Finset.univ R c ↔ Capacity Finset.univ T (bins p c) := by
  have size : ∑ b, bins p c b = ((Finset.univ : Finset I).card:ℝ) := by
    simpa only [Finset.mem_univ,Finset.filter_true] using
      (bins_sum p c Finset.univ).trans (by simpa using mass)
  have nonneg (b) : 0 ≤ bins p c b := Finset.sum_nonneg fun j _ => nn j
  constructor
  · intro h i _
    rw [bins_sum]
    apply subset_capacity hr nn mass h
    intro t hsub j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hsub).2
      ((same t j).mp hj)⟩
  · intro h i _
    let S := Finset.univ.filter fun t => R t ⊆ R i
    let U := S.biUnion T
    have a := subset_capacity ht nonneg size h S U
      (fun t ht b hb => Finset.mem_biUnion.mpr ⟨t,ht,hb⟩)
    rw [bins_sum] at a
    refine a.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => nn j))
    intro j hj
    obtain ⟨t,ht,hj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hj).2
    exact (Finset.mem_filter.mp ht).2 ((same t j).mpr hj)

end Allocation

theorem rank_compatibility (fit : radius G.start ≤ traceRadius)
    (t : G.Tick) (z : F.Leaf (lastDepth clock G)) :
    z ∈ F.allowed clock G (lastDepth clock G) t ↔
      F.firstRank clock G z ∈ G.eligible t := by
  rw [Forest.allowed_iff,F.history_iff,G.eligible_iff fit]
  constructor
  · intro h s ts
    exact (F.firstRank_iff z s).trans (h s ts (observed_depth clock s))
  · intro h s ts _
    exact (F.firstRank_iff z s).symm.trans (h s ts)

def histogram (F : Forest P) (scale : Fin F.roots → ℝ) (clock : Clock) (G : Grid) :=
  Allocation.bins (F.firstRank clock G) (F.supply scale (lastDepth clock G))

theorem fits_iff_ranks (fit : radius G.start ≤ traceRadius)
    {scale : Fin F.roots → ℝ} (hn : ∀ b, 0 ≤ scale b) :
    Fits F scale clock G (lastDepth clock G) ↔
      (∑ z, F.supply scale (lastDepth clock G) z) = (G.denominator:ℝ) ∧
      Allocation.Capacity Finset.univ G.eligible (histogram F scale clock G) := by
  unfold Fits
  refine and_congr_right fun total => ?_
  apply Allocation.group_iff _ _ _ _ (F.laminar _ _ _) G.laminar
    (Forest.supply_nonneg hn) (rank_compatibility fit)
  simpa [Grid.Tick] using total


/-- Native demand at one payment rank. At the endpoint H a censored
history of full length also has only one admissible bin. -/
def Grid.exactDemand (G : Grid) (r : Fin (G.horizon+1)) : ℕ :=
  (Finset.univ.filter fun t => G.stopsAt t = r ∧
    (G.paidWithin t ∨ r.val = G.horizon)).card

def Grid.tailDemand (G : Grid) (r : Fin (G.horizon+1)) : ℕ :=
  (Finset.univ.filter fun t => r ≤ G.stopsAt t).card

theorem Grid.subset_tail (G : Grid) (t : G.Tick) (r : Fin (G.horizon+1)) :
    G.eligible t ⊆ Finset.Ici r ↔ r ≤ G.stopsAt t := by
  unfold eligible
  split
  · simp
  · constructor
    · intro h
      exact Finset.mem_Ici.mp (h (Finset.mem_Ici.mpr le_rfl))
    · exact fun le _ hx => Finset.mem_Ici.mpr (le.trans (Finset.mem_Ici.mp hx))

theorem Grid.subset_bin (G : Grid) (t : G.Tick) (r : Fin (G.horizon+1)) :
    G.eligible t ⊆ {r} ↔ G.stopsAt t = r ∧
      (G.paidWithin t ∨ r.val = G.horizon) := by
  unfold eligible
  split
  · rename_i h
    simp [h]
  · rename_i h
    constructor
    · intro sub
      have e : G.stopsAt t = r := Finset.mem_singleton.mp (sub (Finset.mem_Ici.mpr le_rfl))
      let last : Fin (G.horizon+1) := ⟨G.horizon,Nat.lt_succ_self _⟩
      have le : G.stopsAt t ≤ last := Nat.le_of_lt_succ (G.stopsAt t).isLt
      have eq : last = r := Finset.mem_singleton.mp (sub (Finset.mem_Ici.mpr le))
      exact ⟨e,Or.inr (congrArg Fin.val eq.symm)⟩
    · rintro ⟨e,cond⟩ u hu
      have last := cond.resolve_left h
      have le := Finset.mem_Ici.mp hu
      rw [e] at le
      exact Finset.mem_singleton.mpr (le_antisymm
        (show u.val ≤ r.val by rw [last]; exact Nat.le_of_lt_succ u.isLt) le)

theorem Grid.scalar_test (G : Grid) (c : Fin (G.horizon+1) → ℝ)
    (nn : ∀ r, 0 ≤ c r) (mass : ∑ r, c r = (G.denominator:ℝ)) :
    Allocation.Capacity Finset.univ G.eligible c ↔
      (∀ r, (G.exactDemand r : ℝ) ≤ c r) ∧
      ∀ r, (G.tailDemand r : ℝ) ≤ ∑ j ∈ Finset.Ici r, c j := by
  have size : ∑ r, c r = ((Finset.univ : Finset G.Tick).card:ℝ) := by
    simpa [Tick] using mass
  constructor
  · intro cap
    have one (U : Finset (Fin (G.horizon+1))) :
        (((Finset.univ.filter fun t => G.eligible t ⊆ U).card):ℝ) ≤ ∑ r ∈ U, c r :=
      Allocation.subset_capacity G.laminar nn size cap _ U
        (fun _ h => (Finset.mem_filter.mp h).2)
    constructor
    · intro r
      simpa only [G.subset_bin,Finset.sum_singleton,exactDemand] using one {r}
    · intro r
      simpa only [G.subset_tail,tailDemand] using one (Finset.Ici r)
  · rintro ⟨exactPay,tailPay⟩ t _
    have e : G.eligible t = {G.stopsAt t} ∨ G.eligible t = Finset.Ici (G.stopsAt t) := by
      unfold eligible
      split <;> simp
    rcases e with h|h
    · rw [h]
      simp only [G.subset_bin,Finset.sum_singleton]
      exact exactPay _
    · rw [h]
      simp only [G.subset_tail]
      exact tailPay _

def RankTest (F : Forest P) (scale : Fin F.roots → ℝ) (clock : Clock) (G : Grid) :=
  let c := histogram F scale clock G
  (∑ r, c r) = (G.denominator:ℝ) ∧
  (∀ r, (G.exactDemand r : ℝ) ≤ c r) ∧
  (∀ r, (G.tailDemand r : ℝ) ≤ ∑ j ∈ Finset.Ici r, c j)

theorem rank_test_iff (fit : radius G.start ≤ traceRadius)
    {scale : Fin F.roots → ℝ} (hn : ∀ b, 0 ≤ scale b) :
    Fits F scale clock G (lastDepth clock G) ↔ RankTest F scale clock G := by
  rw [fits_iff_ranks fit hn]
  have eq : (∑ r, histogram F scale clock G r) =
      ∑ z, F.supply scale (lastDepth clock G) z := by
    unfold histogram
    rw [Allocation.bins_sum]
    simp
  have pos (r) : 0 ≤ histogram F scale clock G r :=
    Finset.sum_nonneg fun _ _ => Forest.supply_nonneg hn _
  unfold RankTest
  dsimp only
  rw [← eq]
  exact and_congr_right fun mass => G.scalar_test _ pos mass

theorem feasible_iff_rank_test (P : Target) (clock : Clock)
    (G : Grid) (fit : radius G.start ≤ traceRadius) :
    Feasible P clock G ↔
      ∃ (F : Forest P) (scale : Fin F.roots → ℝ), (∀ b, 0 ≤ scale b) ∧
        RankTest F scale clock G :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun hn => rank_test_iff fit hn

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
