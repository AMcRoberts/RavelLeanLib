import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonAllocation
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingSurvivors

/-! # Clock progress forced by a Wilson payment

A bounded set of waiting ages is already funded. Otherwise, starting
from one observed payment, every sufficiently high rank separates a
paid and an unpaid observation at a common tick on one actual grid.
The conditioner must advance there. No quantitative lower bound on its
clock is an input.
-/

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested)
open UV.Recut UV.Recut.SpectralBalance
open WilsonTicks Passage
noncomputable section
open scoped Classical

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

theorem Plan.forces_advance {P : Target} {clock : Clock} {G : Grid}
    (plan : Plan P clock G) (s : G.State) (h : s.rank < s.cut)
    (live : ¬ s.paid) (paid : (s.advance h).paid) :
    clock.depth s.rank < clock.depth (s.rank+1) := by
  apply lt_of_le_of_ne (clock.ordered (Nat.le_succ _))
  intro eq
  have l := plan.payment_read s
  have r := plan.payment_read (s.advance h)
  rw [if_neg live,eq] at l
  rw [if_pos paid] at r
  exact one_ne_zero (l.symm.trans r)

/-- Take the first failed mark in the diagonal sequence of tests
(j,j+r). The preceding success persists at the new cut. -/
theorem frontier_step {P : Target} {clock : Clock} {G : Grid}
    (plan : Plan P clock G) (r J : ℕ) (extent : J+r < G.horizon)
    (start : Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index 0 r)
    (stop : ¬ Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index J (J+r))
    (resolved : ∀ j ≤ J, ∃ t : G.Tick, G.band t (j+r)) :
    clock.depth r < clock.depth (r+1) := by
  let pass := fun j => Hit G.group G.slope G.meshOrder G.volumeOrder
    G.start G.index j (j+r)
  have ex : ∃ j, ¬ pass j := ⟨J,stop⟩
  have top : Nat.find ex ≤ J := Nat.find_min' ex stop
  have miss := Nat.find_spec ex
  have zero : pass 0 := by simpa only [pass,Nat.zero_add] using start
  have pos : 0 < Nat.find ex := Nat.pos_of_ne_zero fun e =>
    miss (by rw [e]; exact zero)
  let j := Nat.find ex - 1
  have atj : j+1 = Nat.find ex := by unfold j; omega
  have prev : pass j := not_not.mp (Nat.find_min ex (by omega : j < Nat.find ex))
  rw [← atj] at miss
  obtain ⟨t,loc⟩ := resolved (j+1) (by omega)
  let s : G.State := ⟨t,j+1+r,r,loc,by omega,by omega⟩
  have h : s.rank < s.cut := by change r < j+1+r; omega
  apply plan.forces_advance s h
  · have mark : s.mark = j+1 := by unfold Grid.State.mark; dsimp [s]; omega
    unfold Grid.State.paid
    rw [mark]
    exact miss
  · have mark : (s.advance h).mark = j := by
      unfold Grid.State.mark
      dsimp [Grid.State.advance,s]
      omega
    unfold Grid.State.paid
    rw [mark]
    obtain ⟨k,lt,e⟩ := prev
    exact ⟨k,by change k < j+1+r; omega,e⟩

/-- There is only one finite window to resolve for each requested rank.
Its end is fixed before taking either the volume or mesh limit. -/
theorem rank_progress (C : Record A W S row base rows) (hs : 0 < slope)
    (c : WilsonConditioner g slope m o i)
    (large : ¬ BddAbove (Set.range (costAt C.law i)))
    {r : ℕ} (start : ∃ᶠ a in nested, Hit g slope m o i a 0 r) :
    c.clock.depth r < c.clock.depth (r+1) := by
  have late : ∃ j, ¬ caught C.law i j (j+(r+1)+1) := by
    by_contra! all
    have age := depth_iff.mpr all
    have cap := pay_of_count C.law i (by positivity) (depth_count age)
    exact large ⟨_,by rintro _ ⟨K,rfl⟩; exact cap K⟩
  obtain ⟨j,miss⟩ := late
  have absent : ∀ᶠ a in nested, ¬ Hit g slope m o i a (j+1) (j+1+r) := by
    filter_upwards [grid_parent C hs c.fit j (j+1+r)] with a parent hit
    exact miss (by rw [show j+(r+1)+1 = j+1+r+1 by omega]; exact parent hit)
  have bands : ∀ᶠ a in nested, ∀ u ≤ j+1,
      ∃ t : (⟨g,slope,m,o,i,a,j+1+r+1⟩ : Grid).Tick,
        Grid.band (⟨g,slope,m,o,i,a,j+1+r+1⟩ : Grid) t (u+r) := by
    have each (u : ℕ) := pair_eventually S.pair.axial
      ((radius_anti (Nat.le_add_right i (u+r))).trans c.fit) 1
    filter_upwards [(eventually_all_finset (Finset.range (j+2))).mpr
      (fun u _ => each u)] with a pairs u le
    have h := (pairs u (Finset.mem_range.mpr (by omega))).2.1
    have lt : addr (m a.2) i (u+r+1) < addr (m a.2) i (u+r) := by
      unfold addr
      rw [← Nat.add_assoc i]
      exact h
    have bd := address_fit (N := m a.2) (radius_positive (i+(u+r)))
      ((radius_anti (Nat.le_add_right i (u+r))).trans c.fit)
    exact ⟨⟨_,lt.trans_le bd⟩,le_rfl,lt⟩
  obtain ⟨a,first,notLast,located,⟨plan⟩⟩ :=
    (start.and_eventually (absent.and (bands.and (c.plans (j+1+r+1))))).exists
  exact frontier_step plan r (j+1) (Nat.lt_succ_self _) first notLast located

theorem Clock.pays_of_eventual (clock : Clock) {b : ℕ}
    (advance : ∀ r ≥ b, clock.depth r < clock.depth (r+1)) : clock.pays := by
  intro L lp q qn lt
  have progress (n : ℕ) : n ≤ clock.depth (n+b) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Nat.succ_add]
      exact Nat.succ_le_of_lt (ih.trans_lt (advance (n+b) (Nat.le_add_left _ _)))
  let identity : Clock := ⟨id,rfl,monotone_id,tendsto_id⟩
  have pay := identity.pays_of_strict strictMono_id L lp q qn lt
  apply (summable_nat_add_iff b).mp
  exact Summable.of_nonneg_of_le (fun _ => pow_nonneg qn _)
    (fun k => pow_le_pow_of_le_one qn lt.le (Nat.div_le_div_right (progress k))) pay

theorem from_one_passage (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (c : WilsonConditioner g slope m o i)
    {r : ℕ} (start : ∃ᶠ a in nested, Hit g slope m o i a 0 r) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d) := by
  by_cases paid : BddAbove (Set.range (costAt C.law i))
  · exact (Transport.adaptive_complete hg hs C c.fit).mp
      ((Transport.adaptive_iff C c.fit).mp paid)
  have advance (n : ℕ) (le : r ≤ n) : c.clock.depth n < c.clock.depth (n+1) := by
    apply rank_progress C hs c paid
    apply start.mono
    rintro a ⟨h,lt,witness⟩
    exact ⟨h,lt.trans_le le,witness⟩
  exact series hg hs C c (c.clock.pays_of_eventual advance)

/-- With a conditioner in hand the all-rank conclusion is equivalent to
seeing the first mark pass once at a fixed finite horizon on the
ordered grids. The forward implication does not use the conditioner. -/
theorem one_passage_iff (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (c : WilsonConditioner g slope m o i) :
    (∃ r, ∃ᶠ a in nested, Hit g slope m o i a 0 r) ↔
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d) := by
  constructor
  · rintro ⟨r,h⟩
    exact from_one_passage hg hs C c h
  · rintro ⟨pay,_⟩
    obtain ⟨k,hk⟩ := Survivor.every_exit C c.fit ((Survivor.swap C.law i).mp pay) 0
    exact ⟨k+1,(caught_placed C c.fit (ReCut.exits_iff.mp hk).2).frequently⟩

/-- Starting only with the finite capacity inequalities, construct
the plan, obtain clock progress from the grid, and apply the Pisot
decay theorem. The finite witness is a comparison of original reads. -/
theorem finite_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (P : Target) (clock : Clock)
    (grids : ∀ K : ℕ, ∀ᶠ a in nested, Feasible P clock ⟨g,slope,m,o,i,a,K⟩)
    (h : ℕ) (visible : radius h < S.timeRead (radius (i+h)))
    (gain : Real.exp (threshold (i+0+1) * tick (i+h)) * S.timeRead (radius (i+h)) <
      S.timeRead (radius (i+h+1))) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d) := by
  have paid : caught C.law i 0 (h+1) := by
    refine ⟨h,Nat.lt_succ_self h,Nat.zero_le h,?_,?_⟩
    · rwa [size_eq C]
    · rwa [size_eq C,size_eq C]
  exact from_one_passage hg hs C (ofFeasible P clock fit grids)
    (caught_placed C fit paid).frequently

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
