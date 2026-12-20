import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonEntry
/-! # Propagation from one visible Wilson edge -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
open WilsonTicks Passage
noncomputable section
open scoped Classical

variable {P : Target} {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

namespace Forest
variable (F : Forest P) (b : Fin F.roots)

variable (clock : Clock)

/-- A requested mark cannot occur before the first depleted diagonal. -/
theorem earliest (k : ℕ) (active : F.rankAt b clock i k ≤ k) :
    F.firstCut b clock i ≤ k := by
  let d := F.rankAt b clock i k
  let ex : ∃ d : ℕ, k < d ∨ F.released b clock d < radius (i+k) :=
    ⟨k+1,Or.inl (Nat.lt_succ_self _)⟩
  have low : F.released b clock d < radius (i+k) :=
    (Nat.find_spec ex).resolve_left active.not_gt
  have die : F.released b clock d < radius (i+d) :=
    low.trans_le (radius_anti (Nat.add_le_add_left active i))
  exact (Nat.find_min' (F.depleted b clock i) die).trans active

theorem rank_pos (fit : radius i ≤ traceRadius)
    (initial : traceRadius ≤ F.released b clock 0) (k : ℕ) :
    0 < F.rankAt b clock i k := by
  let ex : ∃ d : ℕ, k < d ∨ F.released b clock d < radius (i+k) :=
    ⟨k+1,Or.inl (Nat.lt_succ_self _)⟩
  change 0 < Nat.find ex
  apply Nat.pos_of_ne_zero
  intro eq
  have bad := Nat.find_spec ex
  rw [eq] at bad
  exact (bad.resolve_left (Nat.not_lt_zero k)).not_ge
    ((radius_anti (Nat.le_add_right i k)).trans (fit.trans initial))

/-- Recurrences of an already covered mark have no further price. -/
def fresh (i k : ℕ) : Prop :=
  F.rankAt b clock i k ≤ k ∧ ∀ l < k, F.rankAt b clock i l ≤ l →
    l - F.rankAt b clock i l < k - F.rankAt b clock i k

theorem first_fresh (i : ℕ) : F.fresh b clock i (F.firstCut b clock i) :=
  ⟨(F.first_rank b clock i).le,fun l lt act =>
    False.elim (lt.not_ge (F.earliest b clock l act))⟩

theorem read_records (fit : radius i ≤ traceRadius)
    (edges : ∀ k, F.fresh b clock i k →
      ∀ᶠ a in nested, Hit g slope m o i a (k - F.rankAt b clock i k) k) :
    F.reads b clock g slope m o i := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro act
    by_cases new : F.fresh b clock i k
    · exact edges k new
    obtain ⟨l,lk,active,ge⟩ := not_forall.mp (fun h => new ⟨act,h⟩) |>.imp fun _ h => by
      push Not at h
      exact h
    filter_upwards [ih l lk active] with a hit
    obtain ⟨u,ul,ok⟩ := native_prefix fit ge hit
    exact ⟨u,ul.trans lk,ok⟩

/-- A comparison of two raw insertions, at the same coupling and volume. -/
def gainAt (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i k : ℕ) (a : ℕ × ℕ) :=
  let N := m a.2
  let p := o a.1
  let j := k - F.rankAt b clock i k
  let n := i+(k-1)
  Real.exp (threshold (i+j+1)*tick n) * raw g slope N p (oddAddress N (radius n)) ≤
    raw g slope N p (oddAddress N (radius (n+1)))

theorem raw_reads (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (initial : traceRadius ≤ F.released b clock 0)
    (visible : ∀ᶠ a in nested, radius (F.firstCut b clock i - 1) ≤
      UV.sample g slope m o a (radius (i+(F.firstCut b clock i - 1))))
    (gain : ∀ k, F.fresh b clock i k → ∀ᶠ a in nested, F.gainAt b clock g slope m o i k a) :
    F.reads b clock g slope m o i := by
  let J := F.firstCut b clock i
  have single (k : ℕ) (new : F.fresh b clock i k)
      (vis : ∀ᶠ a in nested, radius (k-1) ≤ UV.sample g slope m o a (radius (i+(k-1)))) :
      ∀ᶠ a in nested, Hit g slope m o i a (k-F.rankAt b clock i k) k := by
    have pos := F.rank_pos b clock fit initial k
    have kp := pos.trans_le new.1
    filter_upwards [pair_eventually S.pair.axial
      ((radius_anti (Nat.le_add_right i (k-1))).trans fit) 1,vis,gain k new] with a ord low cmp
    refine ⟨k-1,by omega,by omega,ord.1,low,?_⟩
    simp only [UV.sample,atTime,read]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left cmp (sq_nonneg _)
  have baseHit := single J (F.first_fresh b clock i) visible
  have floor : radius J < size C.law (i+J) := by
    obtain ⟨_,yes,ok⟩ := (baseHit.and (grid_floor C hs fit _ _)).exists
    exact ok yes
  apply F.read_records b clock fit
  intro k fresh
  rcases (F.earliest b clock k fresh.1).eq_or_lt with eq|later
  · rw [← eq]
    exact baseHit
  apply single k fresh
  have le : J ≤ k-1 := by change J < k at later; omega
  have lt : radius (k-1) < S.timeRead (radius (i+(k-1))) := by
    rw [size_eq C] at floor
    exact (radius_anti le).trans_lt (floor.trans_le
      (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.add_le_add_left le i))).2)
  exact ((UV.fixed S.pair.axial (radius_positive _)
    ((radius_anti (Nat.le_add_right i (k-1))).trans_lt (fit.trans_lt radius_lt))).eventually
      (lt_mem_nhds lt)).mono fun _ h => le_of_lt h

theorem raw_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (strict : StrictMono clock.depth) (initial : traceRadius ≤ F.released b clock 0)
    (visible : ∀ᶠ a in nested, radius (F.firstCut b clock i - 1) ≤
      UV.sample g slope m o a (radius (i+(F.firstCut b clock i - 1))))
    (gain : ∀ k, F.fresh b clock i k → ∀ᶠ a in nested, F.gainAt b clock g slope m o i k a) :
    Starts g slope m o i ∧
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) :=
  F.carry b clock hg hs C fit strict initial
    (F.raw_reads b clock C hs fit initial visible gain)

end Forest
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
