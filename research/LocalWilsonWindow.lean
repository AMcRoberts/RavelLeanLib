import research.LocalWilsonGeometry

/-! Finite observing windows on a fixed decoded trajectory. The second
cone changes the receiver's clock origin at the requested step. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors
open LorentzChart PisotSpec PisotSpec.NonunitReturnSeparation
open Foundations.Substitutions.Bell.FaceRace
open PisotSpec.AdelicSadic Filter Topology
open scoped Classical
noncomputable section
variable {F : Family 4} (O : Observer F) (s : F.ι)

def recut (D : Finset (Addr 4)) (cut : ConvexCut D) : Observer F :=
  { O with domain := D, convex := cut }

/-- The same seed, axis, directive sequence and hidden point suffice at
every finite horizon. No change to the decoded word is used. -/
theorem delayed_window (r : ℕ) :
    ∃ D : Finset (Addr 4), ∃ cut : ConvexCut D,
      let P := recut O D cut
      word P = word O ∧ (∀ b ≤ r, available P b) ∧
      incoming D F.ell (site P r) (site P (r+1)) < date D F.ell (site P (r+1)) := by
  let x := site O (r+1)
  let p := site O r
  let i := (word O).val (r:ℤ)
  have edge : x = p + Pi.single i 1 := rfl
  obtain ⟨j,ne⟩ := exists_ne i
  have pos (a) : 0 < F.ell a := (F.lengths (O.seq 0)).1 a
  obtain ⟨m,hm⟩ := exists_nat_gt ((observedLength F.ell x - observedLength F.ell O.seed) / F.ell j)
  have long := (div_lt_iff₀ (pos j)).mp hm
  let z := x - Pi.single j (m:ℤ)
  let D := twoCones O.seed z x
  have mono : Monotone (site O) := walk_mono O.seed (word O).val
  have mem (a : ℕ) (ha : a ≤ r+1) : site O a ∈ D :=
    Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨mono (Nat.zero_le a),mono ha⟩))
  have zx : z ≤ x := sub_le_self _ (by
    intro a
    simp only [Pi.single_apply,Pi.zero_apply]
    split
    · exact Int.natCast_nonneg _
    exact le_rfl)
  have zp : ¬ z ≤ p := by
    intro le
    have e := le i
    simp [z,edge,Pi.single_eq_of_ne (Ne.symm ne)] at e
  have zh : z ∈ D := Finset.mem_union.mpr (.inr (Finset.mem_Icc.mpr ⟨le_rfl,zx⟩))
  have early : observedLength F.ell z < observedLength F.ell O.seed := by
    have unit : observedLength F.ell (Pi.single j (m:ℤ)) = m * F.ell j := by
      simp [observedLength,Pi.single_apply,mul_comm]
    unfold z
    rw [AncestryMemory.difference,unit]
    exact sub_lt_comm.mp long
  have origin : observedLength F.ell O.seed ≤ firstHeight D F.ell p := by
    obtain ⟨a,ha,ap,e⟩ := first_attained D F.ell (mem r (Nat.le_succ _))
    rw [e]
    rcases Finset.mem_union.mp ha with lo|hi
    · exact (height_strict pos).monotone (Finset.mem_Icc.mp lo).1
    exact (zp ((Finset.mem_Icc.mp hi).1.trans ap)).elim
  refine ⟨D,two_convex _ _ _,?_⟩
  intro P
  refine ⟨rfl,fun b hb => ⟨mem b (hb.trans (Nat.le_succ _)),mem _ (Nat.succ_le_succ hb)⟩,?_⟩
  change incoming D F.ell p x < date D F.ell x
  rw [incoming,date,date,show ∀ a b c : ℝ, a - b + (c-a) = c-b from by intros; abel]
  exact sub_lt_sub_left (((first_le zh zx).trans_lt early).trans_le origin) _

theorem endpoints_distinct (r : ℕ) (h : available O r)
    (delay : incoming O.domain F.ell (site O r) (site O (r+1)) <
      date O.domain F.ell (site O (r+1))) (k : ℕ) :
    let a := receive O r h
    let start := event O s k a.enter
    let finish := event O s k a
    spatial finish = spatial start ∧ time start < time finish ∧
    arrived O s k r start ∧ ¬ heard O s k r start ∧ heard O s k r finish := by
  intro a start finish
  have dt : time start < time finish := by
    unfold start finish event
    rw [pos_time,pos_time]
    exact mul_lt_mul_of_pos_left delay (pow_pos (zero_lt_one.trans F.pisot.2.1) _)
  refine ⟨(endpoints O s k a).1,dt,arrival_at_entry O s k r h,?_,heard_at_consumption O s k r h⟩
  intro hit
  exact delay.ne ((at_receiver O s k r h a.enter rfl).mp hit)

#print axioms delayed_window
#print axioms endpoints_distinct
end
end Foundations.Logic.Survival.ExactWilson.Local
