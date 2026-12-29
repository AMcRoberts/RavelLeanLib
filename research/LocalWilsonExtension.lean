import research.LocalWilsonWindow

namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors
open LorentzChart PisotSpec.AdelicSadic Filter Topology
open scoped Classical
noncomputable section
variable {F : Family 4} (O : Observer F) (s : F.ι)

/-- Grow the observer's convex domain towards a later site without
introducing any earlier root. -/
def extendTo (h : ℕ) : Finset (Addr 4) :=
  O.domain ∪ O.domain.biUnion (fun a => Finset.Icc a (site O (h+1)))

theorem extend_mem (h : ℕ) (x : Addr 4) :
    x ∈ extendTo O h ↔ x ∈ O.domain ∨
      ∃ a ∈ O.domain, a ≤ x ∧ x ≤ site O (h+1) := by
  simp only [extendTo,Finset.mem_union,Finset.mem_biUnion,Finset.mem_Icc]

theorem extend_root (h : ℕ) {x : Addr 4} (hx : x ∈ extendTo O h) :
    ∃ a ∈ O.domain, a ≤ x := by
  rcases (extend_mem O h x).mp hx with e|⟨a,ha,le,_⟩
  · exact ⟨x,e,le_rfl⟩
  exact ⟨a,ha,le⟩

theorem extend_convex (h : ℕ) : ConvexCut (extendTo O h) := by
  intro a ha b hb y ay yb
  obtain ⟨u,hu,ua⟩ := extend_root O h ha
  apply (extend_mem O h y).mpr
  rcases (extend_mem O h b).mp hb with e|⟨_,_,_,le⟩
  · exact Or.inl (O.convex u hu b e y (ua.trans ay) yb)
  exact Or.inr ⟨u,hu,ua.trans ay,yb.trans le⟩

theorem extend_mono : Monotone (extendTo O) := by
  intro h q le x hx
  apply (extend_mem O q x).mpr
  rcases (extend_mem O h x).mp hx with e|⟨a,ha,ax,xe⟩
  · exact Or.inl e
  exact Or.inr ⟨a,ha,ax,xe.trans (walk_mono O.seed (word O).val (Nat.succ_le_succ le))⟩

theorem fixed_date {h q : ℕ} (le : h ≤ q) {x : Addr 4} (hx : x ∈ extendTo O h) :
    date (extendTo O q) F.ell x = date (extendTo O h) F.ell x := by
  have hq := extend_mono O le hx
  obtain ⟨a,ha,ax,ea⟩ := first_attained (extendTo O h) F.ell hx
  obtain ⟨b,hb,bx,eb⟩ := first_attained (extendTo O q) F.ell hq
  obtain ⟨c,hc,cb⟩ := extend_root O q hb
  have old : b ∈ extendTo O h :=
    extend_convex O h c ((extend_mem O h c).mpr (Or.inl hc)) x hx b cb bx
  have h1 := first_le (u := F.ell) (extend_mono O le ha) ax
  have h2 := first_le (u := F.ell) old bx
  unfold date
  exact congrArg (fun v => PisotSpec.NonunitReturnSeparation.observedLength F.ell x - v)
    (le_antisymm (h1.trans_eq ea.symm) (h2.trans_eq eb.symm))

def through (r : ℕ) := recut O (extendTo O r) (extend_convex O r)

theorem through_available (start : O.seed ∈ O.domain) (r : ℕ) (b : ℕ) (le : b ≤ r) :
    available (through O r) b := by
  have inWindow (j : ℕ) (hj : j ≤ r+1) : site O j ∈ extendTo O r :=
    (extend_mem O r _).mpr (Or.inr ⟨O.seed,start,walk_mono O.seed (word O).val (Nat.zero_le j),
      walk_mono O.seed (word O).val hj⟩)
  exact ⟨inWindow b (le.trans (Nat.le_succ _)),inWindow (b+1) (Nat.succ_le_succ le)⟩


#print axioms fixed_date
#print axioms through_available
end
end Foundations.Logic.Survival.ExactWilson.Local
