import Foundations.Substitutions.Evolution.RouteContinuity

/-! Internal observation by actual cell events and the lifetime of an incoming
face. A once-completed root is a control preparation, not a change of dynamics. -/
namespace Foundations.Substitutions.Evolution.InternalObserver
open CausalSectors BoundaryClock CarrierEntry CarrierFeedback AncestryMemory
open RetainedDelay PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {x p q c a b : Addr n} {σ : Subst n} {β : ℝ}

/-- Operational test of control. Only the source setting the date can
change that date when it is precompleted with no pending travel. -/
theorem responds (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hx : x ∈ S.erase b) :
    date (S.erase b) u x < date S u x ↔ origin S u x = b := by
  constructor
  · intro lt
    exact shared_origin (Finset.erase_subset _ _) (fun z hz ne => Finset.mem_erase.mpr ⟨ne,hz⟩)
      hx (sub_pos.mpr lt)
  · intro hit
    obtain ⟨r,m,rx,e⟩ := first_attained _ u hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp m
    have lo := first_le (u:=u) mem rx
    have neq : firstHeight S u x ≠ observedLength u r := by
      intro h
      have eq := (origin_spec u (Finset.mem_erase.mp hx).2).2.2.symm.trans h
      exact ne ((RefinementClock.time_injective det pol cost eq).symm.trans hit)
    unfold date
    rw [e]
    exact sub_lt_sub_left (lt_of_le_of_ne lo neq) _

theorem unchanged (other : origin S u x ≠ b) (hx : x ∈ S.erase b) :
    date (S.erase b) u x = date S u x := by
  unfold date
  rw [CarrierSwitch.advance_one b hx, if_neg other]

/-- A child of the exchange site carries the same source exactly when
the incoming edge is tight. -/
theorem branch (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hx : x ∈ S) (hp : p ∈ S)
    (i : Fin n) (e : p = x + Pi.single i 1) :
    origin S u p = origin S u x ↔ date S u p = date S u x + u i := by
  rw [eq_comm, ← winning_origin det pol cost hp x,via_parent hx]
  have h : observedLength u p = observedLength u x + u i := by rw [e,weight_step]
  rw [h,add_sub_cancel_left,eq_comm]

/-- The incident mark and the mark actually re-emitted at the join
recover the full source difference, in integer coordinates. -/
theorem read_vector (hp : p ∈ S) (j : Fin n) (edge : c = p + Pi.single j 1) :
    history S u c - mark S u p j = origin S u p - origin S u c := by
  rw [mark,if_pos hp,history,history,edge]
  abel

/-- The same difference is observable by the duration from opening to
consumption, after subtracting the intrinsic directional travel cost. -/
theorem read_duration (hp : p ∈ S) (hc : c ∈ S)
    (j : Fin n) (edge : c = p + Pi.single j 1) :
    (date S u c - date S u p) - u j =
      observedLength u (origin S u p - origin S u c) := by
  have h : observedLength u c = observedLength u p + u j := by rw [edge,weight_step]
  rw [difference,date,date,(origin_spec u hc).2.2,(origin_spec u hp).2.2]
  linarith

theorem exact_decode (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hp : p ∈ S) (hc : c ∈ S)
    (j : Fin n) (edge : c = p + Pi.single j 1) (d : Addr n) :
    observedLength u d = (date S u c - date S u p) - u j ↔
    d = origin S u p - origin S u c := by
  rw [read_duration hp hc j edge,(RefinementClock.time_injective det pol cost).eq_iff]

/-- Where a higher source wins the branch but loses the join, changing
that source changes the face lifetime while leaving consumption fixed. -/
theorem split_response (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hp : p ∈ S.erase b) (hc : c ∈ S.erase b)
    (wins : origin S u p = b) (loses : origin S u c ≠ b) :
    date (S.erase b) u c = date S u c ∧
    date S u c - date S u p < date (S.erase b) u c - date (S.erase b) u p := by
  have eq := unchanged loses hc
  exact ⟨eq,by rw [eq]; exact sub_lt_sub_left ((responds det pol cost hp).mpr wins) _⟩

/-- The original winner cannot be in the causal past of a cell that
responds to the runner, even when the receiver can read both. -/
theorem separated (hp : p ∈ S) (aS : a ∈ S) (wins : origin S u p = b)
    (lead : observedLength u a < observedLength u b) : ¬a ≤ p := by
  intro reach
  have h := first_le (u:=u) aS reach
  rw [(origin_spec u hp).2.2,wins] at h
  exact lead.not_ge h

end
end Foundations.Substitutions.Evolution.InternalObserver
