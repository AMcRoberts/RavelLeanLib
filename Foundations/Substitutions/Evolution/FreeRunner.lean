import Foundations.Substitutions.Evolution.CarrierContact

/-! Persistence of a strict ordering in an unmodified sweep. Under an
ordered refinement, compare candidate origins at the same address
using a clock transported up to a common positive factor. -/
namespace Foundations.Substitutions.Evolution.FreeRunner
open CausalSectors BoundaryClock PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}

/-- Two signals entering the same future have a fixed separation. -/
theorem gap_fixed (r s x y : Addr n) :
    (observedLength u x - observedLength u r) -
    (observedLength u x - observedLength u s) =
    (observedLength u y - observedLength u r) -
    (observedLength u y - observedLength u s) := by ring

theorem cannot_overtake {r s x y : Addr n} (mem : r ∈ S) (rx : r ≤ x) (xy : x ≤ y)
    (lead : observedLength u r < observedLength u s) :
    observedLength u y - observedLength u s < date S u y := by
  have h := first_le (u:=u) mem (rx.trans xy)
  unfold date
  linarith

/-- The same conclusion follows for an arbitrary common continuation
of an input to a latest-parent clock, even with later competitors. -/
theorem common_future {a b c d : ℝ} (lead : b < a) (available : a + d ≤ c) :
    b+d < c := by linarith

/-- R and Q are old and refined candidate sets at one fixed receiver.
The runner was strictly behind r and first among all others. -/
theorem promotion_iff {I : Type*} (R Q : Set I) (h g : I → ℝ) (r s : I)
    (sub : Q ⊆ R) (lead : h r < h s)
    (runner : ∀ z ∈ R, z ≠ r → h s ≤ h z)
    (order : ∀ i ∈ Q, ∀ j ∈ Q, g i ≤ g j ↔ h i ≤ h j) :
    (s ∈ Q ∧ ∀ z ∈ Q, g s ≤ g z) ↔ s ∈ Q ∧ r ∉ Q := by
  constructor
  · rintro ⟨hs,first⟩
    exact ⟨hs,fun hr => lead.not_ge ((order s hs r hr).mp (first r hr))⟩
  · rintro ⟨hs,hr⟩
    refine ⟨hs,fun z hz => (order s hs z hz).mpr (runner z (sub hz) ?_)⟩
    rintro rfl
    exact hr hz

open Matrix

/-- Each refined column is a nonnegative sum of the preceding columns. -/
def reachable (P : Matrix (Fin n) (Fin n) ℤ) (x : Addr n) : Set (Addr n) :=
  {r | ∃ v : Addr n, 0 ≤ v ∧ x-r = P *ᵥ v}

theorem nested (P M : Matrix (Fin n) (Fin n) ℤ)
    (nn : ∀ i j, 0 ≤ M i j) (x : Addr n) :
    reachable (P*M) x ⊆ reachable P x := by
  rintro r ⟨v,hv,e⟩
  refine ⟨M *ᵥ v,fun i => ?_,?_⟩
  · change (0:ℤ) ≤ ∑ j, M i j * v j
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (nn i j) (hv j))
  · rw [e,mulVec_mulVec]

theorem transported (h : Addr n → ℝ) (c : ℝ) (hc : 0 < c) (i j : Addr n) :
    c*h i ≤ c*h j ↔ h i ≤ h j := mul_le_mul_iff_right₀ hc


/-- Membership and order together give the exact next-frame rule.
The allowed seed patch can be arbitrary so long as reachability
inside it is equivalent to the displayed displacement predicate. -/
theorem next_frame (P M : Matrix (Fin n) (Fin n) ℤ)
    (nn : ∀ i j, 0 ≤ M i j) (seed : Set (Addr n)) (x r s : Addr n)
    (h : Addr n → ℝ) (c : ℝ) (hc : 0 < c)
    (lead : h r < h s)
    (runner : ∀ z ∈ seed ∩ reachable P x, z ≠ r → h s ≤ h z) :
    (s ∈ seed ∩ reachable (P*M) x ∧
      ∀ z ∈ seed ∩ reachable (P*M) x, c*h s ≤ c*h z) ↔
    s ∈ seed ∩ reachable (P*M) x ∧ r ∉ seed ∩ reachable (P*M) x := by
  exact promotion_iff (seed ∩ reachable P x) (seed ∩ reachable (P*M) x)
    h (fun a => c*h a) r s
    (fun _ hz => ⟨hz.1,nested P M nn x hz.2⟩) lead runner
    (fun i _ j _ => transported h c hc i j)

end
end Foundations.Substitutions.Evolution.FreeRunner
