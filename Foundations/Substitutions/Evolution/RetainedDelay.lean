import Foundations.Substitutions.Evolution.AncestryMemory

/-! Timing contrasts of nested cuts along originally controlling links. -/
namespace Foundations.Substitutions.Evolution.RetainedDelay
open CausalSectors BoundaryClock AncestryMemory
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ}
    {S V : Finset (Addr n)} {x y : Addr n}

def lead (S V : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  date S u x - date V u x

theorem lead_nonneg (sub : V ⊆ S) (hx : x ∈ V) : 0 ≤ lead S V u x := by
  obtain ⟨z,hz,le,e⟩ := first_attained V u hx
  have h := first_le (u := u) (sub hz) le
  unfold lead date
  linarith

theorem edge_wait (j : Fin n) (hy : y = x + Pi.single j 1)
    (hx : x ∈ V) (hv : y ∈ V) (tight : date S u y = date S u x + u j) :
    let wait := date V u y - date V u x - u j
    0 ≤ wait ∧ lead S V u x - lead S V u y = wait := by
  subst y
  have h := (date_legal V u).2 x hx j hv
  dsimp only [lead]
  constructor <;> linarith

/-- A distinction cannot disappear while the original clock remains
tight. A new minimizing origin can reduce the lead strictly. -/
theorem retained (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (sub : V ⊆ S) (hx : x ∈ V) (hy : y ∈ V)
    (tight : firstHeight S u y = firstHeight S u x)
    (lit : 0 < lead S V u x) : 0 < lead S V u y := by
  by_contra! h
  have h0 := le_antisymm h (lead_nonneg sub hy)
  obtain ⟨a,ha,ax,ea⟩ := first_attained S u (sub hx)
  obtain ⟨b,hb,_,eb⟩ := first_attained V u hy
  have eq : a = b := by
    apply RefinementClock.time_injective det p cost
    unfold lead date at h0
    linarith
  subst b
  have h1 := first_le (u := u) hb ax
  unfold lead date at lit
  linarith

theorem tight_height (j : Fin n) (hy : y = x + Pi.single j 1)
    (tight : date S u y = date S u x + u j) :
    firstHeight S u y = firstHeight S u x := by
  subst y
  unfold date at tight
  rw [weight_step] at tight
  linarith

/-- For any strictly positive outward weights on the old tight
children, a squared transport residual detects delay on some link. -/
theorem residual_iff {I : Type*} [Fintype I] (w d : I → ℝ) (a : ℝ)
    (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1) (le : ∀ i, d i ≤ a) :
    0 < (a - ∑ i, w i * d i)^2 ↔ ∃ i, d i < a := by
  have e : a - ∑ i, w i * d i = ∑ i, w i * (a-d i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul]
  rw [e]
  constructor
  · intro h
    by_contra! he
    have eq (i : I) : d i = a := le_antisymm (le i) (he i)
    simp [eq] at h
  · rintro ⟨i,h⟩
    have hp : 0 < ∑ i, w i * (a-d i) :=
      Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (sub_nonneg.mpr (le j)))
        ⟨i,Finset.mem_univ i,mul_pos (pos i) (sub_pos.mpr h)⟩
    exact sq_pos_of_pos hp


/-- In a one-root intervention every changed record has the same
old origin, regardless of the number of edges on which it appears. -/
theorem shared_origin {a : Addr n} (sub : V ⊆ S) (only : ∀ z ∈ S, z ≠ a → z ∈ V)
    (hx : x ∈ V) (lit : 0 < lead S V u x) : origin S u x = a := by
  obtain ⟨h,le,e⟩ := origin_spec u (sub hx)
  by_contra ne
  have v := first_le (u := u) (only _ h ne) le
  unfold lead date at lit
  linarith

/-- At a fixed visible cut, every pending input contributes a possible
arrival to each reachable endpoint. All old arrivals above the target
must be replaced. This holds for a set of endpoints simultaneously. -/
theorem edit_iff {I J : Type*} (edited : Set I) (old new : I → J → ℝ)
    (target : J → ℝ) (reaches : I → J → Prop)
    (ok : ∀ i j, reaches i j → new i j ≤ target j) :
    (∀ i j, reaches i j → (if i ∈ edited then new i j else old i j) ≤ target j) ↔
    {i | ∃ j, reaches i j ∧ target j < old i j} ⊆ edited := by
  constructor
  · rintro h i ⟨j,r,e⟩
    by_contra ne
    exact e.not_ge (by simpa [ne] using h i j r)
  · intro h i j r
    split
    · exact ok i j r
    · rename_i ne
      exact le_of_not_gt (fun e => ne (h ⟨j,r,e⟩))

end
end Foundations.Substitutions.Evolution.RetainedDelay
